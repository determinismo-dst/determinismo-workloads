// SPDX-License-Identifier: MIT
//! Durable multi-bucket S3-compatible HTTP object store backed by a local filesystem directory.
//! Implements the S3 operations used by SlateDB + object_store::aws::AmazonS3:
//!   - GET (full + HTTP Range), HEAD, PUT (with If-None-Match: *, If-Match: <etag>, CopyObject),
//!     durable x-amz-meta-* custom metadata (required for RetryingObjectStore's ULID
//!     `slatedbputid` verification), DELETE, POST ?delete (batch delete), GET ?list-type=2
//!     (ListObjectsV2), and Multipart Upload.
//!   - Every write uses write-temp -> fsync -> atomic rename -> parent dir fsync so crash/power-loss
//!     fault injection tests real object-store durability and conditional-PUT fencing.
//!   - Also injects valid cloud object-store faults while enabled (POST /_faults):
//!     * 503 SlowDown / 500 InternalError / 429 TooManyRequests before execution
//!     * 503 SlowDown AFTER durable conditional PUT commit (tests verify_put_succeeded ULID recovery)
//!     * Mid-stream truncated Range GET responses (tests RetryingObjectStore range-size validation)
//!     * Asymmetric PUT/LIST latency spikes (exposes manifest CAS & WAL/L0 upload races)
//!   - Persists per-timeline cluster SlateDB feature config at GET /_config so all nodes
//!     (writers, readers, standalone compactor, clones) agree across crashes & disk wipes.

use bytes::Bytes;
use chrono::{DateTime, Utc};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode};
use hyper_util::rt::TokioIo;
use md5::{Digest, Md5};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio::net::TcpListener;

#[derive(Clone, Serialize, Deserialize)]
pub struct ClusterConfig {
    pub wal_mode: String,          // "enabled" | "separate" | "disabled"
    pub block_transformer: String, // "none" | "xor_tag"
    pub segment_mode: String,      // "none" | "prefix2"
    pub compactor_mode: String,    // "embedded" | "standalone"
}

#[derive(Clone)]
struct ObjMeta {
    etag: String,
    size: u64,
    mtime: DateTime<Utc>,
    user_meta: BTreeMap<String, String>, // lowercase x-amz-meta-* -> value
}

struct MultipartState {
    full_key: String,
    user_meta: BTreeMap<String, String>,
    parts: BTreeMap<u32, Bytes>,
}

struct StoreState {
    data_dir: PathBuf,
    root: PathBuf,
    objects: BTreeMap<String, ObjMeta>, // keyed by "<bucket>/<key>"
    uploads: HashMap<String, MultipartState>,
    next_upload: u64,
    seq: u64,
    cluster_config: Option<ClusterConfig>,
    faults_enabled: Arc<AtomicBool>,
}

impl StoreState {
    fn open(data_dir: PathBuf) -> std::io::Result<Self> {
        let obj_dir = data_dir.join("objects");
        fs::create_dir_all(&obj_dir)?;
        let mut objects = BTreeMap::new();
        scan_dir(&obj_dir, &obj_dir, &mut objects)?;
        let cfg_path = data_dir.join("cluster_config.json");
        let cluster_config = fs::read(&cfg_path)
            .ok()
            .and_then(|b| serde_json::from_slice::<ClusterConfig>(&b).ok());
        let faults_flag_path = data_dir.join("faults_enabled");
        let faults_on = faults_flag_path.exists();
        Ok(Self {
            data_dir,
            root: obj_dir,
            objects,
            uploads: HashMap::new(),
            next_upload: 1,
            seq: 1,
            cluster_config,
            faults_enabled: Arc::new(AtomicBool::new(faults_on)),
        })
    }

    fn get_or_draw_config(&mut self) -> ClusterConfig {
        if let Some(ref cfg) = self.cluster_config {
            return cfg.clone();
        }
        let wal_mode = ["enabled", "enabled", "separate", "disabled"][determinismo::decide(
            "slatedb.wal_mode",
            &["enabled_a", "enabled_b", "separate", "disabled"],
        )]
        .to_string();
        let block_transformer = ["none", "xor_tag"][determinismo::decide(
            "slatedb.block_transformer",
            &["none", "xor_tag"],
        )]
        .to_string();
        let segment_mode = ["none", "prefix2"][determinismo::decide(
            "slatedb.segment_mode",
            &["none", "prefix2"],
        )]
        .to_string();
        let compactor_mode = ["embedded", "standalone"][determinismo::decide(
            "slatedb.compactor_mode",
            &["embedded", "standalone"],
        )]
        .to_string();
        let cfg = ClusterConfig {
            wal_mode,
            block_transformer,
            segment_mode,
            compactor_mode,
        };
        if let Ok(bytes) = serde_json::to_vec(&cfg) {
            let tmp = self.data_dir.join(".tmp-cluster_config.json");
            let dst = self.data_dir.join("cluster_config.json");
            if let Ok(mut f) = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp)
            {
                if f.write_all(&bytes).is_ok() && f.sync_all().is_ok() {
                    let _ = fs::rename(&tmp, &dst);
                    if let Ok(d) = File::open(&self.data_dir) {
                        let _ = d.sync_all();
                    }
                }
            }
        }
        self.cluster_config = Some(cfg.clone());
        cfg
    }

    fn set_faults_enabled(&self, enabled: bool) {
        self.faults_enabled.store(enabled, Ordering::SeqCst);
        let p = self.data_dir.join("faults_enabled");
        if enabled {
            if let Ok(mut f) = File::create(&p) {
                let _ = f.write_all(b"1");
                let _ = f.sync_all();
            }
        } else {
            let _ = fs::remove_file(&p);
        }
        if let Ok(d) = File::open(&self.data_dir) {
            let _ = d.sync_all();
        }
    }

    fn full_key(bucket: &str, key: &str) -> String {
        if bucket.is_empty() {
            format!("slate/{}", key)
        } else {
            format!("{}/{}", bucket, key)
        }
    }

    fn key_path(&self, full_key: &str) -> Option<PathBuf> {
        let mut p = self.root.clone();
        for comp in full_key.split('/') {
            if comp.is_empty() || comp == "." || comp == ".." {
                return None;
            }
            p.push(comp);
        }
        Some(p)
    }

    fn meta_sidecar_path(obj_path: &Path) -> PathBuf {
        let mut s = obj_path.as_os_str().to_os_string();
        s.push(".xmeta");
        PathBuf::from(s)
    }

    fn write_durable(
        &mut self,
        full_key: &str,
        data: &[u8],
        user_meta: BTreeMap<String, String>,
    ) -> std::io::Result<ObjMeta> {
        let path = self
            .key_path(full_key)
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "bad key"))?;
        let parent = path
            .parent()
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "no parent"))?;
        fs::create_dir_all(parent)?;

        // Write optional x-amz-meta-* sidecar durably BEFORE publishing the object so any
        // subsequent HEAD after a crash/503-after-commit sees the exact ULID metadata.
        let meta_path = Self::meta_sidecar_path(&path);
        if !user_meta.is_empty() {
            self.seq += 1;
            let mtmp = parent.join(format!(".tmp-meta-{}-{}", std::process::id(), self.seq));
            let mbytes = serde_json::to_vec(&user_meta).unwrap_or_default();
            {
                let mut f = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&mtmp)?;
                f.write_all(&mbytes)?;
                f.sync_all()?;
            }
            fs::rename(&mtmp, &meta_path)?;
        } else {
            let _ = fs::remove_file(&meta_path);
        }

        self.seq += 1;
        let tmp = parent.join(format!(".tmp-{}-{}", std::process::id(), self.seq));
        {
            let mut f = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp)?;
            f.write_all(data)?;
            f.sync_all()?;
        }
        fs::rename(&tmp, &path)?;
        if let Ok(dir) = File::open(parent) {
            let _ = dir.sync_all();
        }
        let etag = md5_hex(data);
        let mtime = Utc::now();
        let meta = ObjMeta {
            etag,
            size: data.len() as u64,
            mtime,
            user_meta,
        };
        self.objects.insert(full_key.to_string(), meta.clone());
        Ok(meta)
    }

    fn delete_durable(&mut self, full_key: &str) {
        self.objects.remove(full_key);
        if let Some(path) = self.key_path(full_key) {
            let _ = fs::remove_file(&path);
            let _ = fs::remove_file(Self::meta_sidecar_path(&path));
            if let Some(parent) = path.parent() {
                if let Ok(dir) = File::open(parent) {
                    let _ = dir.sync_all();
                }
            }
        }
    }
}

fn extract_user_meta(headers: &HeaderMap) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in headers.iter() {
        let name = k.as_str().to_ascii_lowercase();
        if name.starts_with("x-amz-meta-") {
            if let Ok(val) = v.to_str() {
                out.insert(name, val.to_string());
            }
        }
    }
    out
}

fn attach_user_meta(
    mut builder: hyper::http::response::Builder,
    meta: &BTreeMap<String, String>,
) -> hyper::http::response::Builder {
    for (k, v) in meta {
        builder = builder.header(k.as_str(), v.as_str());
    }
    builder
}

fn md5_hex(data: &[u8]) -> String {
    let digest = Md5::digest(data);
    let mut s = String::with_capacity(32);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn scan_dir(
    base: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, ObjMeta>,
) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let name_s = name.to_string_lossy();
        if name_s.starts_with(".tmp-") {
            let _ = fs::remove_file(&path);
            continue;
        }
        if name_s.ends_with(".xmeta") {
            continue;
        }
        let ft = entry.file_type()?;
        if ft.is_dir() {
            scan_dir(base, &path, out)?;
        } else if ft.is_file() {
            if let Ok(rel) = path.strip_prefix(base) {
                let full_key = rel.to_string_lossy().replace('\\', "/");
                let data = fs::read(&path)?;
                let mtime: DateTime<Utc> = entry
                    .metadata()
                    .and_then(|m| m.modified())
                    .map(DateTime::<Utc>::from)
                    .unwrap_or_else(|_| Utc::now());
                let user_meta = fs::read(StoreState::meta_sidecar_path(&path))
                    .ok()
                    .and_then(|b| serde_json::from_slice::<BTreeMap<String, String>>(&b).ok())
                    .unwrap_or_default();
                out.insert(
                    full_key,
                    ObjMeta {
                        etag: md5_hex(&data),
                        size: data.len() as u64,
                        mtime,
                        user_meta,
                    },
                );
            }
        }
    }
    Ok(())
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn resp(status: StatusCode, body: impl Into<Bytes>) -> Response<Full<Bytes>> {
    Response::builder()
        .status(status)
        .body(Full::new(body.into()))
        .unwrap()
}

fn s3_error(status: StatusCode, code: &str, msg: &str) -> Response<Full<Bytes>> {
    let xml = format!(
        r#"<?xml version="1.0" encoding="UTF-8"?><Error><Code>{}</Code><Message>{}</Message></Error>"#,
        xml_escape(code),
        xml_escape(msg)
    );
    Response::builder()
        .status(status)
        .header("Content-Type", "application/xml")
        .body(Full::new(Bytes::from(xml)))
        .unwrap()
}

fn parse_query(q: Option<&str>) -> HashMap<String, String> {
    let mut m = HashMap::new();
    if let Some(qs) = q {
        for (k, v) in url::form_urlencoded::parse(qs.as_bytes()) {
            m.insert(k.into_owned(), v.into_owned());
        }
    }
    m
}

fn split_bucket_key(path: &str) -> (&str, &str) {
    let trimmed = path.trim_start_matches('/');
    match trimmed.find('/') {
        Some(idx) => (&trimmed[..idx], &trimmed[idx + 1..]),
        None => (trimmed, ""),
    }
}

fn percent_decode(s: &str) -> String {
    let mut out = Vec::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3]) {
                if let Ok(val) = u8::from_str_radix(hex, 16) {
                    out.push(val);
                    i += 3;
                    continue;
                }
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Optionally inject valid transient S3 HTTP faults (503 SlowDown, 500 InternalError,
/// 429 TooManyRequests, or asymmetric latency spike) before servicing a request.
async fn maybe_inject_pre_fault(faults_enabled: &AtomicBool, is_write_or_list: bool) -> Option<Response<Full<Bytes>>> {
    if !faults_enabled.load(Ordering::Relaxed) {
        return None;
    }
    let roll = determinismo::random_below(100);
    if roll < 3 {
        let kind = determinismo::decide("s3.pre_fault", &["503_slowdown", "500_internal", "429_throttle"]);
        determinismo::sometimes!(
            true,
            "s3: injected transient HTTP 503/500/429 error",
            &determinismo::json!({ "kind": kind })
        );
        return Some(match kind {
            0 => s3_error(StatusCode::SERVICE_UNAVAILABLE, "SlowDown", "Please reduce your request rate."),
            1 => s3_error(StatusCode::INTERNAL_SERVER_ERROR, "InternalError", "Transient internal error."),
            _ => s3_error(StatusCode::TOO_MANY_REQUESTS, "SlowDown", "Too many requests."),
        });
    }
    if is_write_or_list && roll < 6 {
        let delay_ms = 30 + (determinismo::random_below(130) as u64);
        tokio::time::sleep(Duration::from_millis(delay_ms)).await;
    }
    None
}

#[derive(Deserialize)]
struct FaultsToggleReq {
    enabled: bool,
}

async fn handle(
    req: Request<Incoming>,
    state: Arc<Mutex<StoreState>>,
    faults_enabled: Arc<AtomicBool>,
) -> Result<Response<Full<Bytes>>, hyper::Error> {
    let method = req.method().clone();
    let uri = req.uri().clone();
    let headers = req.headers().clone();
    let query = parse_query(uri.query());
    let (bucket, raw_key) = split_bucket_key(uri.path());
    let key = percent_decode(raw_key);

    // Control plane endpoints (never faulted)
    if method == Method::GET && uri.path() == "/health" {
        return Ok(resp(StatusCode::OK, "ok\n"));
    }
    if method == Method::GET && uri.path() == "/_config" {
        let cfg = state.lock().unwrap().get_or_draw_config();
        let body = serde_json::to_vec(&cfg).unwrap_or_default();
        return Ok(Response::builder()
            .status(StatusCode::OK)
            .header("Content-Type", "application/json")
            .body(Full::new(Bytes::from(body)))
            .unwrap());
    }
    if method == Method::POST && uri.path() == "/_faults" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: FaultsToggleReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => return Ok(resp(StatusCode::BAD_REQUEST, format!("{}", e))),
        };
        state.lock().unwrap().set_faults_enabled(parsed.enabled);
        return Ok(Response::builder()
            .status(StatusCode::OK)
            .header("Content-Type", "application/json")
            .body(Full::new(Bytes::from(format!(
                "{{\"ok\":true,\"enabled\":{}}}",
                parsed.enabled
            ))))
            .unwrap());
    }

    let is_write_or_list = matches!(method, Method::PUT | Method::POST | Method::DELETE)
        || (method == Method::GET && key.is_empty());
    if let Some(err_resp) = maybe_inject_pre_fault(&faults_enabled, is_write_or_list).await {
        return Ok(err_resp);
    }

    let bucket_prefix = if bucket.is_empty() {
        "slate/".to_string()
    } else {
        format!("{}/", bucket)
    };
    let full_key = StoreState::full_key(bucket, &key);

    // Batch Delete: POST /<bucket>?delete
    if method == Method::POST && key.is_empty() && query.contains_key("delete") {
        let body = req.into_body().collect().await?.to_bytes();
        let text = String::from_utf8_lossy(&body);
        let mut deleted = Vec::new();
        let mut rest = text.as_ref();
        while let Some(s) = rest.find("<Key>") {
            let after = &rest[s + 5..];
            if let Some(e) = after.find("</Key>") {
                let k = after[..e]
                    .replace("&amp;", "&")
                    .replace("&lt;", "<")
                    .replace("&gt;", ">");
                deleted.push(k);
                rest = &after[e + 6..];
            } else {
                break;
            }
        }
        let mut xml = String::from(
            r#"<?xml version="1.0" encoding="UTF-8"?><DeleteResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/">"#,
        );
        {
            let mut st = state.lock().unwrap();
            for k in &deleted {
                let fk = StoreState::full_key(bucket, k);
                st.delete_durable(&fk);
                xml.push_str(&format!("<Deleted><Key>{}</Key></Deleted>", xml_escape(k)));
            }
        }
        xml.push_str("</DeleteResult>");
        return Ok(Response::builder()
            .status(StatusCode::OK)
            .header("Content-Type", "application/xml")
            .body(Full::new(Bytes::from(xml)))
            .unwrap());
    }

    // ListObjects / ListObjectsV2: GET /<bucket>
    if method == Method::GET && key.is_empty() {
        let prefix = query.get("prefix").map(|s| s.as_str()).unwrap_or("");
        let delimiter = query.get("delimiter").map(|s| s.as_str()).unwrap_or("");
        let start_after = query
            .get("continuation-token")
            .or_else(|| query.get("start-after"))
            .or_else(|| query.get("marker"))
            .map(|s| s.as_str())
            .unwrap_or("");
        let max_keys: usize = query
            .get("max-keys")
            .and_then(|s| s.parse().ok())
            .unwrap_or(1000);

        let full_prefix = format!("{}{}", bucket_prefix, prefix);
        let st = state.lock().unwrap();
        let mut contents = Vec::new();
        let mut prefixes = std::collections::BTreeSet::new();
        let mut truncated = false;
        let mut next_token: Option<String> = None;

        for (fk, meta) in st.objects.range(full_prefix.clone()..) {
            if !fk.starts_with(&full_prefix) {
                break;
            }
            let k = &fk[bucket_prefix.len()..];
            if !start_after.is_empty() && k <= start_after {
                continue;
            }
            if !delimiter.is_empty() {
                let rem = &k[prefix.len()..];
                if let Some(pos) = rem.find(delimiter) {
                    prefixes.insert(format!("{}{}", prefix, &rem[..pos + delimiter.len()]));
                    continue;
                }
            }
            if contents.len() >= max_keys {
                truncated = true;
                next_token = contents.last().map(|(lk, _): &(String, ObjMeta)| lk.clone());
                break;
            }
            contents.push((k.to_string(), meta.clone()));
        }

        let mut xml = format!(
            r#"<?xml version="1.0" encoding="UTF-8"?><ListBucketResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"><Name>{}</Name><Prefix>{}</Prefix><KeyCount>{}</KeyCount><MaxKeys>{}</MaxKeys><IsTruncated>{}</IsTruncated>"#,
            xml_escape(bucket),
            xml_escape(prefix),
            contents.len() + prefixes.len(),
            max_keys,
            truncated
        );
        if let Some(tok) = next_token {
            xml.push_str(&format!(
                "<NextContinuationToken>{}</NextContinuationToken>",
                xml_escape(&tok)
            ));
        }
        for (k, meta) in contents {
            xml.push_str(&format!(
                "<Contents><Key>{}</Key><LastModified>{}</LastModified><ETag>\"{}\"</ETag><Size>{}</Size></Contents>",
                xml_escape(&k),
                meta.mtime.format("%Y-%m-%dT%H:%M:%S%.3fZ"),
                meta.etag,
                meta.size
            ));
        }
        for p in prefixes {
            xml.push_str(&format!(
                "<CommonPrefixes><Prefix>{}</Prefix></CommonPrefixes>",
                xml_escape(&p)
            ));
        }
        xml.push_str("</ListBucketResult>");
        return Ok(Response::builder()
            .status(StatusCode::OK)
            .header("Content-Type", "application/xml")
            .body(Full::new(Bytes::from(xml)))
            .unwrap());
    }

    // Multipart upload initiate: POST /<bucket>/<key>?uploads
    if method == Method::POST && query.contains_key("uploads") {
        let user_meta = extract_user_meta(&headers);
        let upload_id = {
            let mut st = state.lock().unwrap();
            let id = format!("u{}", st.next_upload);
            st.next_upload += 1;
            st.uploads.insert(
                id.clone(),
                MultipartState {
                    full_key: full_key.clone(),
                    user_meta,
                    parts: BTreeMap::new(),
                },
            );
            id
        };
        let xml = format!(
            r#"<?xml version="1.0" encoding="UTF-8"?><InitiateMultipartUploadResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"><Bucket>{}</Bucket><Key>{}</Key><UploadId>{}</UploadId></InitiateMultipartUploadResult>"#,
            xml_escape(bucket),
            xml_escape(&key),
            upload_id
        );
        return Ok(Response::builder()
            .status(StatusCode::OK)
            .header("Content-Type", "application/xml")
            .body(Full::new(Bytes::from(xml)))
            .unwrap());
    }

    // Multipart upload part: PUT /<bucket>/<key>?partNumber=N&uploadId=ID
    if method == Method::PUT && query.contains_key("uploadId") && query.contains_key("partNumber") {
        let upload_id = query.get("uploadId").unwrap().clone();
        let part_num: u32 = query
            .get("partNumber")
            .and_then(|s| s.parse().ok())
            .unwrap_or(0);
        let body = req.into_body().collect().await?.to_bytes();
        let etag = md5_hex(&body);
        let mut st = state.lock().unwrap();
        if let Some(mp) = st.uploads.get_mut(&upload_id) {
            mp.parts.insert(part_num, body);
            return Ok(Response::builder()
                .status(StatusCode::OK)
                .header("ETag", format!("\"{}\"", etag))
                .body(Full::new(Bytes::new()))
                .unwrap());
        }
        return Ok(s3_error(StatusCode::NOT_FOUND, "NoSuchUpload", "upload not found"));
    }

    // Multipart upload complete: POST /<bucket>/<key>?uploadId=ID
    if method == Method::POST && query.contains_key("uploadId") {
        let upload_id = query.get("uploadId").unwrap().clone();
        let _ = req.into_body().collect().await?;
        let mut st = state.lock().unwrap();
        let Some(mp) = st.uploads.remove(&upload_id) else {
            return Ok(s3_error(StatusCode::NOT_FOUND, "NoSuchUpload", "upload not found"));
        };
        let mut combined = Vec::new();
        for (_, p) in mp.parts {
            combined.extend_from_slice(&p);
        }
        match st.write_durable(&mp.full_key, &combined, mp.user_meta) {
            Ok(meta) => {
                let xml = format!(
                    r#"<?xml version="1.0" encoding="UTF-8"?><CompleteMultipartUploadResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"><Bucket>{}</Bucket><Key>{}</Key><ETag>"{}"</ETag></CompleteMultipartUploadResult>"#,
                    xml_escape(bucket),
                    xml_escape(&key),
                    meta.etag
                );
                return Ok(Response::builder()
                    .status(StatusCode::OK)
                    .header("Content-Type", "application/xml")
                    .header("ETag", format!("\"{}\"", meta.etag))
                    .body(Full::new(Bytes::from(xml)))
                    .unwrap());
            }
            Err(e) => return Ok(s3_error(StatusCode::INTERNAL_SERVER_ERROR, "InternalError", &format!("{}", e))),
        }
    }

    // Multipart upload abort: DELETE /<bucket>/<key>?uploadId=ID
    if method == Method::DELETE && query.contains_key("uploadId") {
        let upload_id = query.get("uploadId").unwrap().clone();
        state.lock().unwrap().uploads.remove(&upload_id);
        return Ok(resp(StatusCode::NO_CONTENT, ""));
    }

    match method {
        Method::PUT => {
            let copy_source = headers
                .get("x-amz-copy-source")
                .and_then(|v| v.to_str().ok())
                .map(|s| s.trim().to_string());
            let mut user_meta = extract_user_meta(&headers);
            let body = if let Some(ref src_hdr) = copy_source {
                let decoded = percent_decode(src_hdr);
                let (src_bucket, src_key) = split_bucket_key(&decoded);
                let src_fk = StoreState::full_key(src_bucket, src_key);
                let (src_path, src_meta) = {
                    let st = state.lock().unwrap();
                    let Some(m) = st.objects.get(&src_fk) else {
                        return Ok(s3_error(StatusCode::NOT_FOUND, "NoSuchKey", "copy source missing"));
                    };
                    (st.key_path(&src_fk), m.user_meta.clone())
                };
                if user_meta.is_empty() {
                    user_meta = src_meta;
                }
                match src_path.and_then(|p| fs::read(p).ok()) {
                    Some(data) => Bytes::from(data),
                    None => return Ok(s3_error(StatusCode::NOT_FOUND, "NoSuchKey", "copy source unreadable")),
                }
            } else {
                req.into_body().collect().await?.to_bytes()
            };

            let if_none_match = headers
                .get("if-none-match")
                .and_then(|v| v.to_str().ok())
                .map(|s| s.trim().to_string());
            let if_match = headers
                .get("if-match")
                .and_then(|v| v.to_str().ok())
                .map(|s| s.trim().trim_matches('"').to_string());
            let is_conditional = if_none_match.is_some() || if_match.is_some();

            let mut st = state.lock().unwrap();
            if let Some(ref inm) = if_none_match {
                if inm == "*" && st.objects.contains_key(&full_key) {
                    return Ok(s3_error(StatusCode::PRECONDITION_FAILED, "PreconditionFailed", "exists"));
                }
            }
            if let Some(ref im) = if_match {
                match st.objects.get(&full_key) {
                    Some(existing) if existing.etag == *im => {}
                    _ => {
                        return Ok(s3_error(StatusCode::PRECONDITION_FAILED, "PreconditionFailed", "etag mismatch"));
                    }
                }
            }
            match st.write_durable(&full_key, &body, user_meta) {
                Ok(meta) => {
                    // Valid cloud S3 fault: object committed durably, but response lost/503!
                    // Forces SlateDB RetryingObjectStore::put_opts to retry -> 412 -> HEAD
                    // -> verify_put_succeeded() via x-amz-meta-slatedbputid!
                    if is_conditional
                        && faults_enabled.load(Ordering::Relaxed)
                        && determinismo::random_below(100) < 4
                    {
                        determinismo::sometimes!(
                            true,
                            "s3: returned 503 after durable conditional PUT commit",
                            &determinismo::json!({ "key": full_key })
                        );
                        return Ok(s3_error(
                            StatusCode::SERVICE_UNAVAILABLE,
                            "SlowDown",
                            "Committed but response failed",
                        ));
                    }
                    if copy_source.is_some() {
                        let xml = format!(
                            r#"<?xml version="1.0" encoding="UTF-8"?><CopyObjectResult><ETag>"{}"</ETag><LastModified>{}</LastModified></CopyObjectResult>"#,
                            meta.etag,
                            meta.mtime.format("%Y-%m-%dT%H:%M:%S%.3fZ")
                        );
                        Ok(Response::builder()
                            .status(StatusCode::OK)
                            .header("Content-Type", "application/xml")
                            .header("ETag", format!("\"{}\"", meta.etag))
                            .body(Full::new(Bytes::from(xml)))
                            .unwrap())
                    } else {
                        Ok(Response::builder()
                            .status(StatusCode::OK)
                            .header("ETag", format!("\"{}\"", meta.etag))
                            .body(Full::new(Bytes::new()))
                            .unwrap())
                    }
                }
                Err(e) => Ok(s3_error(StatusCode::INTERNAL_SERVER_ERROR, "InternalError", &format!("{}", e))),
            }
        }
        Method::HEAD => {
            let st = state.lock().unwrap();
            match st.objects.get(&full_key) {
                Some(meta) => {
                    let b = Response::builder()
                        .status(StatusCode::OK)
                        .header("ETag", format!("\"{}\"", meta.etag))
                        .header("Content-Length", meta.size.to_string())
                        .header(
                            "Last-Modified",
                            meta.mtime.format("%a, %d %b %Y %H:%M:%S GMT").to_string(),
                        );
                    Ok(attach_user_meta(b, &meta.user_meta)
                        .body(Full::new(Bytes::new()))
                        .unwrap())
                }
                None => Ok(resp(StatusCode::NOT_FOUND, "")),
            }
        }
        Method::GET => {
            let (meta, path) = {
                let st = state.lock().unwrap();
                match (st.objects.get(&full_key).cloned(), st.key_path(&full_key)) {
                    (Some(m), Some(p)) => (m, p),
                    _ => {
                        return Ok(s3_error(StatusCode::NOT_FOUND, "NoSuchKey", "not found"));
                    }
                }
            };
            let data = match fs::read(&path) {
                Ok(d) => d,
                Err(_) => return Ok(s3_error(StatusCode::INTERNAL_SERVER_ERROR, "InternalError", "read failed")),
            };
            let total = data.len();
            if let Some(range_hdr) = headers.get("range").and_then(|v| v.to_str().ok()) {
                if let Some(spec) = range_hdr.strip_prefix("bytes=") {
                    let parts: Vec<&str> = spec.split('-').collect();
                    if parts.len() == 2 {
                        let (start, end) = if parts[0].is_empty() {
                            let suffix: usize = parts[1].parse().unwrap_or(0);
                            (total.saturating_sub(suffix), total.saturating_sub(1))
                        } else {
                            let s: usize = parts[0].parse().unwrap_or(0);
                            let e: usize = if parts[1].is_empty() {
                                total.saturating_sub(1)
                            } else {
                                parts[1].parse().unwrap_or(total.saturating_sub(1))
                            };
                            (s, e.min(total.saturating_sub(1)))
                        };
                        if total > 0 && start <= end && start < total {
                            let mut slice = data[start..=end].to_vec();
                            // Valid cloud fault: truncated range body (tests RetryingObjectStore::get_opts
                            // size check at retrying_object_store.rs:350!).
                            if slice.len() > 8
                                && faults_enabled.load(Ordering::Relaxed)
                                && determinismo::random_below(100) < 2
                            {
                                let cut = slice.len() / 2;
                                slice.truncate(cut);
                                determinismo::sometimes!(
                                    true,
                                    "s3: returned truncated range GET response",
                                    &determinismo::json!({ "key": full_key, "truncated_to": cut })
                                );
                            }
                            let b = Response::builder()
                                .status(StatusCode::PARTIAL_CONTENT)
                                .header("ETag", format!("\"{}\"", meta.etag))
                                .header("Content-Length", slice.len().to_string())
                                .header(
                                    "Content-Range",
                                    format!("bytes {}-{}/{}", start, end, total),
                                )
                                .header(
                                    "Last-Modified",
                                    meta.mtime.format("%a, %d %b %Y %H:%M:%S GMT").to_string(),
                                );
                            return Ok(attach_user_meta(b, &meta.user_meta)
                                .body(Full::new(Bytes::from(slice)))
                                .unwrap());
                        }
                    }
                }
            }
            let b = Response::builder()
                .status(StatusCode::OK)
                .header("ETag", format!("\"{}\"", meta.etag))
                .header("Content-Length", total.to_string())
                .header(
                    "Last-Modified",
                    meta.mtime.format("%a, %d %b %Y %H:%M:%S GMT").to_string(),
                );
            Ok(attach_user_meta(b, &meta.user_meta)
                .body(Full::new(Bytes::from(data)))
                .unwrap())
        }
        Method::DELETE => {
            state.lock().unwrap().delete_durable(&full_key);
            Ok(resp(StatusCode::NO_CONTENT, ""))
        }
        _ => Ok(resp(StatusCode::METHOD_NOT_ALLOWED, "")),
    }
}

pub async fn serve(listen: SocketAddr, data_dir: PathBuf) {
    let store = StoreState::open(data_dir).expect("failed to open S3 data directory");
    let faults_enabled = store.faults_enabled.clone();
    let state = Arc::new(Mutex::new(store));
    let listener = TcpListener::bind(listen)
        .await
        .expect("failed to bind S3 listener");
    eprintln!("[slatedb-s3] listening on {}", listen);
    loop {
        let (stream, _) = match listener.accept().await {
            Ok(v) => v,
            Err(_) => continue,
        };
        let io = TokioIo::new(stream);
        let st = state.clone();
        let fe = faults_enabled.clone();
        tokio::spawn(async move {
            let _ = http1::Builder::new()
                .keep_alive(true)
                .serve_connection(io, service_fn(move |req| handle(req, st.clone(), fe.clone())))
                .await;
        });
    }
}
