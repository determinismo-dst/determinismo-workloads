import clojure.lang.RT;

/** Loads bytes produced by the Lean class-file encoder and invokes clj.lean.Lit.value. */
public final class BytecodeRun {
    static final class Loader extends ClassLoader {
        Class<?> define(byte[] bytes) {
            return defineClass(null, bytes, 0, bytes.length);
        }
    }

    static byte[] hex(String s) {
        byte[] out = new byte[s.length() / 2];
        for (int i = 0; i < out.length; i++) {
            out[i] = (byte) Integer.parseInt(s.substring(i * 2, i * 2 + 2), 16);
        }
        return out;
    }

    static Object defaultValue(Class<?> p) {
        if (!p.isPrimitive()) return null;
        if (p == long.class) return 0L;
        if (p == int.class) return 0;
        if (p == short.class) return (short) 0;
        if (p == byte.class) return (byte) 0;
        if (p == char.class) return (char) 0;
        if (p == boolean.class) return false;
        if (p == float.class) return 0f;
        if (p == double.class) return 0d;
        return null;
    }

    static Object instantiate(Class<?> c) throws Exception {
        try {
            return c.getDeclaredConstructor().newInstance();
        } catch (NoSuchMethodException e) {
            for (java.lang.reflect.Constructor<?> k : c.getDeclaredConstructors()) {
                Class<?>[] ps = k.getParameterTypes();
                Object[] as = new Object[ps.length];
                for (int i = 0; i < ps.length; i++) as[i] = defaultValue(ps[i]);
                return k.newInstance(as);
            }
            throw e;
        }
    }

    public static void main(String[] args) throws Exception {
        Class<?> c = new Loader().define(hex(args[0]));
        Object v;
        try {
            java.lang.reflect.Method m = c.getDeclaredMethod("invoke", Object.class);
            Object inst = instantiate(c);
            v = m.invoke(inst, 42L);
        } catch (NoSuchMethodException e1) {
            try {
                java.lang.reflect.Method m = c.getDeclaredMethod("invoke", Object.class, Object.class);
                Object inst = instantiate(c);
                v = m.invoke(inst, 42L, 8L);
            } catch (NoSuchMethodException e2) {
            try {
                java.lang.reflect.Method m = c.getDeclaredMethod("invoke");
                Object inst = instantiate(c);
                v = m.invoke(inst);
            } catch (NoSuchMethodException e2b) {
                try {
                    java.lang.reflect.Method m = c.getDeclaredMethod("meta");
                    Object inst = instantiate(c);
                    v = m.invoke(inst);
                } catch (NoSuchMethodException e3) {
                    try {
                        java.lang.reflect.Method m = c.getDeclaredMethod("valAt", Object.class, Object.class);
                        Object inst = instantiate(c);
                        v = m.invoke(inst, 1L, 1L);
                    } catch (NoSuchMethodException e4) {
                        try {
                            java.lang.reflect.Method m = c.getDeclaredMethod("valAt", Object.class);
                            Object inst = instantiate(c);
                            v = m.invoke(inst, 1L);
                        } catch (NoSuchMethodException e5) {
                            v = c.getDeclaredMethod("value").invoke(null);
                        }
                    }
                }
            }
            }
        }
        System.out.println(RT.printString(v));
    }
}
