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

    public static void main(String[] args) throws Exception {
        Class<?> c = new Loader().define(hex(args[0]));
        Object v;
        try {
            java.lang.reflect.Method m = c.getMethod("invoke", Object.class);
            Object inst = c.getDeclaredConstructor().newInstance();
            v = m.invoke(inst, 42L);
        } catch (NoSuchMethodException e1) {
            try {
                java.lang.reflect.Method m = c.getMethod("invoke");
                Object inst = c.getDeclaredConstructor().newInstance();
                v = m.invoke(inst);
            } catch (NoSuchMethodException e2) {
                try {
                    java.lang.reflect.Method m = c.getMethod("meta");
                    Object inst = c.getDeclaredConstructor().newInstance();
                    v = m.invoke(inst);
                } catch (NoSuchMethodException e3) {
                    try {
                        java.lang.reflect.Method m = c.getMethod("valAt", Object.class, Object.class);
                        Object inst = c.getDeclaredConstructor().newInstance();
                        v = m.invoke(inst, 1L, 1L);
                    } catch (NoSuchMethodException e4) {
                        v = c.getMethod("value").invoke(null);
                    }
                }
            }
        }
        System.out.println(RT.printString(v));
    }
}
