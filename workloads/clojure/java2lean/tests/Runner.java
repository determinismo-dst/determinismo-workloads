import java.lang.reflect.Method;

/** Runs each named class's `static String run()` and prints `Class => result`, as the model does. */
public class Runner {
    public static void main(String[] args) throws Exception {
        for (String c : args) {
            Method m = Class.forName(c).getMethod("run");
            try {
                System.out.println(c + " => " + m.invoke(null));
            } catch (java.lang.reflect.InvocationTargetException e) {
                System.out.println(c + " => THROWS " + e.getCause().getClass().getName());
            }
        }
    }
}
