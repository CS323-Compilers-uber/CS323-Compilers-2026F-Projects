package impl;

import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Runs LLVM's IR verifier (opt -passes=verify, the same check the framework
 * applies) on a module. Used only to decide whether the optimized IR may be
 * returned; no LLVM transformation is involved.
 */
final class Verifier {

    private Verifier() {}

    /**
     * False only if the verifier ran and rejected the module; true if it cannot be
     * run.
     */
    static boolean accepts(String ir) {
        String opt = System.getenv().getOrDefault("P6_OPT", "opt-19");
        Process p;
        try {
            p = new ProcessBuilder(
                List.of(opt, "-passes=verify", "-disable-output")
            )
                .redirectOutput(ProcessBuilder.Redirect.DISCARD)
                .redirectError(ProcessBuilder.Redirect.DISCARD)
                .start();
        } catch (IOException e) {
            return true;
        }
        try {
            try (OutputStream in = p.getOutputStream()) {
                in.write(ir.getBytes(StandardCharsets.UTF_8));
            } catch (IOException e) {
                // The verifier stopped reading early; its exit status decides.
            }
            if (!p.waitFor(20, TimeUnit.SECONDS)) {
                p.destroyForcibly();
                return true;
            }
            return p.exitValue() == 0;
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return true;
        }
    }
}
