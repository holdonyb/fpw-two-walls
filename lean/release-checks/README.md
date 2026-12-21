# Build and audit records for this release

[中文](README.zh.md) · [Run the checks](../README.md) · [Mathematics and sources](../../docs/lean.en.md)

The project was rebuilt in a separate directory from the same Lean sources as the release. Lean and Mathlib are both at 4.31.0. The build reused the pinned third-party cache. Each command had to exit successfully before the next stage.

| Check | Record | Interpretation |
|---|---|---|
| Environment and build | [Version](toolchain.log) · [Build](build.log) · [Check without rebuilding](trace.log) | Build jobs include dependencies. The project itself has 164 modules |
| Axioms | [audit.log](audit.log) | Endpoint dependencies, module list and axiom checks across project declarations |
| Kernel | [Per module](kernel.log) · [Fresh environment](fresh.log) · [Completion marker](PASS.txt) | The first log names modules. The fresh log contains only a start line. The script writes the marker after successful exit |
| Real-plane specification | [Compilation result](contract/Neutral.pass.txt) · [Replay](contract/Neutral.kernel.log) | FPW is off the compilation path. An empty compiler log is expected |
| Match to that specification | [Axioms](contract/LocalMatch.log) · [Replay](contract/LocalMatch.kernel.log) | The proof library supplies a counterexample and refutes the corresponding universal uniqueness statement |
| Layer potential check | [Types and axioms](contract/LayerCheck.log) · [Replay](contract/LayerCheck.kernel.log) | Checks a local analytic inverse for the moving inner wall problem |

Earlier project outputs appear in [evidence](../evidence/). The logs record the checks. An independent review should examine the definitions and rerun the commands.
