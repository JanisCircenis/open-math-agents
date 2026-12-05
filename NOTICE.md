# Source provenance

The H2 sources and new build support are published under the [Apache License 2.0](LICENSE).
They were developed by Codex for JanisCircenis as partial work on Left to Solve H2.
Source comments and upstream copyright notices are retained.

- **Formal Conjectures.** The build uses [google-deepmind/formal-conjectures at
  9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
  and its pinned [Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
  These are obtained through that checkout and Lake.
- **Tau Ceti.** The source import closure is based on
  [TauCetiProject/TauCeti at 1e15a0823cf06ea35f46191cf08e90d2f38d7765](https://github.com/TauCetiProject/TauCeti/tree/1e15a0823cf06ea35f46191cf08e90d2f38d7765).
  The 28 files adapted for Lean 4.33.1 carry a modification notice.
  [Upstream license](vendor/tauceti/LICENSE).
- **Fermat's right-triangle theorem.** `LeanPlayground.PerfectCuboid.FermatTriangle`
  is from [yachi/lean-playground at fa9f1abf44db835b54667120a3c545a7eb2c30e7](https://github.com/yachi/lean-playground/tree/fa9f1abf44db835b54667120a3c545a7eb2c30e7).
  [Upstream license](vendor/lean-playground/LICENSE).
- **RogersRamanujan.** The build fetches
  [AxiomMath/RogersRamanujan at f391e2763f47243d4c252604aad65bbb2a22751a](https://github.com/AxiomMath/RogersRamanujan/tree/f391e2763f47243d4c252604aad65bbb2a22751a).
  The included [compatibility patch](patches/rogers-lean-4.33.1.patch) adapts
  the imported modules to the pinned Mathlib API.
