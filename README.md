# H2 Lean reuse bundle

Checked work on [Left to Solve H2][h2], the rank-parity step of weak BSD. The
bundle includes the rational example, the general-purpose lemmas developed
alongside it, and the Lean dependencies needed to rebuild them. The full H2
statement, which ranges over number fields, remains open in this work.

## Entry points

| Module | What it provides |
| --- | --- |
| [H2Curve32Case](lean/H2Curve32Case.lean) | The H2 conclusion for \(y^2=x^3-x\) over \(\mathbb Q\). [Coefficient match](lean/H2Curve32LSeries.lean), [signed reflection](lean/H2Curve32Mellin.lean), [central nonvanishing](lean/H2Curve32Nonvanishing.lean), and [Mordell–Weil rank zero](lean/H2Curve32Rank.lean) are available separately. |
| [H2TauCetiNewformPort](lean/H2TauCetiNewformPort.lean) | Signed reflection from a weight-two newform, trivial nebentypus, and the matching width-one coefficients. |
| [H2KummerTensor](lean/H2KummerTensor.lean) | The global \(2^\infty\)-Kummer injection and its image, with the source expressed as the tensor product of rational points and \(\mathbb Q_2/\mathbb Z_2\). |
| [H2QuadraticSelmerCorank](lean/H2QuadraticSelmerCorank.lean) | Comparison of the minus part of the quadratic deck action with the twist, and the corank sum under finite-corank hypotheses. |
| [H2GoodUnramifiedCompletionSign](lean/H2GoodUnramifiedCompletionSign.lean) | Norm surjectivity and the sign calculation at odd unramified good reduction in the checked completion setting. |
| [H2RamifiedCompletionIndex](lean/H2RamifiedCompletionIndex.lean) | At odd ramified good reduction, the norm index equals the order of the residue two-torsion group, or one plus the number of roots of the two-division cubic. |
| [H2RamifiedGoodReductionSign](lean/H2RamifiedGoodReductionSign.lean) | Evaluation of the finite Gauss factor and its match with the norm sign. The root-number interface takes the classical local epsilon-factor values as hypotheses. |
| [H2ArithmeticQuadraticParity](lean/H2ArithmeticQuadraticParity.lean) | The conditional global parity calculation, with its remaining inputs stated separately. |

## Clean rebuild verification

The full source rebuild passed on Windows with Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). It started from an
empty bundle build directory and used the pinned Formal Conjectures and Mathlib
environment. The checker compiled every bundle source and its vendored or
fetched Lean dependencies. All five entry-point axiom audits passed.

| Source group | Modules compiled |
| --- | ---: |
| H2 sources and aggregate check | 127 |
| LeanPlayground | 1 |
| RogersRamanujan | 73 |
| TauCeti | 196 |
| **Total** | **397** |

The verified source commit is [55878a7](https://github.com/JanisCircenis/open-math-agents/tree/55878a73334ece5b33c75a437779486e60efc641).

## Remaining work

- **General analytic input.** Produce a matching newform and the equality with the
  width-one Hasse–Weil coefficients for arbitrary rational curves in the pinned
  library. The Mellin argument starts from such a match. To reach H2, the
  analytic argument must also cover the number fields quantified over in H2.
- **Global parity.** The quadratic corank identity is available. The conditional
  global theorem still needs Kramer's global norm-index comparison, a complete
  match with local signs at the relevant places (including bad and dyadic
  reduction), the Hilbert-sign product formula in this setup, and the appropriate
  parity input for the auxiliary twist. In particular, the bundle does not prove
  the Dokchitser–Dokchitser \(2\)-primary Selmer parity theorem.
- **From Selmer corank to Mordell–Weil parity.** The supplied Fricke comparison
  uses finiteness of the base curve's \(2\)-primary Tate–Shafarevich group. That
  finiteness is an input.

## Build and import

Requirements are Git, Python 3, Lean 4.33.1 through Elan, and the pinned
Formal Conjectures checkout. The commands below run from the Formal
Conjectures directory. Paths are examples and may be absolute.

```sh
git clone --branch h2-lean-bundle --single-branch https://github.com/JanisCircenis/open-math-agents.git h2-lean-bundle
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build +FormalConjectures.Wikipedia.HasseWeil +FormalConjectures.Wikipedia.ModularityConjecture +FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich +FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup
lake env python ../h2-lean-bundle/scripts/check.py --build-dir ../h2-lean-bundle/.build/check
```

The check uses a fresh directory, rebuilds every bundled module, and checks
the explicit axiom reports against Lean's standard foundations. The checker
fetches the pinned RogersRamanujan sources and applies the included
compatibility patch. Use `--rogers-source PATH` for a local mirror of that
revision. Use `--jobs N` to choose build concurrency. The build directory must
be fresh for each run.

To use the compiled modules, append the absolute `.build/check/olean` path to
`LEAN_PATH` when running Lean under the same Formal Conjectures Lake
environment. The path separator is `:` on Unix and `;` on Windows. Then import
the desired module, for example:

```lean
import H2RamifiedCompletionIndex
import H2RamifiedGoodReductionSign

#check H2RamifiedNorm.ramifiedCompletionNormIndex_eq_rootCount
#check H2RamifiedNorm.ramifiedGoodReduction_local_sign_from_rootValues
```

See [source provenance and licenses](NOTICE.md) for all dependency revisions.

[h2]: https://lefttosolve.com/p/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2
