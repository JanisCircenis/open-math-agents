import H2TauCetiFrickeMatrix
import H2FrickeMellinPort

/-! The upstream Fricke matrix and the exact Hasse–Weil reflection on the
same pinned Mathlib build. -/
namespace H2TauCetiFrickeMellin

open Filter CongruenceSubgroup UpperHalfPlane
open scoped Topology MatrixGroups CongruenceSubgroup ModularForm

/-- Weight-two curve coefficients and eigenvector data in Tau Ceti's
normalization give the reflection with sign `-w`. -/
theorem signed_reflection_of_tauceti_matrix_eigen
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    {w : ℂ}
    (hEigen : TauCeti.atkinLehnerNormalizer N 2 •
      ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ N) = w • (⇑f : ℍ → ℂ))
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ c : ℝ,
      let Z := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      Z =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * Z (2 - s) :=
  H2FrickeMellinPort.signed_reflection_of_fricke_slash E f
    (H2TauCetiFrickeMatrix.fricke_slash_of_tauceti_matrix_eigen f hEigen) hCoeff hL

#print axioms signed_reflection_of_tauceti_matrix_eigen

end H2TauCetiFrickeMellin
