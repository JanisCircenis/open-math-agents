import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import H2FrickeMatrixPort

/-! The two checked upstream definitions in the pinned Fricke calculation. -/
namespace H2TauCetiFrickeMatrix

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm CongruenceSubgroup

/-- The actual Tau Ceti matrix and weight factor give the H2 slash relation. -/
theorem fricke_slash_of_tauceti_matrix_eigen {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N) 2) {w : ℂ}
    (h : TauCeti.atkinLehnerNormalizer N 2 •
      ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ N) = w • (⇑f : ℍ → ℂ)) :
    ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] H2WidthOneModularity.frickeMatrix N) =
      w • (⇑f : ℍ → ℂ) := by
  apply H2FrickeMatrixPort.fricke_slash_of_normalized_matrix_eigen f (TauCeti.frickeGL ℝ N)
    TauCeti.coe_frickeGL
  exact h

#print axioms fricke_slash_of_tauceti_matrix_eigen

end H2TauCetiFrickeMatrix
