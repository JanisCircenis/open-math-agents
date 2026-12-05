import H2WidthOneModularity

/-! Compare the pinned H2 matrix with the matrix-level normalization in the
Tau Ceti Fricke API. The comparison uses only Mathlib. -/
namespace H2FrickeMatrixPort

open Matrix CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm CongruenceSubgroup

/-- The dilation definition gives the literal matrix used by Tau Ceti. -/
theorem frickeMatrix_val (N : ℕ) [NeZero N] :
    (H2WidthOneModularity.frickeMatrix N).val = !![0, -1; (N : ℝ), 0] := by
  have hS : (ModularGroup.S : GL (Fin 2) ℝ).val = !![0, -1; 1, 0] := by
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = _
    rw [ModularGroup.coe_S]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hD : (H2WidthOneModularity.dilation N).val = !![(N : ℝ), 0; 0, 1] := rfl
  rw [H2WidthOneModularity.frickeMatrix, Units.val_mul, hS, hD, Matrix.mul_fin_two]
  simp

/-- Any implementation using the same entries gives the same slash operator.
The standard weight-dependent normalization is the identity in weight two. -/
theorem fricke_slash_of_normalized_matrix_eigen {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (W : GL (Fin 2) ℝ)
    (hW : W.val = !![0, -1; (N : ℝ), 0]) {w : ℂ}
    (h : (((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ ((2 : ℤ) - 2)) •
      ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] W) = w • (⇑f : ℍ → ℂ)) :
    ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] H2WidthOneModularity.frickeMatrix N) =
      w • (⇑f : ℍ → ℂ) := by
  have he : W = H2WidthOneModularity.frickeMatrix N :=
    Units.ext (hW.trans (frickeMatrix_val N).symm)
  simpa only [he, sub_self, zpow_zero, one_smul] using h

#print axioms frickeMatrix_val
#print axioms fricke_slash_of_normalized_matrix_eigen

end H2FrickeMatrixPort
