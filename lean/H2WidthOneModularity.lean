import H2RationalEuler

/-! The width-one modularity statement needed by the rational H2 proof,
and the comparison of the matrix and Mellin conventions for Fricke. -/
namespace H2WidthOneModularity

open Complex CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open Matrix
open scoped MatrixGroups ModularForm CongruenceSubgroup

local notation "twoPos" => (by decide : (0 : ℤ) < 2)

/-- The dilation matrix `diag(N,1)`. -/
noncomputable def dilation (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(N : ℝ), 0; 0, 1]
    (by simp [NeZero.ne N])

/-- The Fricke matrix `[0,-1;N,0] = S * diag(N,1)`. -/
noncomputable def frickeMatrix (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  (ModularGroup.S : GL (Fin 2) ℝ) * dilation N

/-- The corrected modularity input for this H2 route. The Euler factor
condition includes the bad primes. Weight two needs no additional
normalization of the Fricke slash operator. -/
def HasWidthOneModularity (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2) (w : ℂ),
    (w = 1 ∨ w = -1) ∧
    (∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix (N : ℕ)) = w • (⇑f : ℍ → ℂ)

/-- The general existence statement, expressed entirely in the pinned
Mathlib types. -/
def WidthOneModularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], HasWidthOneModularity E

private theorem dilation_det (N : ℕ) [NeZero N] :
    (dilation N).det.val = (N : ℝ) := by
  rw [GeneralLinearGroup.val_det_apply]
  change Matrix.det !![(N : ℝ), 0; 0, 1] = _
  simp

/-- The matrix slash relation of a weight-two Fricke eigenform implies
exactly the axis relation required by Mathlib's Mellin functional equation. -/
theorem fricke_axis_of_slash {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) {w : ℂ}
    (hFricke : ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix N) = w • (⇑f : ℍ → ℂ))
    (t : ℝ) (ht : 0 < t) :
    (ModularForm.weakFEPair twoPos f).g t =
      (w * (((N : ℝ)⁻¹ : ℝ) : ℂ)) * (ModularForm.weakFEPair twoPos f).f ((N : ℝ)⁻¹ * t) := by
  let a : ℝ := (N : ℝ)⁻¹
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < a := inv_pos.mpr hN
  have hs : 0 < a * t := mul_pos ha ht
  have hNa : (N : ℝ) * (a * t) = t := by
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  let τ : ℍ := ofComplex (I * (a * t : ℝ))
  have hd : 0 < (dilation N).det.val := dilation_det N ▸ hN
  have hτ : dilation N • τ = ofComplex (I * (t : ℂ)) := by
    ext
    rw [coe_smul_of_det_pos hd, ofComplex_apply_of_im_pos (by simpa)]
    have him : 0 < (I * (a * t : ℝ) : ℂ).im := by simpa using hs
    simp [num, denom, dilation, τ, ofComplex_apply_of_im_pos him]
    calc
      (N : ℂ) * (I * ((a : ℂ) * (t : ℂ))) = I * ((N : ℂ) * ((a : ℂ) * (t : ℂ))) := by ring
      _ = I * (t : ℂ) := by exact congrArg (fun z : ℂ => I * z) (by exact_mod_cast hNa)
  have hden : denom (dilation N) τ = 1 := by simp [denom, dilation]
  have h := congrFun hFricke τ
  rw [frickeMatrix, SlashAction.slash_mul, ModularForm.slash_apply, hτ, hden,
    σ, if_pos hd, dilation_det N, abs_of_pos hN] at h
  change _ = w * f τ at h
  have hG : (ModularForm.weakFEPair twoPos f).g t * (N : ℂ) = w * f τ := by
    change ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ))
      (ofComplex (I * (t : ℂ))) * (N : ℂ) = w * f τ
    simpa using h
  change (ModularForm.weakFEPair twoPos f).g t = (w * (a : ℂ)) * f τ
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply (eq_div_iff hNC).2 at hG
  rw [hG]
  simp only [a, ofReal_inv, ofReal_natCast, div_eq_mul_inv]
  ring

/-- A form with the correct local polynomial identities and signed Fricke
eigenrelation supplies the corrected modularity statement for its curve. -/
theorem hasWidthOneModularity_of_local_polynomial_match (E : WeierstrassCurve ℚ)
    (N : ℕ+) (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (hw : w = 1 ∨ w = -1)
    (hFricke : ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix (N : ℕ)) = w • (⇑f : ℍ → ℂ))
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ a b : ℕ, a.Coprime b →
      (qExpansion 1 f).coeff (a * b) = (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b)
    (hDen : ∀ v : H2Curve32LocalFactors.Place,
      PowerSeries.map (Int.castRingHom ℂ) (H2RationalEuler.localDenominator E v) *
        H2RationalEuler.modularPrimeSeries f (H2Curve32LocalFactors.rationalPrime v) = 1) :
    HasWidthOneModularity E :=
  ⟨N, f, w, hw, H2RationalEuler.coefficients_of_local_polynomial_match E f hOne hMul hDen,
    hFricke⟩

#print axioms hasWidthOneModularity_of_local_polynomial_match
#print axioms HasWidthOneModularity
#print axioms fricke_axis_of_slash

end H2WidthOneModularity
