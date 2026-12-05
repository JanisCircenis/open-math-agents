import FormalConjectures.Wikipedia.HasseWeil
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
Explicit H2 test for the curve `y² = x³ - x` and the level-32 eta product.
-/

open Filter Set MeasureTheory Complex Asymptotics
open scoped Topology Real ModularForm BigOperators

namespace H2ExplicitCurve32

def curve32 (R : Type) [Ring R] : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩

theorem curve32_elliptic : (curve32 ℚ).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

noncomputable def eta32 (z : ℂ) : ℂ :=
  ModularForm.eta (4 * z) ^ 2 * ModularForm.eta (8 * z) ^ 2

private theorem csqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_nat_mul z 2]
  norm_num

private theorem eta_sq_inversion {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ModularForm.eta (-1 / z) ^ 2 = (z / Complex.I) * ModularForm.eta z ^ 2 := by
  have he := ModularForm.eta_comp_eq_csqrt_I_inv hz
  change ModularForm.eta (-1 / z) =
    (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) at he
  rw [he, mul_pow, mul_pow, inv_pow, csqrt_sq, csqrt_sq]
  simp only [div_eq_mul_inv]
  ring

/-- The raw Fricke equation. With the weight-two slash normalization at
level 32, the eigenvalue is -1. -/
theorem eta32_fricke {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    eta32 (-1 / (32 * z)) = -32 * z ^ 2 * eta32 z := by
  have hz0 : z ≠ 0 := (⟨z, hz⟩ : UpperHalfPlane).ne_zero
  have h4 : 4 * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (4 * z : ℂ).im
    have hz' : 0 < z.im := hz
    simp [Complex.mul_im]
    linarith
  have h8 : 8 * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (8 * z : ℂ).im
    have hz' : 0 < z.im := hz
    simp [Complex.mul_im]
    linarith
  have h4arg : 4 * (-1 / (32 * z)) = -1 / (8 * z) := by
    field_simp [hz0]
    norm_num
  have h8arg : 8 * (-1 / (32 * z)) = -1 / (4 * z) := by
    field_simp [hz0]
    norm_num
  rw [eta32, h4arg, h8arg, eta_sq_inversion h8, eta_sq_inversion h4, eta32]
  have hi : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  simp only [div_eq_mul_inv, hi]
  linear_combination
    (32 * z ^ 2 * ModularForm.eta (4 * z) ^ 2 * ModularForm.eta (8 * z) ^ 2) *
      Complex.I_sq

def traceAt (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card

/-- The finite eta polynomial through degree 17. Factors omitted from the
infinite product begin above degree 17. -/
noncomputable def etaPolynomial17 : Polynomial ℤ :=
  Polynomial.X *
    (∏ k ∈ Finset.range 4, (1 - Polynomial.X ^ (4 * (k + 1))) ^ 2) *
    (∏ k ∈ Finset.range 2, (1 - Polynomial.X ^ (8 * (k + 1))) ^ 2)

private theorem etaPolynomial17_expansion : etaPolynomial17 =
    ((1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 1 +
    ((-2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 5 +
    ((-3 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 9 +
    ((6 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 13 +
    ((2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 17 +
    ((2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 21 +
    ((-1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 25 +
    ((-22 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 29 +
    ((14 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 37 +
    ((21 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 41 +
    ((22 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 45 +
    ((-34 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 49 +
    ((-30 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 53 +
    ((-17 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 57 +
    ((10 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 61 +
    ((62 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 65 +
    ((10 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 69 +
    ((-17 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 73 +
    ((-30 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 77 +
    ((-34 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 81 +
    ((22 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 85 +
    ((21 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 89 +
    ((14 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 93 +
    ((-22 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 101 +
    ((-1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 105 +
    ((2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 109 +
    ((2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 113 +
    ((6 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 117 +
    ((-3 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 121 +
    ((-2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 125 +
    ((1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 129 := by
  simp only [etaPolynomial17, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem trace_values :
    traceAt 3 = 0 ∧ traceAt 5 = -2 ∧ traceAt 7 = 0 ∧ traceAt 11 = 0 ∧
      traceAt 13 = 6 ∧ traceAt 17 = 2 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem finite_trace_agreement :
    (etaPolynomial17.coeff 1 = 1) ∧
    (etaPolynomial17.coeff 3 = traceAt 3) ∧
    (etaPolynomial17.coeff 5 = traceAt 5) ∧
    (etaPolynomial17.coeff 7 = traceAt 7) ∧
    (etaPolynomial17.coeff 9 = (traceAt 3) ^ 2 - 3) ∧
    (etaPolynomial17.coeff 11 = traceAt 11) ∧
    (etaPolynomial17.coeff 13 = traceAt 13) ∧
    (etaPolynomial17.coeff 17 = traceAt 17) := by
  obtain ⟨h3, h5, h7, h11, h13, h17⟩ := trace_values
  norm_num [etaPolynomial17_expansion, Polynomial.coeff_add, Polynomial.coeff_intCast_mul,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_neg,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, h3, h5, h7, h11, h13, h17]

#print axioms eta32_fricke
#print axioms finite_trace_agreement

noncomputable def scale : ℝ := (Real.sqrt 32)⁻¹

theorem scale_pos : 0 < scale := by
  unfold scale
  positivity

private theorem scale_sq : (32 : ℂ) * (scale : ℂ) ^ 2 = 1 := by
  have hr : (32 : ℝ) * scale ^ 2 = 1 := by
    rw [scale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  exact_mod_cast hr

noncomputable def etaKernel (t : ℝ) : ℂ :=
  eta32 (Complex.I * (↑(scale * t) : ℂ))

theorem etaKernel_inv {t : ℝ} (ht : 0 < t) :
    etaKernel (1 / t) = (t : ℂ) ^ 2 * etaKernel t := by
  let z : ℂ := Complex.I * (↑(scale * t) : ℂ)
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im
    simpa [z, Complex.mul_im] using mul_pos scale_pos ht
  have hz0 : z ≠ 0 := (⟨z, hz⟩ : UpperHalfPlane).ne_zero
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have harg : Complex.I * (↑(scale * (1 / t)) : ℂ) = -1 / (32 * z) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hz0)).2
    calc
      _ = (32 * (scale : ℂ) ^ 2) * Complex.I ^ 2 * ((t : ℂ) * (t : ℂ)⁻¹) := by
        dsimp [z]
        push_cast
        rw [one_div]
        ring
      _ = -1 := by rw [scale_sq, Complex.I_sq, mul_inv_cancel₀ ht0]; norm_num
  have hzSq : -32 * z ^ 2 = (t : ℂ) ^ 2 := by
    calc
      _ = -(32 * (scale : ℂ) ^ 2) * Complex.I ^ 2 * (t : ℂ) ^ 2 := by
        dsimp [z]
        push_cast
        ring
      _ = _ := by rw [scale_sq, Complex.I_sq]; ring
  change eta32 (Complex.I * (↑(scale * (1 / t)) : ℂ)) = (t : ℂ) ^ 2 * eta32 z
  rw [harg, eta32_fricke hz, hzSq]

/-- Reflection of the Mellin transform of the explicit normalized eta kernel. -/
theorem eta32_mellin_reflection (s : ℂ) :
    mellin etaKernel s = mellin etaKernel (2 - s) := by
  have htrans :
      mellin (fun t : ℝ => etaKernel t⁻¹) (-s) =
        mellin (fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • etaKernel t) (-s) := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hg := etaKernel_inv ht
    simp only [one_div] at hg
    simp only [hg, ← Complex.cpow_natCast, Nat.cast_ofNat, smul_eq_mul]
  rw [mellin_comp_inv, neg_neg, mellin_cpow_smul, show -s + 2 = 2 - s by ring] at htrans
  exact htrans

#print axioms etaKernel_inv
#print axioms eta32_mellin_reflection

theorem qparam_axis (h t : ℝ) :
    Function.Periodic.qParam h (Complex.I * (t : ℂ)) =
      (Real.exp (-(2 * Real.pi * t) / h) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  have hi : Complex.I * (Complex.I * (t : ℂ)) = -(t : ℂ) := by
    rw [← mul_assoc, ← pow_two, Complex.I_sq]
    ring
  calc
    _ = (2 * (Real.pi : ℂ)) * (Complex.I * (Complex.I * (t : ℂ))) / (h : ℂ) := by ring
    _ = _ := by rw [hi]; ring

private theorem eta_norm_axis (t : ℝ) (ht : 0 < t) :
    ‖ModularForm.eta (Complex.I * (t : ℂ))‖ ≤ Real.exp (-(2 * Real.pi * t) / 24) := by
  let z : ℂ := Complex.I * (t : ℂ)
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im
    simpa [z, Complex.mul_im] using ht
  let q : ℝ := Real.exp (-(2 * Real.pi * t))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity [Real.pi_pos]))
  have hnorm (n : ℕ) : ‖1 - ModularForm.eta_q n z‖ ≤ 1 := by
    have hqz : Function.Periodic.qParam 1 z = (q : ℂ) := by
      simpa only [z, q, div_one] using qparam_axis 1 t
    rw [show ModularForm.eta_q n z = (Function.Periodic.qParam 1 z) ^ (n + 1) from rfl, hqz,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    have hn0 : 0 ≤ q ^ (n + 1) := pow_nonneg hq0.le _
    have hn1 : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn1)]
    linarith
  have hprod :=
    (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hz).hasProd.tendsto_prod_nat
  have hbound : ‖∏' n, (1 - ModularForm.eta_q n z)‖ ≤ 1 := by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp hprod) (Eventually.of_forall ?_)
    intro n
    rw [Function.comp_apply, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hnorm j)
  change ‖ModularForm.eta z‖ ≤ _
  rw [ModularForm.eta, norm_mul, show Function.Periodic.qParam 24 z =
    (Real.exp (-(2 * Real.pi * t) / 24) : ℂ) from qparam_axis 24 t,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hbound

private theorem eta32_norm_axis (t : ℝ) (ht : 0 < t) :
    ‖eta32 (Complex.I * (t : ℂ))‖ ≤ Real.exp (-(2 * Real.pi) * t) := by
  have h4 : 4 * (Complex.I * (t : ℂ)) = Complex.I * (↑(4 * t) : ℂ) := by
    push_cast
    ring
  have h8 : 8 * (Complex.I * (t : ℂ)) = Complex.I * (↑(8 * t) : ℂ) := by
    push_cast
    ring
  rw [eta32, h4, h8, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ Real.exp (-(2 * Real.pi * (4 * t)) / 24) ^ 2 *
        Real.exp (-(2 * Real.pi * (8 * t)) / 24) ^ 2 := by
      gcongr <;> apply eta_norm_axis <;> positivity
    _ = _ := by
      rw [pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

private theorem etaKernel_continuous : ContinuousOn etaKernel (Set.Ioi 0) := by
  intro t ht
  have hpos : 0 < t := ht
  have hz (b : ℂ) (hb : b.im = 0) (hbr : 0 < b.re) :
      b * (Complex.I * (↑(scale * t) : ℂ)) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (b * (Complex.I * (↑(scale * t) : ℂ))).im
    simp [Complex.mul_im, hb]
    exact mul_pos hbr (mul_pos scale_pos hpos)
  have h4 := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
    (hz 4 (by norm_num) (by norm_num))).continuousAt
  have h8 := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
    (hz 8 (by norm_num) (by norm_num))).continuousAt
  have hc4 : ContinuousAt (fun x : ℝ => 4 * (Complex.I * (↑(scale * x) : ℂ))) t := by fun_prop
  have hc8 : ContinuousAt (fun x : ℝ => 8 * (Complex.I * (↑(scale * x) : ℂ))) t := by fun_prop
  have hEta4 : ContinuousAt (ModularForm.eta ∘ (fun x : ℝ => 4 * (Complex.I * (↑(scale * x) : ℂ)))) t :=
    ContinuousAt.comp' (f := fun x : ℝ => 4 * (Complex.I * (↑(scale * x) : ℂ)))
      (g := ModularForm.eta) h4 hc4
  have hEta8 : ContinuousAt (ModularForm.eta ∘ (fun x : ℝ => 8 * (Complex.I * (↑(scale * x) : ℂ)))) t :=
    ContinuousAt.comp' (f := fun x : ℝ => 8 * (Complex.I * (↑(scale * x) : ℂ)))
      (g := ModularForm.eta) h8 hc8
  convert ((hEta4.pow 2).mul (hEta8.pow 2)).continuousWithinAt using 1
  funext x
  rfl

private theorem etaKernel_rapid_decay (r : ℝ) :
    etaKernel =O[atTop] (fun t : ℝ => t ^ r) := by
  have h : etaKernel =O[atTop] (fun t : ℝ => Real.exp (-(2 * Real.pi * scale) * t)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hb := eta32_norm_axis (scale * t) (mul_pos scale_pos ht)
    simpa only [etaKernel, mul_assoc, neg_mul] using hb
  exact h.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity [Real.pi_pos, scale_pos]) r).isBigO

private noncomputable def etaFEPair : WeakFEPair ℂ where
  f := etaKernel
  g := etaKernel
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := etaKernel_continuous.locallyIntegrableOn measurableSet_Ioi
  hg_int := etaKernel_continuous.locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq t ht := by
    have hpos : 0 < t := ht
    simpa [smul_eq_mul] using etaKernel_inv hpos
  hf_top r := by simpa using etaKernel_rapid_decay r
  hg_top r := by simpa using etaKernel_rapid_decay r

private theorem etaFEPair_strong : IsStrongFEPair etaFEPair := ⟨rfl, rfl⟩

/-- The reflected Mellin transform is entire. The weak FE pair actually
has vanishing constant terms, so the transform is genuinely convergent. -/
theorem eta32_mellin_entire : Differentiable ℂ (mellin etaKernel) := by
  exact etaFEPair_strong.Λ_eq ▸ etaFEPair_strong.differentiable_Λ

theorem eta32_mellin_convergent (s : ℂ) : MellinConvergent etaKernel s :=
  (etaFEPair_strong.hasMellin s).1

#print axioms eta32_mellin_entire
#print axioms eta32_mellin_convergent

noncomputable def completionExponent : ℝ :=
  -Real.log scale - Real.log (2 * Real.pi)

/-- Remove the conductor and Gamma factors from the normalized eta Mellin transform. -/
noncomputable def etaL (s : ℂ) : ℂ :=
  Complex.exp ((Real.log scale : ℂ) * s) * (2 * (Complex.Gammaℂ s)⁻¹) * mellin etaKernel s

theorem etaL_entire : Differentiable ℂ etaL := by
  have he : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log scale : ℂ) * s)) := by
    fun_prop
  have hc : Differentiable ℂ (fun _ : ℂ => (2 : ℂ)) := differentiable_const _
  exact (he.mul (hc.mul Complex.differentiable_Gammaℂ_inv)).mul eta32_mellin_entire

theorem complete_etaL {s : ℂ} (hs : 0 < s.re) :
    Complex.exp ((completionExponent : ℂ) * s) * Complex.Gamma s * etaL s =
      mellin etaKernel s := by
  let p : ℝ := 2 * Real.pi
  let x : ℂ := (Real.log scale : ℂ) * s
  let y : ℂ := (Real.log p : ℂ) * s
  have hp : 0 < p := Real.two_pi_pos
  have hpCast : (2 * (Real.pi : ℂ)) = (p : ℂ) := by simp [p]
  have hArg : ((completionExponent : ℂ) * s) = -x + -y := by
    dsimp [completionExponent, x, y, p]
    push_cast
    ring
  have hGamma : Complex.Gammaℂ s = 2 * Complex.exp (-y) * Complex.Gamma s := by
    have hexponent : (Real.log p : ℂ) * (-s) = -y := by dsimp [y]; ring
    rw [Complex.Gammaℂ_def, hpCast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le, hexponent]
  have hx : Complex.exp (-x) * Complex.exp x = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hg : (Complex.exp (-y) * Complex.Gamma s) * (2 * (Complex.Gammaℂ s)⁻¹) = 1 := by
    rw [hGamma]
    field_simp [Complex.exp_ne_zero, Complex.Gamma_ne_zero_of_re_pos hs]
  calc
    _ = (Complex.exp (-x) * Complex.exp x) *
        ((Complex.exp (-y) * Complex.Gamma s) * (2 * (Complex.Gammaℂ s)⁻¹)) *
        mellin etaKernel s := by
      rw [hArg, Complex.exp_add, etaL]
      change Complex.exp (-x) * Complex.exp (-y) * Complex.Gamma s *
        (Complex.exp x * (2 * (Complex.Gammaℂ s)⁻¹) * mellin etaKernel s) = _
      ring
    _ = _ := by rw [hx, hg, one_mul, one_mul]

/-- The outstanding input for the curve is agreement with the actual
Mathlib Hasse--Weil series. Given that agreement, the local reflection in
PR #150866 holds with sign +1, for any permitted continuation. -/
theorem curve_reflection_of_series_identity
    (hMatch : ∀ s : ℂ, 3 / 2 < s.re → etaL s = (curve32 ℚ).LSeries s)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve32 ℚ) L) :
    ∃ c : ℝ,
      let F := fun s : ℂ =>
        Complex.exp ((c : ℂ) * s) * Complex.Gamma s ^ Module.finrank ℚ ℚ * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] fun s => F (2 - s) := by
  have hEta : HasseWeil.HasMeromorphicContinuation (curve32 ℚ) etaL :=
    ⟨fun z => (etaL_entire.analyticAt z).meromorphicAt, hMatch⟩
  have hGerm := HasseWeil.HasMeromorphicContinuation.unique hL hEta 1
  let R (s : ℂ) := 2 - s
  have hCenter : R 1 = 1 := by norm_num [R]
  have hR : Tendsto R (𝓝[≠] (1 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    have hCont : Continuous R := continuous_const.sub continuous_id
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hAt : ContinuousAt R (1 : ℂ) := hCont.continuousAt
      simpa only [hCenter] using hAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s ≠ (1 : ℂ) at hs
      change R s ≠ 1
      intro he
      apply hs
      calc
        s = 2 - R s := by simp [R]
        _ = 1 := by rw [he]; norm_num
  have hPos : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    Filter.eventually_of_mem
      (nhdsWithin_le_nhds ((Complex.isOpen_re_gt 0).mem_nhds (by norm_num)))
      (fun _ hs => hs)
  let F (z : ℂ) := Complex.exp ((completionExponent : ℂ) * z) * Complex.Gamma z * L z
  have hComplete {s : ℂ} (hSame : L s = etaL s) (hRe : 0 < s.re) :
      F s = mellin etaKernel s := by
    dsimp [F]
    rw [hSame]
    exact complete_etaL hRe
  refine ⟨completionExponent, ?_⟩
  simp only [Module.finrank_self, pow_one]
  change F =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => F (R s))
  filter_upwards [hGerm, hR.eventually hGerm, hPos, hR.eventually hPos] with s hs hsR hp hpR
  calc
    F s = mellin etaKernel s := hComplete hs hp
    _ = mellin etaKernel (R s) := eta32_mellin_reflection s
    _ = F (R s) := (hComplete hsR hpR).symm

#print axioms curve_reflection_of_series_identity

/-- The good-reduction trace vanishes at every odd prime inert in ℚ(i). -/
theorem traceAt_inert {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) : traceAt p = 0 := by
  let rhs (x : ZMod p) := x ^ 3 - x
  let χ (x : ZMod p) := quadraticChar (ZMod p) (rhs x)
  have hc : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = rhs xy.1)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = rhs x)).card := by
    simp only [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsqrt (u : ZMod p) :
      ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = u)).card : ℤ) =
      quadraticChar (ZMod p) u + 1 := by
    have he : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = u)) =
        {y : ZMod p | y ^ 2 = u}.toFinset := by
      ext y
      simp
    rw [he]
    exact quadraticChar_card_sqrts hchar u
  have ht : traceAt p = -(∑ x : ZMod p, χ x) := by
    change (p : ℤ) - ↑(Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = rhs xy.1)).card = _
    rw [hc, Nat.cast_sum]
    simp only [hsqrt, χ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ZMod.card, mul_one]
    ring
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    exact fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp
  let e : ZMod p ≃ ZMod p := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have hsym : (∑ x : ZMod p, χ x) = -(∑ x : ZMod p, χ x) := by
    calc
      _ = ∑ x : ZMod p, χ (-(x : ZMod p)) := (Equiv.sum_comp e χ).symm
      _ = ∑ x : ZMod p, -χ x := by
        apply Finset.sum_congr rfl
        intro x _
        have hr : rhs (-x) = -rhs x := by dsimp [rhs]; ring
        dsimp only [χ]
        rw [hr, neg_eq_neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = _ := Finset.sum_neg_distrib χ
  omega

/-- All finite eta products have support only at exponents 1 modulo 4.
The two cutoffs may be chosen independently. -/
theorem eta_truncation_coeff_eq_zero
    (a b k : ℕ) (hk : k % 4 ≠ 0) :
    (Polynomial.X *
      (∏ j ∈ Finset.range a, (1 - Polynomial.X ^ (4 * (j + 1))) ^ 2) *
      (∏ j ∈ Finset.range b, (1 - Polynomial.X ^ (8 * (j + 1))) ^ 2)
        : Polynomial ℤ).coeff (k + 1) = 0 := by
  let P : Polynomial ℤ :=
    (∏ j ∈ Finset.range a, (1 - Polynomial.X ^ (j + 1)) ^ 2) *
    (∏ j ∈ Finset.range b, (1 - Polynomial.X ^ (2 * (j + 1))) ^ 2)
  have hExpand :
      Polynomial.expand ℤ 4 P =
        (∏ j ∈ Finset.range a, (1 - Polynomial.X ^ (4 * (j + 1))) ^ 2) *
        (∏ j ∈ Finset.range b, (1 - Polynomial.X ^ (8 * (j + 1))) ^ 2) := by
    have hPower : ((Polynomial.X : Polynomial ℤ) ^ 4) ^ 2 = Polynomial.X ^ 8 := by
      rw [← pow_mul]
    simp [P, pow_mul, hPower]
  rw [mul_assoc, ← hExpand, Polynomial.coeff_X_mul,
    Polynomial.coeff_expand (by decide : 0 < 4)]
  exact if_neg (by omega)

#print axioms traceAt_inert
#print axioms eta_truncation_coeff_eq_zero

end H2ExplicitCurve32
