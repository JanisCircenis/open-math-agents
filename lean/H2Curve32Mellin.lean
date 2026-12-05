import H2ExplicitCurve32
import H2Curve32EtaAnalytic
import H2Curve32EtaBound
import H2Curve32LSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Termwise Mellin integration and reflection for the level-32 curve. -/

open Filter Set MeasureTheory Complex
open scoped Topology Real

namespace H2Curve32Mellin

open H2ExplicitCurve32 H2Curve32EtaCoefficients H2Curve32EtaAnalytic H2Curve32EtaBound

noncomputable def rate : ℝ := 2 * Real.pi * scale

theorem rate_pos : 0 < rate := mul_pos Real.two_pi_pos scale_pos

private noncomputable def a (n : ℕ) : ℂ := ((PowerSeries.coeff n etaQ : ℤ) : ℂ)

private theorem a_zero : a 0 = 0 := by
  simp [a, H2Curve32GaussianEuler.eta_coeff_even (n := 0) (by decide)]

private noncomputable def expTerm (n : ℕ) (t : ℝ) : ℂ :=
  a n * (Real.exp (-(rate * (n : ℝ) * t)) : ℂ)

private noncomputable def integrand (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^(s-1) * expTerm n t

private theorem etaKernel_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => expTerm n t) (etaKernel t) := by
  let z : ℂ := Complex.I * ((scale*t : ℝ) : ℂ)
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im
    simpa [z, Complex.mul_im] using mul_pos scale_pos ht
  have he := analytic_eta_hasSum hz
  change HasSum _ (eta32 z) at he
  change HasSum _ (eta32 z)
  apply he.congr_fun
  intro n
  unfold expTerm a
  have hq : Function.Periodic.qParam 1 z = (Real.exp (-(rate*t)) : ℂ) := by
    rw [show z = Complex.I * ((scale*t : ℝ) : ℂ) from rfl, qparam_axis, div_one]
    congr 2
    unfold rate
    ring
  rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  rw [show (n : ℝ) * -(rate*t) = -(rate*(n : ℝ)*t) by ring]

private theorem gamma_conv {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => (Real.exp (-x) : ℂ)) s := by
  simpa only [MellinConvergent, smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs

private theorem integrable_integrand {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (integrand s n) (volume.restrict (Ioi 0)) := by
  by_cases hn : n = 0
  · subst n
    have hz : integrand s 0 = (0 : ℝ → ℂ) := by
      funext t
      simp [integrand, expTerm, a_zero]
    rw [hz]
    exact integrable_zero ℝ ℂ _
  · have hrn : 0 < rate * (n : ℝ) := mul_pos rate_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have h := (MellinConvergent.comp_mul_left (f := fun x : ℝ => (Real.exp (-x) : ℂ)) hrn).2
      (gamma_conv hs)
    change MellinConvergent
      (fun t : ℝ => a n • (Real.exp (-(rate * (n : ℝ) * t)) : ℂ)) s
    exact h.const_smul (a n)

private theorem integral_norm_integrand {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    (∫ t in Ioi (0 : ℝ), ‖integrand s n t‖) =
      ‖a n‖ * ((rate * (n : ℝ)) ^ (-s.re) * Real.Gamma s.re) := by
  have hrn : 0 < rate * (n : ℝ) := mul_pos rate_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have h : (∫ t in Ioi (0 : ℝ), t ^ (s.re-1) * Real.exp (-(rate*(n : ℝ))*t)) =
      (rate * (n : ℝ)) ^ (-s.re) * Real.Gamma s.re := by
    simpa only [Real.rpow_one, sub_add_cancel, div_one, mul_one, neg_mul] using
      _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s.re - 1) (by norm_num) (by linarith) hrn
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htp : 0 < t := ht
  rw [integrand, expTerm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htp,
    Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [neg_mul]
  ring

private theorem summable_integral_norm {s : ℂ} (hs : 3/2 < s.re) :
    Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖integrand s n t‖ := by
  have hs0 : 0 < s.re := by linarith
  apply (summable_nat_add_iff 1).1
  have h := ((summable_eta_weighted s.re hs).mul_left (rate ^ (-s.re) * Real.Gamma s.re))
  apply ((summable_nat_add_iff 1).2 h).congr
  intro n
  rw [integral_norm_integrand hs0 (Nat.succ_ne_zero n),
    Real.mul_rpow rate_pos.le (Nat.cast_nonneg _)]
  unfold a
  ring

private theorem integral_integrand {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), integrand s n t) =
      ((rate : ℂ)^(-s) * Complex.Gamma s) * LSeries.term a s n := by
  by_cases hn : n = 0
  · subst n
    simp [integrand, expTerm, a_zero]
  have hrn : 0 < rate * (n : ℝ) := mul_pos rate_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  calc
    _ = mellin (fun t : ℝ => a n • (Real.exp (-(rate * (n : ℝ) * t)) : ℂ)) s := rfl
    _ = a n * mellin (fun t : ℝ => (Real.exp (-(rate * (n : ℝ) * t)) : ℂ)) s :=
      mellin_const_smul _ _ _
    _ = a n * (((rate * (n : ℝ) : ℝ) : ℂ)^(-s) * Complex.Gamma s) := by
      rw [mellin_comp_mul_left (fun x : ℝ => (Real.exp (-x) : ℂ)) s hrn,
        ← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hs, smul_eq_mul]
    _ = _ := by
      rw [LSeries.term_def₀ a_zero, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg rate_pos.le (Nat.cast_nonneg _), Complex.ofReal_natCast]
      ring

/-- Termwise Mellin transform of the actual eta kernel, on the full half plane of convergence. -/
theorem mellin_eq_dirichlet {s : ℂ} (hs : 3/2 < s.re) :
    mellin etaKernel s = ((rate : ℂ)^(-s) * Complex.Gamma s) * LSeries a s := by
  have hs0 : 0 < s.re := by linarith
  unfold mellin
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑' n, integrand s n t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simpa only [integrand, smul_eq_mul] using
        (((etaKernel_hasSum ht).mul_left ((t : ℂ)^(s-1))).tsum_eq).symm
    _ = ∑' n, ∫ t in Ioi (0 : ℝ), integrand s n t :=
      (integral_tsum_of_summable_integral_norm (integrable_integrand hs0) (summable_integral_norm hs)).symm
    _ = _ := by
      simp only [integral_integrand hs0, LSeries]
      rw [tsum_mul_left]

private theorem completion_factor (s : ℂ) :
    Complex.exp ((completionExponent : ℂ)*s) = (rate : ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr rate_pos.ne'),
    ← Complex.ofReal_log rate_pos.le]
  congr 1
  rw [completionExponent, rate, Real.log_mul Real.two_pi_pos.ne' scale_pos.ne']
  push_cast
  ring

/-- The entire eta continuation agrees with the checked Mathlib Dirichlet series. -/
theorem etaL_eq_curve {s : ℂ} (hs : 3/2 < s.re) :
    etaL s = (H2Curve32LocalFactors.curve32 ℚ).LSeries s := by
  have hs0 : 0 < s.re := by linarith
  have h := (complete_etaL hs0).trans (mellin_eq_dirichlet hs)
  have hDir : LSeries a s = (H2Curve32LocalFactors.curve32 ℚ).LSeries s :=
    (H2Curve32LSeries.curve_LSeries_eq_eta_coefficients s).symm
  rw [← completion_factor, hDir] at h
  exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos hs0)) h

/-- The entire eta L-function provides a meromorphic continuation in the H2 sense. -/
theorem curve_continuation :
    HasseWeil.HasMeromorphicContinuation (H2Curve32LocalFactors.curve32 ℚ) etaL :=
  ⟨fun z => (etaL_entire.analyticAt z).meromorphicAt, fun _ hs => etaL_eq_curve hs⟩

/-- The curve has an entire continuation of its completed L-series, with sign +1. -/
theorem completed_reflection :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 3/2 < s.re → Λ s =
        Complex.exp ((completionExponent : ℂ)*s) * Complex.Gamma s *
          (H2Curve32LocalFactors.curve32 ℚ).LSeries s) ∧
      ∀ s : ℂ, Λ s = Λ (2-s) := by
  refine ⟨mellin etaKernel, eta32_mellin_entire, ?_, eta32_mellin_reflection⟩
  intro s hs
  rw [← etaL_eq_curve hs]
  exact (complete_etaL (by linarith)).symm

/-- The local reflection required in H2 holds for any meromorphic continuation of this curve. -/
theorem curve_reflection {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (H2Curve32LocalFactors.curve32 ℚ) L) :
    ∃ c : ℝ,
      let F := fun s : ℂ => Complex.exp ((c : ℂ)*s) *
        Complex.Gamma s ^ Module.finrank ℚ ℚ * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] fun s => F (2-s) :=
  curve_reflection_of_series_identity (fun _ hs => etaL_eq_curve hs) hL

#print axioms mellin_eq_dirichlet
#print axioms etaL_eq_curve
#print axioms curve_continuation
#print axioms completed_reflection
#print axioms curve_reflection

end H2Curve32Mellin
