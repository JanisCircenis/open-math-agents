import H2Curve32Mellin

/-! Central nonvanishing of the normalized eta Mellin transform. -/

open Filter Set
open scoped Topology

namespace H2Curve32Nonvanishing

open H2Curve32Mellin

open MeasureTheory H2ExplicitCurve32

private theorem eta_on_axis_real {u : ℝ} (hu : 0 < u) :
    ∃ r : ℝ, ModularForm.eta (Complex.I*(u:ℂ)) = (r:ℂ) := by
  let q := Real.exp (-(2 * Real.pi * u))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.two_pi_pos hu))
  have hm : Multipliable (fun j : ℕ => 1 - q^(j+1)) := by
    apply multipliable_one_add_of_summable (f := fun j : ℕ => -q^(j+1))
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)
  have he : (((∏' j : ℕ, (1 - q^(j+1))) : ℝ) : ℂ) =
      ∏' j : ℕ, ((1 - q^(j+1) : ℝ) : ℂ) :=
    hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal
  refine ⟨Real.exp (-(2 * Real.pi * u) / 24) * (∏' j : ℕ, (1 - q^(j+1))), ?_⟩
  rw [ModularForm.eta, qparam_axis, Complex.ofReal_mul, he]
  simp only [ModularForm.eta_q, qparam_axis, div_one, q, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]

private theorem eta_sq_on_axis_pos {u : ℝ} (hu : 0 < u) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.eta (Complex.I*(u:ℂ))^2 = (r:ℂ) := by
  obtain ⟨r, hr⟩ := eta_on_axis_real hu
  have hz : Complex.I*(u:ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (Complex.I*(u:ℂ)).im
    simpa [Complex.mul_im] using hu
  have hn := ModularForm.eta_ne_zero hz
  rw [hr] at hn
  refine ⟨r^2, sq_pos_of_ne_zero (Complex.ofReal_ne_zero.mp hn), ?_⟩
  rw [hr, Complex.ofReal_pow]

private theorem kernel_re_pos {t : ℝ} (ht : 0 < t) : 0 < (etaKernel t).re := by
  let u := scale*t
  have hu : 0 < u := mul_pos scale_pos ht
  obtain ⟨r,hr,h4⟩ := eta_sq_on_axis_pos (show 0 < 4*u by positivity)
  obtain ⟨v,hv,h8⟩ := eta_sq_on_axis_pos (show 0 < 8*u by positivity)
  change 0 < (eta32 (Complex.I*(u:ℂ))).re
  unfold eta32
  have harg (d : ℝ) : (d:ℂ)*(Complex.I*(u:ℂ)) = Complex.I*((d*u:ℝ):ℂ) := by
    push_cast
    ring
  rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, show (8:ℂ) = ((8:ℝ):ℂ) by norm_num,
    harg, harg, h4, h8, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hr hv

private theorem central_mellin_ne_zero : mellin etaKernel 1 ≠ 0 := by
  have hin : IntegrableOn etaKernel (Ioi (0 : ℝ)) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using
      eta32_mellin_convergent (1 : ℂ)
  have hinRe : IntegrableOn (fun t => (etaKernel t).re) (Ioi (0 : ℝ)) := hin.re
  have ha : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => (etaKernel t).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (kernel_re_pos ht).le
  have hs : Function.support (fun t => (etaKernel t).re) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    refine Set.inter_eq_right.mpr ?_
    intro t ht
    exact Function.mem_support.mpr (kernel_re_pos ht).ne'
  have hi : 0 < (∫ t in Ioi (0 : ℝ), (etaKernel t).re) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ha hinRe, hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  intro he
  unfold mellin at he
  simp only [sub_self, Complex.cpow_zero, one_smul] at he
  have hiEq : (∫ t in Ioi (0 : ℝ), (etaKernel t).re) =
      (∫ t in Ioi (0 : ℝ), etaKernel t).re := integral_re hin
  rw [hiEq, he, Complex.zero_re] at hi
  exact (lt_irrefl _ hi)

private theorem etaL_at_one_ne_zero : etaL 1 ≠ 0 := by
  intro he
  have h := complete_etaL (s := 1) (by norm_num)
  rw [he, mul_zero] at h
  exact central_mellin_ne_zero h.symm

/-- The order is exactly zero for every admissible continuation. -/
theorem central_order_zero {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (H2Curve32LocalFactors.curve32 ℚ) L) :
    meromorphicOrderAt L 1 = 0 := by
  have ha := etaL_entire.analyticAt (1 : ℂ)
  rw [meromorphicOrderAt_congr (hL.unique curve_continuation 1), ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr etaL_at_one_ne_zero]
  rfl

#print axioms central_order_zero

end H2Curve32Nonvanishing
