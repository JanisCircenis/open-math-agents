import H2Curve32Mellin
import H2Investigation

/-! Central order of the Hasse–Weil continuation for the level-32 curve. -/

open Filter Set
open scoped Topology

namespace H2Curve32Order

open H2Curve32LocalFactors H2Curve32Mellin

private theorem analyticAt_Gamma_one : AnalyticAt ℂ Complex.Gamma 1 := by
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_
    ((Complex.isOpen_re_gt 0).mem_nhds (by norm_num))
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  refine Complex.differentiableAt_Gamma z fun n he => ?_
  have h := congrArg Complex.re he
  simp at h
  change 0 < z.re at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem translate_punctured :
    Tendsto (fun z : ℂ => z + 1) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun z : ℂ => z + 1) := continuous_id.add continuous_const
    have h := hc.continuousAt (x := (0 : ℂ))
    simpa only [zero_add] using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ (0 : ℂ) at hz
    change z + 1 ≠ (1 : ℂ)
    simpa using hz

/-- Sign +1 in the checked functional equation forces every finite central order to be even. -/
theorem central_order_even {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (curve32 ℚ) L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) : Even m := by
  obtain ⟨c, hc⟩ := curve_reflection hL
  let A (s : ℂ) : ℂ := Complex.exp ((c : ℂ)*s) * Complex.Gamma s
  have hexp : AnalyticAt ℂ (fun s : ℂ => Complex.exp ((c : ℂ)*s)) 1 := by fun_prop
  have ha : AnalyticAt ℂ A 1 := hexp.mul analyticAt_Gamma_one
  have ha1 : A 1 ≠ 0 := by
    simpa [A, Complex.Gamma_one] using Complex.exp_ne_zero (c : ℂ)
  have he : (fun z : ℂ => A (-z + 1) * L (-z + 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => (-1 : ℂ)^(0 : ℤ) * (A (z + 1) * L (z + 1))) := by
    simp only [Module.finrank_self, pow_one] at hc
    filter_upwards [translate_punctured.eventually hc] with z hz
    change A (z + 1) * L (z + 1) = A (2 - (z + 1)) * L (2 - (z + 1)) at hz
    rw [show -(z : ℂ) + 1 = 2 - (z + 1) by ring, zpow_zero, one_mul]
    exact hz.symm
  have h := H2Investigation.central_order_parity_of_functional_equation (hL.1 1) ha ha1 hm he
  exact Int.even_iff.mpr (by simpa using h)

#print axioms central_order_even

end H2Curve32Order
