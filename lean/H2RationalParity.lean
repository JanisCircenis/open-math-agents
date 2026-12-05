import FormalConjectures.Wikipedia.HasseWeil
import H2Investigation

/-! The central-order step for any rational elliptic curve with the required signed reflection. -/

namespace H2RationalParity

open Filter Set
open scoped Topology

/-- The parity of the central analytic order is read from the sign of a
reflection. The integer `r` can be any representative of the sign parity. -/
theorem parity_of_signed_reflection (E : WeierstrassCurve ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L) {m r : ℤ}
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (c : ℝ)
    (hFE : let F := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => (-1 : ℂ) ^ r * F (2 - s))) :
    m % 2 = r % 2 := by
  let A (s : ℂ) : ℂ := Complex.exp ((c : ℂ) * s) * Complex.Gamma s
  have hGamma : AnalyticAt ℂ Complex.Gamma 1 := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_
      ((Complex.isOpen_re_gt 0).mem_nhds (by norm_num))
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine Complex.differentiableAt_Gamma z fun n he => ?_
    have h := congrArg Complex.re he
    simp at h
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hExp : AnalyticAt ℂ (fun s : ℂ => Complex.exp ((c : ℂ) * s)) 1 := by fun_prop
  have hA : AnalyticAt ℂ A 1 := hExp.mul hGamma
  have hA1 : A 1 ≠ 0 := by simp [A, Complex.Gamma_one, Complex.exp_ne_zero]
  have ht : Tendsto (fun z : ℂ => z + 1) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun z : ℂ => z + 1) := continuous_id.add continuous_const
      have h := hc.continuousAt (x := (0 : ℂ))
      simpa only [zero_add] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ (0 : ℂ) at hz
      change z + 1 ≠ (1 : ℂ)
      simpa using hz
  have he : (fun z : ℂ => A (-z + 1) * L (-z + 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => (-1 : ℂ) ^ r * (A (z + 1) * L (z + 1))) := by
    have hFr : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        A s * L s = (-1 : ℂ) ^ r * (A (2 - s) * L (2 - s)) := hFE
    filter_upwards [ht.eventually hFr] with z hz
    change A (z + 1) * L (z + 1) =
      (-1 : ℂ) ^ r * (A (2 - (z + 1)) * L (2 - (z + 1))) at hz
    rw [show -(z : ℂ) + 1 = 2 - (z + 1) by ring]
    rw [hz, ← mul_assoc, ← mul_zpow]
    simp
  exact H2Investigation.central_order_parity_of_functional_equation (hL.1 1) hA hA1 hm he

#print axioms parity_of_signed_reflection

end H2RationalParity
