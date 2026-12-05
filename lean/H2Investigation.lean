import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace H2Investigation

/-- At the center of a local reflection equation, its multiplier is the sign
given by the Laurent order. This also applies to poles. -/
theorem reflection_sign_of_order {F : ℂ → ℂ} {m : ℤ} {ε : ℂ}
    (hF : MeromorphicAt F 0) (horder : meromorphicOrderAt F 0 = (m : WithTop ℤ))
    (hreflect : (fun z : ℂ ↦ F (-z)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z ↦ ε * F z)) :
    (-1 : ℂ) ^ m = ε := by
  let g : ℂ → ℂ := fun z ↦ -z
  have hg : AnalyticAt ℂ g 0 := by dsimp [g]; fun_prop
  have hg0 : g 0 = 0 := neg_zero
  have hderiv : deriv g 0 ≠ 0 := by simp [g]
  have hgnc : ¬EventuallyConst g (𝓝 0) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,
      hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hderiv]
    simp
  have hconst (c : ℂ) : MeromorphicAt (fun _ : ℂ ↦ c) 0 := analyticAt_const.meromorphicAt
  have hid : MeromorphicAt (fun z : ℂ ↦ z) 0 := analyticAt_id.meromorphicAt
  have hidCoeff : meromorphicTrailingCoeffAt (fun z : ℂ ↦ z) 0 = 1 := by
    simpa using
      (meromorphicTrailingCoeffAt_id_sub_const (𝕜 := ℂ) (x := 0) (y := 0))
  have hgCoeff : meromorphicTrailingCoeffAt (g · - g 0) 0 = -1 := by
    rw [hg0]
    change meromorphicTrailingCoeffAt (fun z : ℂ ↦ -z - 0) 0 = -1
    simp only [sub_zero]
    have hneg : (fun z : ℂ ↦ -z) = (fun z ↦ (-1 : ℂ) * z) :=
      funext fun z ↦ (neg_one_mul z).symm
    rw [hneg, (hconst (-1)).meromorphicTrailingCoeffAt_fun_mul hid,
      meromorphicTrailingCoeffAt_const, hidCoeff, mul_one]
  have hFg : MeromorphicAt F (g 0) := by simpa only [hg0] using hF
  have hleft : meromorphicTrailingCoeffAt (F ∘ g) 0 =
      (-1 : ℂ) ^ m * meromorphicTrailingCoeffAt F 0 := by
    rw [hFg.meromorphicTrailingCoeffAt_comp hg hgnc, hgCoeff, hg0, horder,
      WithTop.untop₀_coe, smul_eq_mul]
  have hright : meromorphicTrailingCoeffAt (fun z ↦ ε * F z) 0 =
      ε * meromorphicTrailingCoeffAt F 0 := by
    rw [(hconst ε).meromorphicTrailingCoeffAt_fun_mul hF, meromorphicTrailingCoeffAt_const]
  have hnz : meromorphicTrailingCoeffAt F 0 ≠ 0 :=
    hF.meromorphicTrailingCoeffAt_ne_zero (by rw [horder]; exact WithTop.coe_ne_top)
  have heq := meromorphicTrailingCoeffAt_congr_nhdsNE hreflect
  exact mul_right_cancel₀ hnz (hleft.symm.trans (heq.trans hright))

#print axioms reflection_sign_of_order

/-- A completion factor holomorphic and nonzero at 1 preserves order.
If the completed function obeys the local reflection equation with sign
`(-1)^r`, the original central order is congruent to `r` modulo 2. -/
theorem central_order_parity_of_functional_equation {L A : ℂ → ℂ} {m r : ℤ}
    (hL : MeromorphicAt L 1) (hA : AnalyticAt ℂ A 1) (hAne : A 1 ≠ 0)
    (horder : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hreflect : (fun z : ℂ ↦ A (-z + 1) * L (-z + 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ (-1 : ℂ) ^ r * (A (z + 1) * L (z + 1)))) :
    m % 2 = r % 2 := by
  let F : ℂ → ℂ := fun z ↦ A (z + 1) * L (z + 1)
  have hprod : MeromorphicAt (A * L) 1 := hA.meromorphicAt.mul hL
  have hF : MeromorphicAt F 0 := by
    change MeromorphicAt ((A * L) ∘ (· + (1 : ℂ))) 0
    exact meromorphicAt_comp_add_const_iff_meromorphicAt.mpr (by simpa only [zero_add] using hprod)
  have hForder : meromorphicOrderAt F 0 = (m : WithTop ℤ) := by
    change meromorphicOrderAt ((A * L) ∘ (· + (1 : ℂ))) 0 = (m : WithTop ℤ)
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      meromorphicOrderAt_mul_of_ne_zero hA hAne, horder]
  have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ r :=
    reflection_sign_of_order hF hForder hreflect
  by_cases hm : Even m <;> by_cases hr : Even r
  · rw [Int.even_iff.mp hm, Int.even_iff.mp hr]
  · norm_num [neg_one_zpow_eq_ite, hm, hr, Complex.ext_iff] at hsign
  · norm_num [neg_one_zpow_eq_ite, hm, hr, Complex.ext_iff] at hsign
  · rw [Int.not_even_iff.mp hm, Int.not_even_iff.mp hr]

#print axioms central_order_parity_of_functional_equation

end H2Investigation
