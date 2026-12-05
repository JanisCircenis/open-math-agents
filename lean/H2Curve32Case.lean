import H2Curve32Order
import H2Curve32Rank

/-! The H2 parity statement for y² = x³ - x over ℚ. -/

namespace H2Curve32Case

open H2Curve32LocalFactors

private abbrev E := (curve32 ℚ).toAffine

local instance : E.IsElliptic := H2ExplicitCurve32.curve32_elliptic

/-- The H2 conclusion for this curve over ℚ, for every admissible continuation. -/
theorem h2_case {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (m : ℤ) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2 := by
  have he : m % 2 = 0 := Int.even_iff.mp (H2Curve32Order.central_order_even hL hm)
  have hr : Module.finrank ℤ E.Point = 0 := H2Curve32Rank.rank_zero
  simp [hr, he]

#print axioms h2_case

end H2Curve32Case
