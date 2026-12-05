import H2Curve32LocalFactors
import LeanPlayground.PerfectCuboid.FermatTriangle
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The Mordell–Weil rank of y² = x³ - x over ℚ. -/

namespace H2Curve32Rank

open H2Curve32LocalFactors

private abbrev E := (curve32 ℚ).toAffine

local instance : E.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [E, curve32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- A rational point off the 2-torsion would give a rational right triangle of area 1. -/
theorem y_eq_zero_of_equation {x y : ℚ} (h : y^2 = x^3-x) : y = 0 := by
  by_contra hy
  let l : ℚ := (x^2-1)/y
  let r : ℚ := 2*x/y
  let d : ℚ := (x^2+1)/y
  have hp : l*r = 2 := by
    dsimp [l,r]
    field_simp [hy]
    linear_combination -h
  have ht : l^2+r^2 = d^2 := by
    dsimp [l,r,d]
    field_simp [hy]
    ring
  have hl : l ≠ 0 := left_ne_zero_of_mul (by rw [hp]; norm_num)
  have hr : r ≠ 0 := right_ne_zero_of_mul (by rw [hp]; norm_num)
  apply FermatTriangle.not_congruent_one
  refine ⟨|l|, |r|, d, abs_pos.mpr hl, abs_pos.mpr hr, ?_, ?_⟩
  · simpa only [sq_abs] using ht
  · rw [← abs_mul, hp]
    norm_num

/-- Every rational point is annihilated by 2. -/
theorem two_zsmul_eq_zero (P : E.Point) : (2 : ℤ) • P = 0 := by
  cases P with
  | zero =>
    change (2 : ℤ) • (0 : E.Point) = 0
    exact (two_zsmul (0 : E.Point)).trans (zero_add _)
  | some x y h =>
    have he := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at he
    have hxy : y^2 = x^3-x := by
      simpa [E, curve32, sub_eq_add_neg] using he
    have hy : y = 0 := y_eq_zero_of_equation hxy
    have hn : -(WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some x y h := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      simp [WeierstrassCurve.Affine.negY, E, curve32, hy]
    rw [two_zsmul]
    rw [← neg_add_cancel (WeierstrassCurve.Affine.Point.some x y h), hn]

/-- The Mordell–Weil rank of the level-32 curve is zero. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  have h : Module.rank ℤ E.Point = 0 := by
    apply rank_eq_zero_iff.mpr
    intro P
    exact ⟨2, by decide, two_zsmul_eq_zero P⟩
  simp [Module.finrank, h]

#print axioms y_eq_zero_of_equation
#print axioms two_zsmul_eq_zero
#print axioms rank_zero

end H2Curve32Rank
