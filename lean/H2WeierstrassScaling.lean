import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The weighted scaling isomorphism on affine Weierstrass points. -/
namespace H2WeierstrassScaling

open WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (u : F)

/-- Scale the Weierstrass coefficients with their weights. -/
def scale : WeierstrassCurve.Affine F :=
  ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩

theorem nonsingular_scale_iff (hu : u ≠ 0) (x y : F) :
    (scale W u).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔ W.Nonsingular x y := by
  rw [nonsingular_iff', nonsingular_iff', equation_iff', equation_iff']
  have he :
      (u ^ 3 * y) ^ 2 + (u * W.a₁) * (u ^ 2 * x) * (u ^ 3 * y) +
        (u ^ 3 * W.a₃) * (u ^ 3 * y) -
        ((u ^ 2 * x) ^ 3 + (u ^ 2 * W.a₂) * (u ^ 2 * x) ^ 2 +
          (u ^ 4 * W.a₄) * (u ^ 2 * x) + u ^ 6 * W.a₆) =
        u ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
  have hx :
      (u * W.a₁) * (u ^ 3 * y) -
        (3 * (u ^ 2 * x) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x) + u ^ 4 * W.a₄) =
        u ^ 4 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by ring
  have hy : 2 * (u ^ 3 * y) + (u * W.a₁) * (u ^ 2 * x) + u ^ 3 * W.a₃ =
      u ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by ring
  simp only [scale, he, hx, hy, mul_eq_zero, pow_ne_zero _ hu, false_or]
  simp [mul_ne_zero_iff, hu]

private theorem negY_scale (x y : F) :
    (scale W u).negY (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * W.negY x y := by
  simp only [scale, negY]
  ring

private theorem eq_scale {x y : F} (hu : u ≠ 0) (n : ℕ) :
    u ^ n * x = u ^ n * y ↔ x = y :=
  (mul_right_injective₀ (pow_ne_zero n hu)).eq_iff

private theorem scaled_div (hu : u ≠ 0) (n : ℕ) (a b : F) :
    (u ^ (n + 1) * a) / (u ^ n * b) = u * (a / b) := by
  rw [pow_succ', mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero n hu)]

private theorem slope_scale (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : F) :
    (scale W u).slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * W.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · have hx' := congrArg (u ^ 2 * ·) hx
    by_cases hy : y₁ = W.negY x₂ y₂
    · have hy' : u ^ 3 * y₁ = (scale W u).negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        rw [negY_scale, hy]
      rw [slope_of_Y_eq hx' hy', slope_of_Y_eq hx hy, mul_zero]
    · have hy' : u ^ 3 * y₁ ≠ (scale W u).negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        rw [negY_scale]
        exact fun h => hy ((eq_scale u hu 3).1 h)
      rw [slope_of_Y_ne hx' hy', slope_of_Y_ne hx hy, negY_scale]
      simp only [scale]
      rw [show 3 * (u ^ 2 * x₁) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x₁) + u ^ 4 * W.a₄ -
            (u * W.a₁) * (u ^ 3 * y₁) =
          u ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) by ring, ← mul_sub]
      exact scaled_div u hu 3 _ _
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h => hx ((eq_scale u hu 2).1 h)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, ← mul_sub, ← mul_sub]
    exact scaled_div u hu 2 _ _

private theorem addX_scale (x₁ x₂ l : F) :
    (scale W u).addX (u ^ 2 * x₁) (u ^ 2 * x₂) (u * l) = u ^ 2 * W.addX x₁ x₂ l := by
  simp only [addX, scale]
  ring

private theorem addY_scale (x₁ x₂ y₁ l : F) :
    (scale W u).addY (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u * l) =
      u ^ 3 * W.addY x₁ x₂ y₁ l := by
  simp only [addY, negAddY, addX, negY, scale]
  ring

/-- Weighted scaling is a homomorphism of the nonsingular point groups. -/
def pointMap (hu : u ≠ 0) : W.Point →+ (scale W u).Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((nonsingular_scale_iff W u hu x y).2 h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have hm : u ^ 3 * y₁ = (scale W u).negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        rw [negY_scale, hxy.2]
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (congrArg (u ^ 2 * ·) hxy.1) hm]
      rfl
    · have hn : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
          u ^ 3 * y₁ = (scale W u).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        simpa only [negY_scale, eq_scale u hu 2, eq_scale u hu 3] using hxy
      rw [Point.add_some hxy, Point.add_some hn]
      apply Eq.mpr (Point.some.injEq _ _ _ _ _ _)
      constructor
      · rw [slope_scale W u hu, addX_scale]
      · rw [slope_scale W u hu, addY_scale]

theorem pointMap_some (hu : u ≠ 0) {x y : F} (h : W.Nonsingular x y) :
    pointMap W u hu (Point.some x y h) =
      Point.some (u ^ 2 * x) (u ^ 3 * y) ((nonsingular_scale_iff W u hu x y).2 h) := rfl

/-- The weighted scaling map is invertible when the multiplier is nonzero. -/
def pointEquiv (hu : u ≠ 0) : W.Point ≃+ (scale W u).Point :=
  AddEquiv.ofBijective (pointMap W u hu) ⟨by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · contradiction
    · contradiction
    · rw [pointMap_some, pointMap_some, Point.some.injEq] at h
      exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨(eq_scale u hu 2).1 h.1, (eq_scale u hu 3).1 h.2⟩,
    by
      rintro (_ | ⟨x, y, h⟩)
      · exact ⟨0, rfl⟩
      · have hx : u ^ 2 * ((u ^ 2)⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu), one_mul]
        have hy : u ^ 3 * ((u ^ 3)⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu), one_mul]
        have h' : W.Nonsingular ((u ^ 2)⁻¹ * x) ((u ^ 3)⁻¹ * y) := by
          apply (nonsingular_scale_iff W u hu _ _).1
          rwa [hx, hy]
        refine ⟨Point.some _ _ h', ?_⟩
        rw [pointMap_some]
        exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨hx, hy⟩⟩

#print axioms pointEquiv

end

end H2WeierstrassScaling
