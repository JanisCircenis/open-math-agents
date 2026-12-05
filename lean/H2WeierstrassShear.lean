import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Completing the square gives an isomorphism on the elliptic-curve
point groups. -/
namespace H2WeierstrassShear

open WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (s t : F)

/-- The Weierstrass model after replacing (y) by (y + sx + t). -/
def shear : WeierstrassCurve.Affine F :=
  ⟨W.a₁ - 2 * s, W.a₂ + W.a₁ * s - s ^ 2, W.a₃ - 2 * t,
    W.a₄ + W.a₁ * t + W.a₃ * s - 2 * s * t, W.a₆ + W.a₃ * t - t ^ 2⟩

private abbrev sy (x y : F) := y + s * x + t

theorem nonsingular_shear_iff (x y : F) :
    (shear W s t).Nonsingular x (sy s t x y) ↔ W.Nonsingular x y := by
  let V := shear W s t
  have he : (sy s t x y) ^ 2 + V.a₁ * x * sy s t x y + V.a₃ * sy s t x y -
      (x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆) =
      y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    dsimp [V, shear, sy]
    ring
  have hx : V.a₁ * sy s t x y - (3*x^2 + 2*V.a₂*x + V.a₄) =
      W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄) - s*(2*y + W.a₁*x + W.a₃) := by
    dsimp [V, shear, sy]
    ring
  have hy : 2*sy s t x y + V.a₁*x + V.a₃ = 2*y + W.a₁*x + W.a₃ := by
    dsimp [V, shear, sy]
    ring
  change V.Nonsingular _ _ ↔ _
  rw [nonsingular_iff', nonsingular_iff', equation_iff', equation_iff', he, hx, hy]
  by_cases h : 2 * y + W.a₁ * x + W.a₃ = 0 <;> simp [h]

private theorem negY_shear (x y : F) :
    (shear W s t).negY x (sy s t x y) = sy s t x (W.negY x y) := by
  simp only [shear, sy, negY]
  ring

private theorem not_inverse_shear {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    ¬(x₁ = x₂ ∧ sy s t x₁ y₁ = (shear W s t).negY x₂ (sy s t x₂ y₂)) := by
  rintro ⟨rfl, h⟩
  rw [negY_shear] at h
  exact hxy ⟨rfl, add_right_cancel (add_right_cancel h)⟩

private theorem slope_shear {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (shear W s t).slope x₁ x₂ (sy s t x₁ y₁) (sy s t x₂ y₂) =
      W.slope x₁ x₂ y₁ y₂ + s := by
  let V := shear W s t
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : sy s t x₁ y₁ ≠ V.negY x₂ (sy s t x₂ y₂) := fun h =>
      not_inverse_shear W s t hxy ⟨hx, h⟩
    have hyy := W.Y_eq_of_Y_ne h₁ h₂ hx hy
    have hd : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr (by
      intro h
      exact hy (by simpa only [← hx, ← hyy] using h))
    rw [slope_of_Y_ne hx hy', slope_of_Y_ne hx hy, negY_shear]
    have hden : sy s t x₁ y₁ - sy s t x₁ (W.negY x₁ y₁) = y₁ - W.negY x₁ y₁ := by
      dsimp [sy]; ring
    rw [hden]
    apply (div_eq_iff hd).2
    rw [add_mul, div_mul_cancel₀ _ hd]
    dsimp [V, shear, sy, negY]
    ring
  · rw [slope_of_X_ne hx, slope_of_X_ne hx]
    have hd := sub_ne_zero.mpr hx
    apply (div_eq_iff hd).2
    rw [add_mul, div_mul_cancel₀ _ hd]
    dsimp [sy]
    ring

private theorem addX_shear (x₁ x₂ l : F) :
    (shear W s t).addX x₁ x₂ (l+s) = W.addX x₁ x₂ l := by
  simp only [shear, addX]
  ring

private theorem addY_shear (x₁ x₂ y₁ l : F) :
    (shear W s t).addY x₁ x₂ (sy s t x₁ y₁) (l+s) =
      sy s t (W.addX x₁ x₂ l) (W.addY x₁ x₂ y₁ l) := by
  simp only [addY, negAddY]
  rw [addX_shear]
  simp only [shear, sy, negY]
  ring

/-- The transformation (y mapsto y + sx+t) on nonsingular points. -/
def pointMap : W.Point →+ (shear W s t).Point where
  toFun
    | .zero => .zero
    | .some x y h => .some x (sy s t x y) ((nonsingular_shear_iff W s t x y).2 h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have h : sy s t x₁ y₁ = (shear W s t).negY x₂ (sy s t x₂ y₂) := by
        rw [negY_shear, hxy.1, hxy.2]
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hxy.1 h]
      rfl
    · rw [Point.add_some hxy, Point.add_some (not_inverse_shear W s t hxy)]
      apply Eq.mpr (Point.some.injEq _ _ _ _ _ _)
      constructor
      · rw [slope_shear W s t h₁.1 h₂.1 hxy, addX_shear]
      · rw [slope_shear W s t h₁.1 h₂.1 hxy, addY_shear]

theorem pointMap_some {x y : F} (h : W.Nonsingular x y) :
    pointMap W s t (Point.some x y h) =
      Point.some x (sy s t x y) ((nonsingular_shear_iff W s t x y).2 h) := rfl

/-- Completing the square is invertible on nonsingular points. -/
def pointEquiv : W.Point ≃+ (shear W s t).Point :=
  AddEquiv.ofBijective (pointMap W s t) ⟨by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · contradiction
    · contradiction
    · rw [pointMap_some, pointMap_some, Point.some.injEq] at h
      obtain ⟨rfl, hy⟩ := h
      exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨rfl, add_right_cancel (add_right_cancel hy)⟩,
    by
      rintro (_ | ⟨x, y, h⟩)
      · exact ⟨0, rfl⟩
      · have hy : sy s t x (y - s*x - t) = y := by dsimp [sy]; abel
        have h' : W.Nonsingular x (y - s*x - t) := by
          apply (nonsingular_shear_iff W s t _ _).1
          rwa [hy]
        refine ⟨Point.some _ _ h', ?_⟩
        rw [pointMap_some]
        exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨rfl, hy⟩⟩

#print axioms pointEquiv

end

end H2WeierstrassShear
