import H2WeierstrassShear
import H2GeometricTwist

/-! Quadratic twisting of an arbitrary rational Weierstrass model,
by completing the square before applying weighted scaling. -/
namespace H2TwistNormalization

open H2KummerRepresentation H2TwistDeck
open WeierstrassCurve.Affine
open scoped Classical

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev A := AlgebraicClosure ℚ

private abbrev s (E : WeierstrassCurve.Affine ℚ) := E.a₁ / 2
private abbrev r (E : WeierstrassCurve.Affine ℚ) := E.a₃ / 2

def normalized (E : WeierstrassCurve.Affine ℚ) : WeierstrassCurve.Affine ℚ :=
  H2WeierstrassShear.shear E (s E) (r E)

theorem normalized_a₁ (E : WeierstrassCurve.Affine ℚ) : (normalized E).a₁ = 0 := by
  dsimp [normalized, H2WeierstrassShear.shear, s]
  ring

theorem normalized_a₃ (E : WeierstrassCurve.Affine ℚ) : (normalized E).a₃ = 0 := by
  dsimp [normalized, H2WeierstrassShear.shear, r]
  ring

/-- The quadratic twist of (E) with parameter (d) on a completed-square model. -/
def quadraticTwist (E : WeierstrassCurve.Affine ℚ) (d : ℚ) : WeierstrassCurve.Affine ℚ :=
  H2GeometricTwist.twist (normalized E) d

private def pointCongr {W W' : WeierstrassCurve.Affine A} (h : W = W') :
    W.Point ≃+ W'.Point :=
  h ▸ AddEquiv.refl W.Point

private theorem pointCongr_some {W W' : WeierstrassCurve.Affine A} (h : W = W')
    {x y : A} (hn : W.Nonsingular x y) :
    pointCongr h (Point.some x y hn) = Point.some x y (h ▸ hn) := by
  subst W'
  rfl

variable (E : WeierstrassCurve.Affine ℚ)

private abbrev sA := algebraMap ℚ A (s E)
private abbrev rA := algebraMap ℚ A (r E)

private theorem normalize_baseChange :
    H2WeierstrassShear.shear (E.baseChange A) (sA E) (rA E) =
      (normalized E).baseChange A := by
  ext <;> simp only [normalized, H2WeierstrassShear.shear, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_sub, map_add, map_mul, map_pow, map_ofNat]

private def normalizePoint : E.galoisRepresentation ≃+ (normalized E).galoisRepresentation :=
  (H2WeierstrassShear.pointEquiv (E.baseChange A) (sA E) (rA E)).trans
    (pointCongr (normalize_baseChange E))

private theorem normalizePoint_some {x y : A} (hp : (E.baseChange A).Nonsingular x y) :
    normalizePoint E (Point.some x y hp) =
      Point.some x (y + sA E * x + rA E)
        (normalize_baseChange E ▸ (H2WeierstrassShear.nonsingular_shear_iff
          (E.baseChange A) (sA E) (rA E) x y).2 hp) := by
  change pointCongr (normalize_baseChange E)
    (H2WeierstrassShear.pointMap (E.baseChange A) (sA E) (rA E) (Point.some x y hp)) = _
  rw [H2WeierstrassShear.pointMap_some, pointCongr_some]

private theorem normalizePoint_action (g : GQ) (P : E.galoisRepresentation) :
    normalizePoint E (E.galoisRepresentation.ρ g P) =
      (normalized E).galoisRepresentation.ρ g (normalizePoint E P) := by
  cases P with
  | zero =>
    change normalizePoint E (Point.map (W' := E) g.toAlgHom 0) =
      Point.map (W' := normalized E) g.toAlgHom (normalizePoint E 0)
    rw [Point.map_zero, (normalizePoint E).map_zero, Point.map_zero]
  | some x y h =>
    change normalizePoint E (Point.map (W' := E) g.toAlgHom (.some x y h)) =
      Point.map (W' := normalized E) g.toAlgHom (normalizePoint E (.some x y h))
    simp only [Point.map_some, normalizePoint_some]
    exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨rfl, by
      rw [map_add, map_add, map_mul, g.toAlgHom.commutes, g.toAlgHom.commutes]⟩

/-- A twist’s geometric coefficients change the deck action by a sign,
for an arbitrary rational Weierstrass equation. -/
def coeffTwist (K : IntermediateField ℚ A) (t : GQ) (d : ℚ)
    (u : K) (hu : u.val ≠ 0) (hs : u.val ^ 2 = algebraMap ℚ A d)
    (ht : t.toAlgHom u.val = -u.val) :
    CoeffTwist (show Subgroup GQ from K.fixingSubgroup) t
      (quadraticTwist E d).galoisRepresentation E.galoisRepresentation := by
  let f := H2GeometricTwist.coeffTwist (normalized E) d (normalized_a₁ E) (normalized_a₃ E)
    K t u hu hs ht
  let e := normalizePoint E
  have he (g : GQ) (x : (normalized E).galoisRepresentation) :
      e.symm ((normalized E).galoisRepresentation.ρ g x) =
        E.galoisRepresentation.ρ g (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h := normalizePoint_action E g (e.symm x)
    change e (E.galoisRepresentation.ρ g (e.symm x)) =
      (normalized E).galoisRepresentation.ρ g (e (e.symm x)) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  refine {
    equiv := f.equiv.trans e.symm.toIntLinearEquiv
    continuous_toFun := ?_
    continuous_invFun := ?_
    onSubgroup := ?_
    onCosetRep := ?_ }
  · let : DiscreteTopology (quadraticTwist E d).galoisRepresentation := ⟨rfl⟩
    exact continuous_of_discreteTopology
  · let : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact continuous_of_discreteTopology
  · intro h x
    exact (congrArg e.symm (f.onSubgroup h x)).trans (he h.val (f.equiv x))
  · intro x
    exact (congrArg e.symm (f.onCosetRep x)).trans
      ((map_neg e.symm _).trans (congrArg Neg.neg (he t (f.equiv x))))


theorem twist_discriminant (d : ℚ) :
    (quadraticTwist E d).Δ = d ^ 6 * E.Δ := by
  have hn : (normalized E).Δ = E.Δ := by
    let C : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, -s E, -r E⟩
    have hc : normalized E = C • E := by
      ext <;> simp only [normalized, H2WeierstrassShear.shear, WeierstrassCurve.variableChange_def,
        C, inv_one, Units.val_one, one_pow, one_mul] <;> ring
    rw [hc, WeierstrassCurve.variableChange_Δ]
    simp [C]
  rw [← hn]
  dsimp only [quadraticTwist]
  simp only [H2GeometricTwist.twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, normalized_a₁, normalized_a₃]
  ring

theorem twist_isElliptic [E.IsElliptic] (d : ℚ) (hd : d ≠ 0) :
    (quadraticTwist E d).IsElliptic := by
  constructor
  rw [twist_discriminant]
  exact ((isUnit_iff_ne_zero.mpr hd).pow 6).mul E.isUnit_Δ

#print axioms twist_isElliptic

#print axioms coeffTwist

end

end H2TwistNormalization
