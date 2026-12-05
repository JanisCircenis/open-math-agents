import H2WeierstrassScaling
import H2QuadraticGenerator
import H2TwistDeck

/-! Quadratic twisting on coordinates of a model with a₁ = a₃ = 0. -/
namespace H2GeometricTwist

open H2KummerRepresentation H2TwistDeck H2WeierstrassScaling
open WeierstrassCurve.Affine NumberField
open scoped Classical

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

abbrev A := AlgebraicClosure ℚ

/-- The usual quadratic twist of a model with no linear terms in (y). -/
def twist (E : WeierstrassCurve.Affine ℚ) (d : ℚ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, d * E.a₂, 0, d ^ 2 * E.a₄, d ^ 3 * E.a₆⟩

private def pointCongr {W W' : WeierstrassCurve.Affine A} (h : W = W') :
    W.Point ≃+ W'.Point :=
  h ▸ AddEquiv.refl W.Point

private theorem pointCongr_some {W W' : WeierstrassCurve.Affine A} (h : W = W')
    {x y : A} (hn : W.Nonsingular x y) :
    pointCongr h (Point.some x y hn) = Point.some x y (h ▸ hn) := by
  subst W'
  rfl

variable (E : WeierstrassCurve.Affine ℚ) (d : ℚ) (u : A)
  (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (hs : u ^ 2 = algebraMap ℚ A d)

include h1 h3 hs in
private theorem model_eq :
    scale (E.baseChange A) u = (twist E d).baseChange A := by
  have h4 : u ^ 4 = (algebraMap ℚ A d) ^ 2 := by rw [← hs]; ring
  have h6 : u ^ 6 = (algebraMap ℚ A d) ^ 3 := by rw [← hs]; ring
  ext <;> simp [scale, twist, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    h1, h3, hs, h4, h6, map_mul, map_pow]

include h1 h3 hs in
private def forward (hu : u ≠ 0) :
    E.galoisRepresentation ≃+ (twist E d).galoisRepresentation :=
  (H2WeierstrassScaling.pointEquiv (E.baseChange A) u hu).trans
    (pointCongr (model_eq E d u h1 h3 hs))

private theorem forward_some (hu : u ≠ 0) {x y : A} (hp : (E.baseChange A).Nonsingular x y) :
    forward E d u h1 h3 hs hu (Point.some x y hp) =
      Point.some (u ^ 2 * x) (u ^ 3 * y)
        (model_eq E d u h1 h3 hs ▸ (nonsingular_scale_iff (E.baseChange A) u hu x y).2 hp) := by
  change pointCongr (model_eq E d u h1 h3 hs)
    (pointMap (E.baseChange A) u hu (Point.some x y hp)) = _
  rw [pointMap_some, pointCongr_some]

private theorem forward_commutes (hu : u ≠ 0) (g : GQ) (hg : g.toAlgHom u = u)
    (P : E.galoisRepresentation) :
    forward E d u h1 h3 hs hu (E.galoisRepresentation.ρ g P) =
      (twist E d).galoisRepresentation.ρ g (forward E d u h1 h3 hs hu P) := by
  cases P with
  | zero =>
    change forward E d u h1 h3 hs hu (Point.map (W' := E) g.toAlgHom 0) =
      Point.map (W' := twist E d) g.toAlgHom (forward E d u h1 h3 hs hu 0)
    rw [Point.map_zero, (forward E d u h1 h3 hs hu).map_zero, Point.map_zero]
  | some x y h =>
    change forward E d u h1 h3 hs hu (Point.map (W' := E) g.toAlgHom (.some x y h)) =
      Point.map (W' := twist E d) g.toAlgHom (forward E d u h1 h3 hs hu (.some x y h))
    simp only [Point.map_some, forward_some]
    exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨by rw [map_mul, map_pow, hg],
      by rw [map_mul, map_pow, hg]⟩

private theorem forward_anticommutes (hu : u ≠ 0) (g : GQ) (hg : g.toAlgHom u = -u)
    (P : E.galoisRepresentation) :
    forward E d u h1 h3 hs hu (E.galoisRepresentation.ρ g P) =
      -((twist E d).galoisRepresentation.ρ g (forward E d u h1 h3 hs hu P)) := by
  cases P with
  | zero =>
    change forward E d u h1 h3 hs hu (Point.map (W' := E) g.toAlgHom 0) =
      -(Point.map (W' := twist E d) g.toAlgHom (forward E d u h1 h3 hs hu 0))
    rw [Point.map_zero, (forward E d u h1 h3 hs hu).map_zero, Point.map_zero, neg_zero]
  | some x y h =>
    change forward E d u h1 h3 hs hu (Point.map (W' := E) g.toAlgHom (.some x y h)) =
      -(Point.map (W' := twist E d) g.toAlgHom (forward E d u h1 h3 hs hu (.some x y h)))
    simp only [Point.map_some, forward_some, Point.neg_some]
    have hn (a b : A) : ((twist E d).baseChange A).negY a b = -b := by
      simp [negY, twist, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨by rw [map_mul, map_pow, hg, neg_sq],
      by rw [hn, map_mul, map_pow, hg]; ring⟩

include h1 h3 in
/-- The twist's geometric point module agrees over the quadratic field
and has opposite action of the nontrivial coset. -/
def coeffTwist (K : IntermediateField ℚ A) (t : GQ)
    (v : K) (hv : v.val ≠ 0) (hs' : v.val ^ 2 = algebraMap ℚ A d)
    (ht : t.toAlgHom v.val = -v.val) :
    CoeffTwist (show Subgroup GQ from K.fixingSubgroup) t
      (twist E d).galoisRepresentation E.galoisRepresentation where
  equiv := (forward E d v.val h1 h3 hs' hv).symm.toIntLinearEquiv
  continuous_toFun := by
    letI : DiscreteTopology (twist E d).galoisRepresentation := ⟨rfl⟩
    exact continuous_of_discreteTopology
  continuous_invFun := by
    letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact continuous_of_discreteTopology
  onSubgroup h x := by
    let e := forward E d v.val h1 h3 hs' hv
    let g : GQ := h.val
    have hg : g.toAlgHom v.val = v.val :=
      (IntermediateField.mem_fixingSubgroup_iff K _).1 h.property v.val v.property
    apply e.injective
    change e (e.symm ((twist E d).galoisRepresentation.ρ g x)) =
      e (E.galoisRepresentation.ρ g (e.symm x))
    rw [e.apply_symm_apply]
    have he := forward_commutes E d v.val h1 h3 hs' hv g hg (e.symm x)
    change e (E.galoisRepresentation.ρ g (e.symm x)) =
      (twist E d).galoisRepresentation.ρ g (e (e.symm x)) at he
    rw [e.apply_symm_apply] at he
    exact he.symm
  onCosetRep x := by
    let e := forward E d v.val h1 h3 hs' hv
    apply e.injective
    change e (e.symm ((twist E d).galoisRepresentation.ρ t x)) =
      e (-(E.galoisRepresentation.ρ t (e.symm x)))
    rw [e.apply_symm_apply, map_neg]
    have he := forward_anticommutes E d v.val h1 h3 hs' hv t ht (e.symm x)
    change e (E.galoisRepresentation.ρ t (e.symm x)) =
      -((twist E d).galoisRepresentation.ρ t (e (e.symm x))) at he
    rw [e.apply_symm_apply] at he
    rw [he, neg_neg]

#print axioms coeffTwist

end

end H2GeometricTwist
