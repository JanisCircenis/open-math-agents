import H2CocycleTransport
import H2UpperGaloisTopology
import H2RationalKummer

/-! Geometric point coefficients in the two algebraic closure models. -/
namespace H2UpperPointComparison

open WeierstrassCurve.Affine H2CocycleTransport
open H2KummerCocycle H2KummerRepresentation
open scoped Classical

set_option linter.style.haveILetI false

noncomputable section

private def pointCongr {k : Type*} [Field k]
    {W W' : WeierstrassCurve.Affine k} (h : W = W') : W.Point ≃+ W'.Point :=
  h ▸ AddEquiv.refl W.Point

private theorem pointCongr_some {k : Type*} [Field k]
    {W W' : WeierstrassCurve.Affine k} (h : W = W') {x y : k}
    (hn : W.Nonsingular x y) :
    pointCongr h (Point.some x y hn) =
      Point.some x y (h ▸ hn) := by
  subst W'
  rfl

variable (E : WeierstrassCurve.Affine ℚ)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ))
  (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)

private abbrev EK := E.baseChange K
private abbrev H := K.fixingSubgroup
private abbrev A := AlgebraicClosure K
private abbrev B := AlgebraicClosure ℚ

private theorem curve_eq : (EK E K).baseChange (A K) = E.baseChange (A K) :=
  E.map_baseChange (Algebra.ofId K (A K))

private def mapPointEquiv : (E.baseChange (A K)).Point ≃+ (E.baseChange B).Point :=
  { Point.map (W' := E) α.toAlgHom with
    invFun := Point.map (W' := E) α.symm.toAlgHom
    left_inv := fun P => by
      change Point.map α.symm.toAlgHom (Point.map α.toAlgHom P) = P
      rw [Point.map_map]
      have h : α.symm.toAlgHom.comp α.toAlgHom = AlgHom.id K (A K) := by ext; simp
      rw [h]
      cases P <;> rfl
    right_inv := fun P => by
      change Point.map α.toAlgHom (Point.map α.symm.toAlgHom P) = P
      rw [Point.map_map]
      have h : α.toAlgHom.comp α.symm.toAlgHom = AlgHom.id K B := by ext; simp
      rw [h]
      cases P <;> rfl }

private def pointEquiv : (EK E K).galoisRepresentation ≃+
    (TopRep.res (H K).subtype E.galoisRepresentation) :=
  (pointCongr (curve_eq E K)).trans (mapPointEquiv E K α)

/-- The Galois action on the base changed curve's geometric points agrees
with the restricted rational action after changing algebraic closures. -/
def pointChange :
    Change (EK E K).galoisRepresentation
      (TopRep.res (H K).subtype E.galoisRepresentation) where
  group := H2UpperGaloisTopology.mulEquiv K α
  group_cont := H2UpperGaloisTopology.continuous_mulEquiv K α
  group_symm_cont := H2UpperGaloisTopology.continuous_mulEquiv_symm K α
  coeff := (pointEquiv E K α).toIntLinearEquiv
  coeff_cont := by
    letI : DiscreteTopology (EK E K).galoisRepresentation := ⟨rfl⟩
    exact continuous_of_discreteTopology
  coeff_symm_cont := by
    letI : DiscreteTopology (TopRep.res (H K).subtype E.galoisRepresentation) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  commutes := by
    intro g P
    change pointEquiv E K α (Point.map (W' := EK E K) g.toAlgHom P) =
      Point.map (W' := E) (H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom
        (pointEquiv E K α P)
    cases P with
    | zero =>
      change pointEquiv E K α (Point.map (W' := EK E K) g.toAlgHom 0) =
        Point.map (W' := E) (H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom
          (pointEquiv E K α 0)
      exact (map_zero (pointEquiv E K α)).trans (Point.map_zero _).symm
    | some x y h =>
      change mapPointEquiv E K α (pointCongr (curve_eq E K)
        (Point.map (W' := EK E K) g.toAlgHom (Point.some x y h))) =
        Point.map (W' := E) (H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom
          (mapPointEquiv E K α (pointCongr (curve_eq E K) (Point.some x y h)))
      simp only [Point.map_some, pointCongr_some]
      change Point.some (α (g.toAlgHom x)) (α (g.toAlgHom y)) _ =
        Point.some ((H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom (α x))
          ((H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom (α y)) _
      have hα (z : A K) : (H2UpperGaloisTopology.mulEquiv K α g).val.toAlgHom (α z) =
          α (g.toAlgHom z) := by
        change α (g.toAlgHom (α.symm (α z))) = _
        rw [α.symm_apply_apply]
      exact Eq.mpr (Point.some.injEq _ _ _ _ _ _) ⟨(hα x).symm, (hα y).symm⟩

instance baseChangedPointsDiscrete :
    DiscreteTopology (EK E K).galoisRepresentation := ⟨rfl⟩

abbrev standardTorsion :=
  torsionRep (EK E K).galoisRepresentation 2

abbrev standardInclusion :=
  torsionInclusion (EK E K).galoisRepresentation 2

private def primaryEquiv {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (e : P ≃ₗ[ℤ] Q) (p : ℕ) :
    ↥(AddCommGroup.primaryComponent P p) ≃ₗ[ℤ] ↥(AddCommGroup.primaryComponent Q p) where
  toFun x := ⟨e x.val, by
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp y.property
    exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' n x := Subtype.ext (map_zsmul e n x.val)

/-- The change of model restricts to the primary torsion subrepresentations. -/
def torsionChange :
    Change (standardTorsion E K)
      (TopRep.res (H K).subtype (rationalTwoTorsion E)) where
  group := (pointChange E K α).group
  group_cont := (pointChange E K α).group_cont
  group_symm_cont := (pointChange E K α).group_symm_cont
  coeff := primaryEquiv (pointChange E K α).coeff 2
  coeff_cont := by
    letI : DiscreteTopology (standardTorsion E K) := by
      change DiscreteTopology (Torsion (EK E K).galoisRepresentation 2)
      infer_instance
    exact continuous_of_discreteTopology
  coeff_symm_cont := by
    letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    letI : DiscreteTopology (TopRep.res (H K).subtype (rationalTwoTorsion E)) := by
      change DiscreteTopology (Torsion E.galoisRepresentation 2)
      infer_instance
    exact continuous_of_discreteTopology
  commutes g x := Subtype.ext ((pointChange E K α).commutes g x.val)

theorem change_inclusion (x : standardTorsion E K) :
    (pointChange E K α).coeff ((standardInclusion E K).hom x) =
      ((TopRep.resFunctor (H K).subtype).map (H2RationalKummer.inclusion E)).hom
        ((torsionChange E K α).coeff x) := rfl

theorem continuousOrbits_from_change
    {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    {X : TopRep ℤ G} {Y : TopRep ℤ D} (c : Change X Y) (hY : ContinuousOrbits Y) :
    ContinuousOrbits X := fun a => by
  have he (g : G) : X.ρ g a = c.coeff.symm (Y.ρ (c.group g) (c.coeff a)) :=
    (c.coeff.symm_apply_apply _).symm.trans (congrArg c.coeff.symm (c.commutes g a))
  change Continuous (fun g : G => X.ρ g a)
  exact (c.coeff_symm_cont.comp ((hY (c.coeff a)).comp c.group_cont)).congr (fun g => (he g).symm)

#print axioms torsionChange
#print axioms change_inclusion

#print axioms pointChange

end

end H2UpperPointComparison
