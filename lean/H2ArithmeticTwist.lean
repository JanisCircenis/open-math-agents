import H2ArithmeticExtensionSelmer
import H2TwistDeck
import H2TwistCorank

/-! Quadratic signed norm identities for arithmetic Selmer groups. -/
namespace H2ArithmeticTwist

open H2KummerCocycle H2KummerRepresentation H2QuadraticRationalSelmer
open H2QuadraticSelmer H2TwistDeck NumberField

noncomputable section

set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

variable (E Et : WeierstrassCurve.Affine ℚ)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

abbrev H : Subgroup GQ := K.fixingSubgroup
private abbrev φ (v : PlaceQ) := (localMap v : LocalGroup v →* GQ)
abbrev Upper := H2ArithmeticExtensionSelmer.Selmer E K

theorem index_two (hK : Module.finrank ℚ K = 2) : (H K).index = 2 := by
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  haveI : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  exact K.finrank_eq_fixingSubgroup_index.symm.trans hK

private def primaryEquiv {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (e : P ≃ₗ[ℤ] Q) :
    ↥(AddCommGroup.primaryComponent P 2) ≃ₗ[ℤ] ↥(AddCommGroup.primaryComponent Q 2) where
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

private instance point_discrete (W : WeierstrassCurve.Affine ℚ) :
    DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

private instance torsion_discrete (W : WeierstrassCurve.Affine ℚ) :
    DiscreteTopology (rationalTwoTorsion W) := by
  change DiscreteTopology (Torsion W.galoisRepresentation 2)
  infer_instance

private def torsionTwist (t : GQ)
    (b : CoeffTwist (H K) t Et.galoisRepresentation E.galoisRepresentation) :
    CoeffTwist (H K) t (rationalTwoTorsion Et) (rationalTwoTorsion E) where
  equiv := primaryEquiv b.equiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology
  onSubgroup h x := Subtype.ext (b.onSubgroup h x.val)
  onCosetRep x := Subtype.ext (b.onCosetRep x.val)

/-- Transfer for the original curve and its twist on the same arithmetic
upper Selmer group, with the two signs of the deck norm. -/
theorem signed_arithmetic_maps (hK : Module.finrank ℚ K = 2) (t : GQ) (ht : t ∉ H K)
    (b : CoeffTwist (H K) t Et.galoisRepresentation E.galoisRepresentation) :
    ∃ (rp : CheckedSelmer E →ₗ[ℤ] Upper E K)
      (cp : Upper E K →ₗ[ℤ] CheckedSelmer E)
      (rm : CheckedSelmer Et →ₗ[ℤ] Upper E K)
      (cm : Upper E K →ₗ[ℤ] CheckedSelmer Et)
      (σ : Upper E K →ₗ[ℤ] Upper E K),
      Function.Involutive σ ∧ (∀ a, cp (rp a) = (2 : ℕ) • a) ∧
        (∀ a, cm (rm a) = (2 : ℕ) • a) ∧
        (∀ y, rp (cp y) = y + σ y) ∧ (∀ y, rm (cm y) = y - σ y) := by
  let L := H K
  have hn : L.index = 2 := index_two K hK
  have : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by rw [hK]; decide)
  have ho : IsOpen (L : Set GQ) := K.fixingSubgroup_isOpen
  let f := H2RationalKummer.inclusion E
  let ft := H2RationalKummer.inclusion Et
  let hX := H2RationalKummer.torsion_orbits E
  let hXt := H2RationalKummer.torsion_orbits Et
  let hY := H2RationalKummer.point_orbits E
  let hYt := H2RationalKummer.point_orbits Et
  let a := torsionTwist E Et K t b
  let e := extensionEquiv L t φ ft f a b hXt hX (fun _ => rfl)
  let A := H2ArithmeticExtensionSelmer.arithmeticSelmerEquiv E K hK
    (H2ArithmeticExtensionSelmer.closureEquiv K)
  let p := baseSelmerEquiv E
  let m := baseSelmerEquiv Et
  let r := restrictSelmer f φ L hX
  let c := corestrictSelmer f φ L hn t ht ho hX hY
  let rt := restrictSelmer ft φ L hXt
  let ct := corestrictSelmer ft φ L hn t ht ho hXt hYt
  let σ := deck f φ L hn t ht ho hX hY
  let τ := deck ft φ L hn t ht ho hXt hYt
  have hanti (y : Extension Et K) : e (τ y) = -σ (e y) :=
    deck_anticommutes L t φ ft f a b hXt hX (fun _ => rfl) hn ht ho hYt hY y
  let rt' := e.toLinearMap.comp rt
  let ct' := ct.comp e.symm.toLinearMap
  have hm (y : Extension E K) : rt' (ct' y) = y - σ y := by
    change e (rt (ct (e.symm y))) = y - σ y
    have hh := restrict_corestrict_selmer ft φ L hn t ht ho hXt hYt (e.symm y)
    change rt (ct (e.symm y)) = e.symm y + τ (e.symm y) at hh
    rw [hh, map_add, hanti, e.apply_symm_apply, sub_eq_add_neg]
  refine ⟨A.symm.toLinearMap.comp (r.comp p.toLinearMap),
    p.symm.toLinearMap.comp (c.comp A.toLinearMap),
    A.symm.toLinearMap.comp (rt'.comp m.toLinearMap),
    m.symm.toLinearMap.comp (ct'.comp A.toLinearMap),
    A.symm.toLinearMap.comp (σ.comp A.toLinearMap), ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    apply A.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.apply_symm_apply]
    exact deck_involutive f φ L hn t ht ho hX hY (A y)
  · intro x
    apply p.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.apply_symm_apply, p.apply_symm_apply, map_nsmul]
    exact corestrict_restrict_selmer f φ L hn t ht ho hX hY (p x)
  · intro x
    apply m.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.apply_symm_apply, m.apply_symm_apply, map_nsmul]
    change ct (e.symm (e (rt (m x)))) = (2 : ℕ) • m x
    rw [e.symm_apply_apply]
    exact corestrict_restrict_selmer ft φ L hn t ht ho hXt hYt (m x)
  · intro y
    apply A.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, p.apply_symm_apply, A.apply_symm_apply, map_add]
    exact restrict_corestrict_selmer f φ L hn t ht ho hX hY (A y)
  · intro y
    apply A.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, m.apply_symm_apply, A.apply_symm_apply, map_sub]
    exact hm (A y)

#print axioms signed_arithmetic_maps

end

end H2ArithmeticTwist
