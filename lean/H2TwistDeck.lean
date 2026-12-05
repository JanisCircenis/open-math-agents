import H2QuadraticSelmerDeck
import H2CocycleTransport

/-! A quadratic twist changes the sign of the deck norm on restricted
cohomology while preserving all local coboundary tests upstairs. -/
namespace H2TwistDeck

open CategoryTheory H2CocycleTransport H2KummerCocycle H2QuadraticRestriction
open H2QuadraticCorestriction H2QuadraticSelmer H2QuadraticLocal

noncomputable section

set_option maxHeartbeats 1500000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (t : G)

/-- Coefficient equivalence over the quadratic field with opposite action
of a chosen element of the other coset. -/
structure CoeffTwist (X' X : TopRep ℤ G) where
  equiv : X' ≃ₗ[ℤ] X
  continuous_toFun : Continuous equiv
  continuous_invFun : Continuous equiv.symm
  onSubgroup : ∀ (h : H) (x : X'), equiv (X'.ρ h.val x) = X.ρ h.val (equiv x)
  onCosetRep : ∀ x : X', equiv (X'.ρ t x) = -(X.ρ t (equiv x))

variable {X' X Y' Y : TopRep ℤ G}

def CoeffTwist.change (a : CoeffTwist H t X' X) :
    Change (TopRep.res H.subtype X') (TopRep.res H.subtype X) where
  group := MulEquiv.refl H
  group_cont := continuous_id
  group_symm_cont := continuous_id
  coeff := a.equiv
  coeff_cont := a.continuous_toFun
  coeff_symm_cont := a.continuous_invFun
  commutes := a.onSubgroup

private abbrev Xr (Z : TopRep ℤ G) := TopRep.res H.subtype Z
private abbrev restrictCocycle (Z : TopRep ℤ G) (b : Cocycles Z) : Cocycles (Xr H Z) :=
  ⟨⟨fun h => b.val h.val, b.val.continuous.comp continuous_subtype_val⟩,
    fun g k => b.property g.val k.val⟩

private theorem signed_norm_cocycle (a : CoeffTwist H t X' X)
    (hH : H.index = 2) (ht : t ∉ H) (ho : IsOpen (H : Set G))
    (b : Cocycles (Xr H X')) :
    cocycleEquiv (a.change H t) (restrictCocycle H X'
      (corestrictCocycles H hH t ht X' ho b)) +
        restrictCocycle H X (corestrictCocycles H hH t ht X ho
          (cocycleEquiv (a.change H t) b)) =
      (2 : ℕ) • cocycleEquiv (a.change H t) b := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  let k : H := ⟨t⁻¹ * g.val * t,
    by simpa only [inv_inv] using (H.normal_of_index_eq_two hH).conj_mem g.val g.property t⁻¹⟩
  have hp := corestrict_apply_mem H hH t ht X' ho b g
  have hm := corestrict_apply_mem H hH t ht X ho (cocycleEquiv (a.change H t) b) g
  change (corestrictCocycles H hH t ht X' ho b).val g.val =
    b.val g + X'.ρ t (b.val k) at hp
  change (corestrictCocycles H hH t ht X ho (cocycleEquiv (a.change H t) b)).val g.val =
    a.equiv (b.val g) + X.ρ t (a.equiv (b.val k)) at hm
  change a.equiv ((corestrictCocycles H hH t ht X' ho b).val g.val) +
    (corestrictCocycles H hH t ht X ho (cocycleEquiv (a.change H t) b)).val g.val =
      (2 : ℕ) • a.equiv (b.val g)
  rw [hp, hm, map_add, a.onCosetRep]
  abel

variable {V : Type*} {D : V → Type*} [∀ v, Group (D v)] (φ : ∀ v, D v →* G)
  (f' : X' ⟶ Y') (f : X ⟶ Y)
  (a : CoeffTwist H t X' X) (b : CoeffTwist H t Y' Y)

private theorem local_condition_iff
    (comm : ∀ x : X', b.equiv (f'.hom x) = f.hom (a.equiv x))
    (c : Cocycles (Xr H X')) (v : V) :
    LocalAbove Y H (φ v) (mapCocycles ((TopRep.resFunctor H.subtype).map f)
        (cocycleEquiv (a.change H t) c)) ↔
      LocalAbove Y' H (φ v) (mapCocycles ((TopRep.resFunctor H.subtype).map f') c) := by
  have he (k : H) :
      (mapCocycles ((TopRep.resFunctor H.subtype).map f) (cocycleEquiv (a.change H t) c)).val k =
      b.equiv ((mapCocycles ((TopRep.resFunctor H.subtype).map f') c).val k) :=
    (comm (c.val k)).symm
  constructor
  · intro h k
    obtain ⟨y, hy⟩ := h k
    refine ⟨b.equiv.symm y, fun d hd => b.equiv.injective ?_⟩
    let j : H := ⟨k⁻¹ * φ v d * k, hd⟩
    change b.equiv ((mapCocycles ((TopRep.resFunctor H.subtype).map f') c).val j) =
      b.equiv (Y'.ρ j.val (b.equiv.symm y) - b.equiv.symm y)
    rw [← he, map_sub, b.onSubgroup, b.equiv.apply_symm_apply]
    exact hy d hd
  · intro h k
    obtain ⟨y, hy⟩ := h k
    refine ⟨b.equiv y, fun d hd => ?_⟩
    let j : H := ⟨k⁻¹ * φ v d * k, hd⟩
    have hh : (mapCocycles ((TopRep.resFunctor H.subtype).map f') c).val j =
        Y'.ρ j.val y - y := hy d hd
    change (mapCocycles ((TopRep.resFunctor H.subtype).map f)
      (cocycleEquiv (a.change H t) c)).val j = Y.ρ j.val (b.equiv y) - b.equiv y
    rw [he, hh, map_sub, b.onSubgroup]

variable (hX' : ContinuousOrbits X') (hX : ContinuousOrbits X)

private abbrev eH := h1Equiv (a.change H t) (restrictedOrbits H X' hX') (restrictedOrbits H X hX)

private theorem upper_mem_iff
    (comm : ∀ x : X', b.equiv (f'.hom x) = f.hom (a.equiv x))
    (c : H1 (Xr H X') (restrictedOrbits H X' hX')) :
    eH H t a hX' hX c ∈ ExtensionSelmer f φ H hX ↔ c ∈ ExtensionSelmer f' φ H hX' := by
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨d', rfl⟩ := (cocycleEquiv (a.change H t)).surjective d
    refine ⟨d', (mem_upperCocycles f' φ H d').2 ?_, (eH H t a hX' hX).injective ?_⟩
    · exact fun v => (local_condition_iff H t φ f' f a b comm d' v).1
        ((mem_upperCocycles f φ H _).1 hd v)
    · exact he
  · rintro ⟨d, hd, rfl⟩
    refine ⟨cocycleEquiv (a.change H t) d, (mem_upperCocycles f φ H _).2 ?_, rfl⟩
    exact fun v => (local_condition_iff H t φ f' f a b comm d v).2
      ((mem_upperCocycles f' φ H d).1 hd v)

/-- Over the quadratic field the twist and untwisted Selmer groups agree. -/
def extensionEquiv (comm : ∀ x : X', b.equiv (f'.hom x) = f.hom (a.equiv x)) :
    ExtensionSelmer f' φ H hX' ≃ₗ[ℤ] ExtensionSelmer f φ H hX :=
  let e := eH H t a hX' hX
  { toFun := fun x => ⟨e x.val, (upper_mem_iff H t φ f' f a b hX' hX comm x.val).2 x.property⟩
    invFun := fun y => ⟨e.symm y.val, (upper_mem_iff H t φ f' f a b hX' hX comm _).1
      (by change e (e.symm y.val) ∈ _; rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
    map_smul' := fun n x => Subtype.ext (map_zsmul e n x.val) }

/-- Under the upper Selmer equivalence, the deck operator changes sign. -/
theorem deck_anticommutes
    (comm : ∀ x : X', b.equiv (f'.hom x) = f.hom (a.equiv x))
    (hH : H.index = 2) (ht : t ∉ H) (ho : IsOpen (H : Set G))
    (hY' : ContinuousOrbits Y') (hY : ContinuousOrbits Y)
    (x : ExtensionSelmer f' φ H hX') :
    extensionEquiv H t φ f' f a b hX' hX comm (deck f' φ H hH t ht ho hX' hY' x) =
      -deck f φ H hH t ht ho hX hY (extensionEquiv H t φ f' f a b hX' hX comm x) := by
  apply Subtype.ext
  let e := eH H t a hX' hX
  let n' := (restrictH1 H X' hX').comp (corestrictH1 H hH t ht X' ho hX')
  let n := (restrictH1 H X hX).comp (corestrictH1 H hH t ht X ho hX)
  change e (n' x.val - x.val) = -(n (e x.val) - e x.val)
  have he (y : H1 (Xr H X') (restrictedOrbits H X' hX')) :
      e (n' y) + n (e y) = (2 : ℕ) • e y := by
    obtain ⟨c, rfl⟩ := (LinearMap.range (coboundary (Xr H X') (restrictedOrbits H X' hX'))).mkQ_surjective y
    have hc := congrArg (classOf (Xr H X) (restrictedOrbits H X hX))
      (signed_norm_cocycle H t a hH ht ho c)
    rw [map_add, map_nsmul] at hc
    exact hc
  rw [map_sub]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (e (n' x.val) + n (e x.val)) - (2 : ℕ) • e x.val := by abel
    _ = 0 := by rw [he, sub_self]

#print axioms extensionEquiv
#print axioms deck_anticommutes

end

end H2TwistDeck
