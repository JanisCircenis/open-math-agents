import H2QuadraticSelmerDeck
import H2KummerFricke

/-! The local coboundary tests on the rational side are the local conditions
of the checked arithmetic Selmer group. -/
namespace H2QuadraticRationalSelmer

open CategoryTheory H2KummerCocycle H2KummerRepresentation H2GlobalKummer
open ContinuousCohomology NumberField IsDedekindDomain

set_option maxHeartbeats 1500000

noncomputable section

abbrev PlaceQ := InfinitePlace ℚ ⊕ HeightOneSpectrum (𝓞 ℚ)

private def LocalField : PlaceQ → Type
  | .inl v => v.Completion
  | .inr v => v.adicCompletion ℚ

private instance (v : PlaceQ) : Field (LocalField v) := by
  cases v with
  | inl v => exact (inferInstance : Field v.Completion)
  | inr v => exact (inferInstance : Field (v.adicCompletion ℚ))

abbrev LocalGroup (v : PlaceQ) := Field.absoluteGaloisGroup (LocalField v)

def localMap : ∀ v : PlaceQ, LocalGroup v →ₜ* GQ
  | .inl v => Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)
  | .inr v => Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))

variable (E : WeierstrassCurve.Affine ℚ)

abbrev CheckedSelmer := H2KummerFricke.Selmer E

private theorem local_zero_iff (a : H2KummerSha.GlobalPrimary E 2) :
    H2KummerSha.localObstruction E 2 a = 0 ↔
      ∀ v : PlaceQ, (ContinuousCohomology.map (localMap v) (𝟙 _) 1).hom a.val = 0 := by
  have hSha : a.val ∈ E.tateShafarevich ↔
      ∀ v : PlaceQ, (ContinuousCohomology.map (localMap v) (𝟙 _) 1).hom a.val = 0 := by
    change a.val ∈ (ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace ℚ => v.Completion) E.galoisRepresentation 1 ⊓
      ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) E.galoisRepresentation 1) ↔ _
    rw [AddSubgroup.mem_inf, ContinuousCohomology.mem_tateShafarevich,
      ContinuousCohomology.mem_tateShafarevich]
    exact ⟨fun h v => Sum.rec h.1 h.2 v, fun h => ⟨fun v => h (.inl v), fun v => h (.inr v)⟩⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hSha]
  constructor
  · rintro ⟨s, rfl⟩
    exact s.val.property
  · intro h
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp a.property
    let s : H2KummerSha.PrimarySha E 2 := ⟨⟨a.val, h⟩, ⟨n, Subtype.ext hn⟩⟩
    exact ⟨s, Subtype.ext rfl⟩

private abbrev localTests (v : PlaceQ) := (localMap v : LocalGroup v →* GQ)

private abbrev X := rationalTwoTorsion E
private abbrev i := H2RationalKummer.inclusion E
private abbrev hX := H2RationalKummer.torsion_orbits E

private theorem mem_base_iff (x : continuousCohomology 1 (X E)) :
    torsionComparison E x ∈ H2QuadraticSelmer.BaseSelmer (i E) localTests (hX E) ↔
      x ∈ CheckedSelmer E := by
  obtain ⟨c, hc⟩ :=
    (LinearMap.range (coboundary (X E) (hX E))).mkQ_surjective (torsionComparison E x)
  have he (b : Cocycles (X E)) (hb : classOf (X E) (hX E) b = torsionComparison E x) :
      (∀ v, H2QuadraticLocal.Local E.galoisRepresentation (localTests v) (mapCocycles (i E) b)) ↔
        x ∈ CheckedSelmer E := by
    have hg : rationalGlobalMap E x =
        (pointComparison E).symm (classOf E.galoisRepresentation
          (H2RationalKummer.point_orbits E) (mapCocycles (i E) b)) := by
      apply (pointComparison E).injective
      rw [LinearEquiv.apply_symm_apply, ← mapH1_classOf (i E), hb]
      exact H2KummerComparison.cohomologyEquiv_natural (i E) (hX E)
        (H2RationalKummer.point_orbits E) x
    change _ ↔ H2KummerSha.localObstruction E 2 (globalProjection E x) = 0
    rw [local_zero_iff, globalProjection_val, hg]
    exact forall_congr' fun v => (H2KummerComparison.restrict_eq_zero_iff_coboundary
      (localMap v) (H2RationalKummer.point_orbits E) (mapCocycles (i E) b)).symm
  constructor
  · rintro ⟨b, hb, hb'⟩
    exact (he b hb').1 ((H2QuadraticSelmer.mem_lowerCocycles (i E) localTests b).1 hb)
  · intro hx
    exact ⟨c, (H2QuadraticSelmer.mem_lowerCocycles (i E) localTests c).2 ((he c hc).2 hx), hc⟩

/-- Identify the rational local-test Selmer group with the Selmer kernel
used by the checked Fricke argument. -/
def baseSelmerEquiv :
    CheckedSelmer E ≃ₗ[ℤ] H2QuadraticSelmer.BaseSelmer (i E) localTests (hX E) :=
  { toFun := fun x => ⟨torsionComparison E x.val, (mem_base_iff E x.val).2 x.property⟩
    invFun := fun y => ⟨(torsionComparison E).symm y.val,
      (mem_base_iff E _).1 (by simpa only [LinearEquiv.apply_symm_apply] using y.property)⟩
    left_inv := fun x => Subtype.ext ((torsionComparison E).symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext ((torsionComparison E).apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add (torsionComparison E) x.val y.val)
    map_smul' := fun n x => Subtype.ext (map_zsmul (torsionComparison E) n x.val) }

/-- The extension local-test group attached to a quadratic subfield of the
fixed rational algebraic closure. -/
abbrev Extension (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
  H2QuadraticSelmer.ExtensionSelmer (i E) localTests
    (show Subgroup GQ from K.fixingSubgroup) (hX E)

/-- Restriction, transfer, and the deck involution on the rational Selmer
kernel and the quadratic pullback local-test group. -/
theorem exists_quadratic_maps_with_deck (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : Module.finrank ℚ K = 2) :
    ∃ (r : CheckedSelmer E →ₗ[ℤ] Extension E K)
      (c : Extension E K →ₗ[ℤ] CheckedSelmer E)
      (σ : Extension E K →ₗ[ℤ] Extension E K),
      Function.Involutive σ ∧ (∀ x, c (r x) = (2 : ℕ) • x) ∧ (∀ y, r (c y) = y + σ y) := by
  let H : Subgroup GQ := K.fixingSubgroup
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  have hn : H.index = 2 := K.finrank_eq_fixingSubgroup_index.symm.trans hK
  have hf : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by rw [hK]; decide)
  have ho : IsOpen (H : Set GQ) := K.fixingSubgroup_isOpen
  obtain ⟨t, ht, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp hn
  let r := H2QuadraticSelmer.restrictSelmer (i E) localTests H (hX E)
  let c := H2QuadraticSelmer.corestrictSelmer (i E) localTests H hn t ht ho (hX E)
    (H2RationalKummer.point_orbits E)
  let e := baseSelmerEquiv E
  let σ := H2QuadraticSelmer.deck (i E) localTests H hn t ht ho (hX E)
    (H2RationalKummer.point_orbits E)
  refine ⟨r.comp e.toLinearMap, e.symm.toLinearMap.comp c, σ,
    H2QuadraticSelmer.deck_involutive (i E) localTests H hn t ht ho (hX E)
      (H2RationalKummer.point_orbits E), ?_, ?_⟩
  · intro x
    apply e.injective
    change e (e.symm (c (r (e x)))) = e ((2 : ℕ) • x)
    rw [e.apply_symm_apply, map_nsmul]
    exact H2QuadraticSelmer.corestrict_restrict_selmer (i E) localTests H hn t ht ho
      (hX E) (H2RationalKummer.point_orbits E) (e x)
  · intro y
    change r (e (e.symm (c y))) = y + σ y
    rw [e.apply_symm_apply]
    exact H2QuadraticSelmer.restrict_corestrict_selmer (i E) localTests H hn t ht ho
      (hX E) (H2RationalKummer.point_orbits E) y

/-- The composite on the checked rational Selmer kernel is multiplication by two. -/
theorem exists_quadratic_maps (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : Module.finrank ℚ K = 2) :
    ∃ (r : CheckedSelmer E →ₗ[ℤ] Extension E K)
      (c : Extension E K →ₗ[ℤ] CheckedSelmer E), ∀ x, c (r x) = (2 : ℕ) • x := by
  obtain ⟨r, c, _, _, h, _⟩ := exists_quadratic_maps_with_deck E K hK
  exact ⟨r, c, h⟩

#print axioms baseSelmerEquiv
#print axioms exists_quadratic_maps_with_deck

end

end H2QuadraticRationalSelmer

