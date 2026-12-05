import H2CanonicalRestriction
import H2CompletionTowerImage

/-! Compare the actual Selmer place map with the quadratic pullback image. -/
namespace H2CanonicalRestriction

open IntermediateField H2CompletionGalois

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

/-- Transport the library's upper restriction to the subgroup of the
fixed rational algebraic closure. -/
def placeMap {F C : Type*} [Field F] [Field C]
    (K : IntermediateField F (AlgebraicClosure F)) [Algebra K C]
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) :
    Field.absoluteGaloisGroup C →* K.fixingSubgroup :=
  (α.autCongr.trans K.fixingSubgroupEquiv.symm).toMonoidHom.comp
    (Field.absoluteGaloisGroup.map (algebraMap K C)).toMonoidHom

/-- The freely chosen closure embedding for the lower map. -/
def chosenAlgebraEmbedding (F B : Type*) [Field F] [Field B] [Algebra F B] :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure B where
  __ := chosenEmbedding (algebraMap F B)
  commutes' x := (chosenEmbedding_commutes (algebraMap F B) x).trans
    (IsScalarTower.algebraMap_apply F B (AlgebraicClosure B) x).symm

theorem lowerMap_eq_canonical
    (F B : Type*) [Field F] [Field B] [Algebra F B] :
    let e := chosenAlgebraEmbedding F B
    letI : Algebra (AlgebraicClosure F) (AlgebraicClosure B) := e.toAlgebra
    letI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure B) :=
      .of_algebraMap_eq fun x => (e.commutes x).symm
    Field.absoluteGaloisGroup.mapOfAlgebra F B =
      Field.absoluteGaloisGroup.map (algebraMap F B) := by
  intro e
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure B) := e.toAlgebra
  haveI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure B) :=
    .of_algebraMap_eq fun x => (e.commutes x).symm
  apply ContinuousMonoidHom.ext
  intro g
  apply AlgEquiv.ext
  intro x
  apply e.injective
  change algebraMap (AlgebraicClosure F) (AlgebraicClosure B)
      ((Field.absoluteGaloisGroup.mapOfAlgebra F B g).toAlgHom x) =
    chosenEmbedding (algebraMap F B)
      ((Field.absoluteGaloisGroup.map (algebraMap F B) g).toAlgHom x)
  exact (mapOfAlgebra_commutes (F := F) (B := B) g x).trans
    (chosenEmbedding_restrict (algebraMap F B) g x).symm

variable {F B C : Type*} [Field F] [NontriviallyNormedField B] [CompleteSpace B]
  [Field C] [TopologicalSpace C] [IsTopologicalAddGroup C] [T2Space C]
  [Algebra B C] [ContinuousSMul B C] [FiniteDimensional B C]
  [Algebra F B] [Algebra (AlgebraicClosure F) (AlgebraicClosure B)]
  [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure B)]
  [Algebra C (AlgebraicClosure B)] [IsScalarTower B C (AlgebraicClosure B)]

/-- Pointwise compatibility over the upper global field identifies the
canonical completion image with the conjugate pullback up to inner
conjugation by an element fixing that field. -/
theorem canonical_place_image
    (K : IntermediateField F (AlgebraicClosure F)) [Algebra K C]
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) (s : Field.absoluteGaloisGroup F)
    (dense : DenseRange (algebraMap K C))
    (hmatch : ∀ x : K, algebraMap (AlgebraicClosure F) (AlgebraicClosure B) (s.toAlgHom x.val) =
      algebraMap C (AlgebraicClosure B) (algebraMap K C x)) :
    ∃ u : K.fixingSubgroup, Set.range (placeMap K α (C := C)) =
      {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup B,
        (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra F B d * s} := by
  let A := AlgebraicClosure F
  let M := AlgebraicClosure B
  let t : A ≃ₐ[F] A := s
  let e := IsScalarTower.toAlgHom F A M
  let φ : (M ≃ₐ[B] M) →* (A ≃ₐ[F] A) :=
    (Field.absoluteGaloisGroup.mapOfAlgebra F B).toMonoidHom
  have compat : (e ∘ t) '' (K : Set A) =
      (IsScalarTower.toAlgHom B C M) '' Set.range (algebraMap K C) := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨algebraMap K C (⟨x, hx⟩ : K), Set.mem_range_self (⟨x, hx⟩ : K),
        (hmatch ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, x.property, hmatch x⟩
  obtain ⟨r, hrange, hr⟩ := exists_completionMap_of_dense e φ
    (mapOfAlgebra_commutes (F := F) (B := B)) K t dense compat
  letI aKM : Algebra (↥K) (AlgebraicClosure B) :=
    ((algebraMap C (AlgebraicClosure B)).comp (algebraMap K C)).toAlgebra
  haveI : @IsScalarTower (↥K) C (AlgebraicClosure B)
      (inferInstance : Algebra (↥K) C).toSMul
      (inferInstance : Algebra C (AlgebraicClosure B)).toSMul aKM.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eK : A →ₐ[K] M :=
    { (e.comp t.toAlgHom).toRingHom with commutes' := hmatch }
  haveI : Algebra.IsAlgebraic C M := Algebra.IsAlgebraic.tower_top (K := B) C
  haveI : IsAlgClosure C M := ⟨inferInstance, inferInstance⟩
  let β := IsAlgClosure.equiv C (AlgebraicClosure C) M
  let r' : Field.absoluteGaloisGroup C →* (A ≃ₐ[K] A) :=
    K.fixingSubgroupEquiv.toMonoidHom.comp (r.comp β.autCongr.toMonoidHom)
  have he (g : Field.absoluteGaloisGroup C) x :
      eK (r' g x) = β (g.toAlgHom (β.symm (eK x))) := by
    let d := β.autCongr (show AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C from g)
    change e (t ((r d).val x)) = d (e (t x))
    rw [hr]
    change e (t (t.symm (φ (d.restrictScalars B) (t x)))) = _
    rw [t.apply_symm_apply]
    exact mapOfAlgebra_commutes (F := F) (B := B) (d.restrictScalars B) (t x)
  obtain ⟨u, hu⟩ := restriction_conjugate_to_canonical α β eK r' he
  let u' := K.fixingSubgroupEquiv.symm u
  refine ⟨u', Set.ext fun j => ?_⟩
  have point (g : Field.absoluteGaloisGroup C) :
      placeMap K α g = u'⁻¹ * r (β.autCongr g) * u' := by
    apply K.fixingSubgroupEquiv.injective
    simp only [map_mul, map_inv]
    exact hu g
  constructor
  · rintro ⟨g, rfl⟩
    have hm : r (β.autCongr g) ∈ Set.range r := Set.mem_range_self _
    rw [hrange] at hm
    obtain ⟨d, hd⟩ := hm
    refine ⟨d, ?_⟩
    rw [point]
    have hc : u' * (u'⁻¹ * r (β.autCongr g) * u') * u'⁻¹ = r (β.autCongr g) := by
      simp [← mul_assoc]
    rw [hc]
    exact hd
  · intro hj
    have hm : u' * j * u'⁻¹ ∈ Set.range r := by
      rw [hrange]
      exact hj
    obtain ⟨d, hd⟩ := hm
    obtain ⟨g, hg⟩ := β.autCongr.surjective d
    let g' : Field.absoluteGaloisGroup C := g
    refine ⟨g', (point g').trans ?_⟩
    change u'⁻¹ * r (β.autCongr g) * u' = j
    rw [hg, hd]
    simp [← mul_assoc]

#print axioms canonical_place_image

section Align

variable [Algebra F C] [IsScalarTower F B C]

omit [Algebra C (AlgebraicClosure B)] [IsScalarTower B C (AlgebraicClosure B)] in
/-- At each upper place, choose an alignment of the global closure so the
canonical restriction image has the conjugate pullback form. -/
theorem exists_canonical_place_image
    (K : IntermediateField F (AlgebraicClosure F)) [hN : Normal F K]
    [Algebra K C] [IsScalarTower F K C]
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F)
    (dense : DenseRange (algebraMap K C)) :
    ∃ (s : Field.absoluteGaloisGroup F) (u : K.fixingSubgroup),
      Set.range (placeMap K α (C := C)) =
        {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup B,
          (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra F B d * s} := by
  let i : C →ₐ[B] AlgebraicClosure B := IsAlgClosed.lift
  letI : Algebra C (AlgebraicClosure B) := i.toAlgebra
  haveI : IsScalarTower B C (AlgebraicClosure B) := .of_algebraMap_eq fun b => (i.commutes b).symm
  let j : K →ₐ[F] AlgebraicClosure B := (i.restrictScalars F).comp (IsScalarTower.toAlgHom F K C)
  letI : IsAlgClosure F (AlgebraicClosure F) :=
    ⟨AlgebraicClosure.isAlgClosed F, AlgebraicClosure.isAlgebraic F⟩
  let hA : Normal F (AlgebraicClosure F) := IsAlgClosure.normal F (AlgebraicClosure F)
  obtain ⟨s, hs⟩ := @exists_align_embedding F (AlgebraicClosure F) (AlgebraicClosure B)
    _ _ _ _ _ _ _ hA K hN j
  exact ⟨s, canonical_place_image K α s dense hs⟩

#print axioms exists_canonical_place_image

end Align


end

end H2CanonicalRestriction
