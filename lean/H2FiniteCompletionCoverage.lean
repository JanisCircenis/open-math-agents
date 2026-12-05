import H2FiniteCompletionTransport
import H2FiniteCompletionTower
import H2CanonicalCompletionImage

/-! Transporting a finite place over the same base place. -/
namespace H2FiniteCompletion

open IsDedekindDomain NumberField
open scoped Valued H2FiniteCompletion

set_option linter.style.haveILetI false

noncomputable section

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (a : L ≃ₐ[F] L) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))

omit [NumberField F] [NumberField L] in
theorem transport_liesOver [w.asIdeal.LiesOver v.asIdeal] :
    (transport a.toRingEquiv w).asIdeal.LiesOver v.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv a.toRingEquiv
  have he : e.symm.toRingHom.comp (algebraMap (𝓞 F) (𝓞 L)) =
      algebraMap (𝓞 F) (𝓞 L) := by
    ext x
    exact a.symm.commutes (algebraMap (𝓞 F) F x)
  rw [Ideal.liesOver_iff, transport_asIdeal]
  change v.asIdeal = (w.asIdeal.map e).comap _
  rw [← Ideal.comap_symm]
  change v.asIdeal = (w.asIdeal.comap e.symm.toRingHom).comap (algebraMap (𝓞 F) (𝓞 L))
  rw [Ideal.comap_comap, he]
  exact (Ideal.liesOver_iff _ _).1 inferInstance

attribute [local instance] transport_liesOver

theorem completionEquiv_commutes [w.asIdeal.LiesOver v.asIdeal]
    (x : v.adicCompletion F) :
    completionEquiv a.toRingEquiv w (algebraMap (v.adicCompletion F) (w.adicCompletion L) x) =
      algebraMap (v.adicCompletion F) ((transport a.toRingEquiv w).adicCompletion L) x := by
  let e := completionEquiv a.toRingEquiv w
  let w' := transport a.toRingEquiv w
  let f : v.adicCompletion F → w'.adicCompletion L :=
    fun y => e (algebraMap (v.adicCompletion F) (w.adicCompletion L) y)
  let g : v.adicCompletion F → w'.adicCompletion L := algebraMap _ _
  have hf : Continuous f := (continuous_completionEquiv a.toRingEquiv w).comp
    (continuous_completionMap v w)
  have hg : Continuous g := continuous_completionMap v w'
  have he : f ∘ algebraMap F (v.adicCompletion F) = g ∘ algebraMap F (v.adicCompletion F) := by
    funext y
    change e (algebraMap (v.adicCompletion F) (w.adicCompletion L) (algebraMap F _ y)) =
      algebraMap (v.adicCompletion F) (w'.adicCompletion L) (algebraMap F _ y)
    rw [← IsScalarTower.algebraMap_apply F (v.adicCompletion F) (w.adicCompletion L),
      ← IsScalarTower.algebraMap_apply F (v.adicCompletion F) (w'.adicCompletion L)]
    rw [IsScalarTower.algebraMap_apply F L (w.adicCompletion L),
      IsScalarTower.algebraMap_apply F L (w'.adicCompletion L)]
    change completionEquiv a.toRingEquiv w _ = _
    rw [completionEquiv_algebraMap]
    exact congrArg (algebraMap L (w'.adicCompletion L)) (a.commutes y)
  exact congrFun ((v.denseRange_algebraMap F).equalizer hf hg he) x

#print axioms completionEquiv_commutes

section Coverage

open IntermediateField

/-- Each prescribed conjugate pullback over a finite rational place is
realized by a finite completion of the quadratic extension. -/
private theorem finitePlace_compatible_embedding
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : Field.absoluteGaloisGroup ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra (v.adicCompletion ℚ)).toSMul] :
    ∃ (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal.LiesOver v.asIdeal),
      letI := hw
      ∃ i : w.adicCompletion K →ₐ[v.adicCompletion ℚ] AlgebraicClosure (v.adicCompletion ℚ),
        ∀ x : K, algebraMap (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
          (s.toAlgHom x.val) = i (algebraMap K (w.adicCompletion K) x) := by
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  letI := hn
  obtain ⟨w₀, hw₀⟩ := finitePlace_has_upper (L := K) v
  letI : w₀.asIdeal.LiesOver v.asIdeal := hw₀
  let B := v.adicCompletion ℚ
  let M := AlgebraicClosure B
  let i₀ : w₀.adicCompletion K →ₐ[B] M := IsAlgClosed.lift
  let j₀ : K →ₐ[ℚ] M := (i₀.restrictScalars ℚ).comp
    (IsScalarTower.toAlgHom ℚ K (w₀.adicCompletion K))
  letI : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  let hA : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  obtain ⟨s₀, hs₀⟩ := @H2CompletionGalois.exists_align_embedding
    ℚ (AlgebraicClosure ℚ) M _ _ _ _ _ _ _ hA K hn j₀
  let t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := s
  let a := (s₀⁻¹ * t).restrictNormal K
  let w := transport a.symm.toRingEquiv w₀
  let hw : w.asIdeal.LiesOver v.asIdeal := transport_liesOver a.symm v w₀
  letI := hw
  let c := completionEquiv a.symm.toRingEquiv w₀
  let cB : w₀.adicCompletion K ≃ₐ[B] w.adicCompletion K :=
    AlgEquiv.ofRingEquiv (f := c) (completionEquiv_commutes a.symm v w₀)
  let i : w.adicCompletion K →ₐ[B] M := i₀.comp cB.symm.toAlgHom
  letI : Algebra (w.adicCompletion K) M := i.toAlgebra
  haveI : IsScalarTower B (w.adicCompletion K) M :=
    .of_algebraMap_eq fun b => (i.commutes b).symm
  have hmatch (x : K) :
      algebraMap (AlgebraicClosure ℚ) M (t x.val) =
        i (algebraMap K (w.adicCompletion K) x) := by
    have hc : c.symm (algebraMap K (w.adicCompletion K) x) =
        algebraMap K (w₀.adicCompletion K) (a x) := by
      apply c.injective
      rw [c.apply_symm_apply]
      have h := completionEquiv_algebraMap a.symm.toRingEquiv w₀ (a x)
      change c (algebraMap K (w₀.adicCompletion K) (a x)) =
        algebraMap K (w.adicCompletion K) (a.symm (a x)) at h
      rw [a.symm_apply_apply] at h
      exact h.symm
    change _ = i₀ (c.symm (algebraMap K (w.adicCompletion K) x))
    rw [hc]
    have hs := hs₀ (a x)
    change algebraMap (AlgebraicClosure ℚ) M (s₀ (a x).val) =
      i₀ (algebraMap K (w₀.adicCompletion K) (a x)) at hs
    rw [← hs]
    congr 1
    have ha : (a x).val = (s₀⁻¹ * t) x.val :=
      @AlgEquiv.restrictNormal_apply _ _ _ _ _ K hn (s₀⁻¹ * t) x
    rw [ha]
    exact (s₀.apply_symm_apply _).symm
  exact ⟨w, hw, i, hmatch⟩

/-- Each prescribed conjugate pullback over a finite rational place is
realized by a finite completion of the quadratic extension. -/
theorem finitePlace_realizes_conjugate
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : Field.absoluteGaloisGroup ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra (v.adicCompletion ℚ)).toSMul] :
    ∃ (w : HeightOneSpectrum (𝓞 K)),
      w.asIdeal.LiesOver v.asIdeal ∧
      ∃ (r : Field.absoluteGaloisGroup (w.adicCompletion K) →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup |
        ∃ d : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ (v.adicCompletion ℚ) d * s} := by
  obtain ⟨w, hw, hi⟩ := finitePlace_compatible_embedding K hK v s
  letI := hw
  obtain ⟨i, hmatch⟩ := hi
  let B := v.adicCompletion ℚ
  let M := AlgebraicClosure B
  letI : Algebra (w.adicCompletion K) M := i.toAlgebra
  haveI : IsScalarTower B (w.adicCompletion K) M :=
    .of_algebraMap_eq fun b => (i.commutes b).symm
  have compat :
      ((IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) M) ∘
          (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from s)) ''
          (K : Set (AlgebraicClosure ℚ)) =
        (IsScalarTower.toAlgHom B (w.adicCompletion K) M) '' Set.range (algebraMap K _) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨algebraMap K (w.adicCompletion K) (⟨x, hx⟩ : K),
        Set.mem_range_self (⟨x, hx⟩ : K), (hmatch ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, x.property, hmatch x⟩
  exact ⟨w, hw, H2CompletionGalois.exists_absolute_completionMap K s
    (w.denseRange_algebraMap K) compat⟩

#print axioms finitePlace_realizes_conjugate

/-- Each prescribed conjugate pullback over a finite rational place is
realized by a finite completion of the quadratic extension. -/
theorem finitePlace_realizes_canonical_conjugate
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : Field.absoluteGaloisGroup ℚ)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra (v.adicCompletion ℚ)).toSMul] :
    ∃ (w : HeightOneSpectrum (𝓞 K)), w.asIdeal.LiesOver v.asIdeal ∧
      ∃ u : K.fixingSubgroup, Set.range (H2CanonicalRestriction.placeMap K α (C := w.adicCompletion K)) =
        {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ (v.adicCompletion ℚ) d * s} := by
  obtain ⟨w, hw, hi⟩ := finitePlace_compatible_embedding K hK v s
  letI := hw
  obtain ⟨i, hmatch⟩ := hi
  let B := v.adicCompletion ℚ
  let M := AlgebraicClosure B
  letI : Algebra (w.adicCompletion K) M := i.toAlgebra
  haveI : IsScalarTower B (w.adicCompletion K) M :=
    .of_algebraMap_eq fun b => (i.commutes b).symm
  exact ⟨w, hw, H2CanonicalRestriction.canonical_place_image K α s
    (w.denseRange_algebraMap K) hmatch⟩

#print axioms finitePlace_realizes_canonical_conjugate


theorem finitePlace_canonical_image_of_liesOver
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K))
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)
    [w.asIdeal.LiesOver v.asIdeal]
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra (v.adicCompletion ℚ)).toSMul] :
    ∃ (s : Field.absoluteGaloisGroup ℚ) (u : K.fixingSubgroup),
      Set.range (H2CanonicalRestriction.placeMap K α (C := w.adicCompletion K)) =
        {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ (v.adicCompletion ℚ) d * s} := by
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  exact H2CanonicalRestriction.exists_canonical_place_image (F := ℚ)
    (B := v.adicCompletion ℚ) (C := w.adicCompletion K) K (hN := hn) α
    (w.denseRange_algebraMap K)

#print axioms finitePlace_canonical_image_of_liesOver

end Coverage

end

end H2FiniteCompletion
