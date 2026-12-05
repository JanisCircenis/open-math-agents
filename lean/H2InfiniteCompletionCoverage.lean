import H2InfiniteCompletionTower
import H2CanonicalCompletionImage

/-! Every prescribed conjugate pullback over the real place is realized by
an infinite completion of the upper field. -/
namespace H2InfiniteCompletion

open NumberField InfinitePlace IntermediateField
open scoped NumberField.LiesOver

set_option linter.style.haveILetI false

noncomputable section

/-- Each conjugate image at the rational infinite place is the image of
the corresponding completion restriction for a suitable place upstairs. -/
private theorem infinitePlace_compatible_embedding
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (v : InfinitePlace ℚ) (s : Field.absoluteGaloisGroup ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra v.Completion).toSMul] :
    ∃ (w : InfinitePlace K) (i : w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion),
      ∀ x : K, algebraMap (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion) (s.toAlgHom x.val) =
        i (algebraMap K w.Completion x) := by
  let B := v.Completion
  have hv : v.IsReal := (Subsingleton.elim Rat.infinitePlace v) ▸ Rat.isReal_infinitePlace
  let f := Completion.extensionEmbedding v
  letI : Algebra B ℂ := f.toAlgebra
  haveI : IsScalarTower ℚ B ℂ := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : Algebra B ℝ := (Completion.extensionEmbeddingOfIsReal hv).toAlgebra
  haveI : IsScalarTower B ℝ ℂ := .of_algebraMap_eq
    fun b => (Completion.extensionEmbeddingOfIsReal_apply hv b).symm
  haveI : Algebra.IsAlgebraic B ℝ := ⟨fun x => by
    obtain ⟨b, rfl⟩ := Completion.surjective_extensionEmbeddingOfIsReal hv x
    exact isAlgebraic_algebraMap (R := B) (A := ℝ) b⟩
  haveI : Algebra.IsAlgebraic B ℂ := Algebra.IsAlgebraic.trans B ℝ ℂ
  haveI : IsAlgClosure B ℂ := ⟨inferInstance, inferInstance⟩
  let q := IsAlgClosure.equiv B ℂ (AlgebraicClosure B)
  let e := IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
  let t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := s
  let j : K →+* ℂ := ((q.symm.restrictScalars ℚ).toAlgHom.comp
    (e.comp (t.toAlgHom.comp K.val))).toRingHom
  let w := InfinitePlace.mk j
  obtain ⟨i, hi, hic⟩ := exists_compatible_extension v j
  let iB : w.Completion →ₐ[B] ℂ := { i with commutes' := hic }
  let k := q.toAlgHom.comp iB
  letI : Algebra w.Completion (AlgebraicClosure B) := k.toAlgebra
  haveI : IsScalarTower B w.Completion (AlgebraicClosure B) :=
    .of_algebraMap_eq fun b => (k.commutes b).symm
  have hmatch (x : K) :
      e (t x.val) = k (algebraMap K w.Completion x) := by
    change e (t x.val) = q (i (algebraMap K w.Completion x))
    rw [hi]
    exact (q.apply_symm_apply _).symm
  exact ⟨w, k, hmatch⟩

/-- Each conjugate image at the rational infinite place is the image of
the corresponding completion restriction for a suitable place upstairs. -/
theorem infinitePlace_realizes_conjugate
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (v : InfinitePlace ℚ) (s : Field.absoluteGaloisGroup ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra v.Completion).toSMul] :
    ∃ (w : InfinitePlace K)
      (r : Field.absoluteGaloisGroup w.Completion →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup |
        ∃ d : Field.absoluteGaloisGroup v.Completion,
          h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra ℚ v.Completion d * s} := by
  obtain ⟨w, k, hmatch⟩ := infinitePlace_compatible_embedding K v s
  let B := v.Completion
  let t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := s
  let e := IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
  letI : Algebra w.Completion (AlgebraicClosure B) := k.toAlgebra
  haveI : IsScalarTower B w.Completion (AlgebraicClosure B) :=
    .of_algebraMap_eq fun b => (k.commutes b).symm
  have compat : (e ∘ t) '' (K : Set (AlgebraicClosure ℚ)) =
      (IsScalarTower.toAlgHom B w.Completion (AlgebraicClosure B)) ''
        Set.range (algebraMap K w.Completion) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨algebraMap K w.Completion (⟨x, hx⟩ : K), Set.mem_range_self (⟨x, hx⟩ : K),
        (hmatch ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.val, x.property, hmatch x⟩
  haveI : FiniteDimensional B w.Completion := finite_at_infinitePlace v w
  have hc : CompleteSpace B := inferInstance
  letI := ratCompletionNorm v
  haveI : CompleteSpace B := hc
  exact ⟨w, H2CompletionGalois.exists_absolute_completionMap K s
    (denseRange_algebraMap w) compat⟩

#print axioms infinitePlace_realizes_conjugate

/-- Each conjugate image at the rational infinite place is the image of
the corresponding completion restriction for a suitable place upstairs. -/
theorem infinitePlace_realizes_canonical_conjugate
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (v : InfinitePlace ℚ) (s : Field.absoluteGaloisGroup ℚ)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra v.Completion).toSMul] :
    ∃ (w : InfinitePlace K) (u : K.fixingSubgroup),
      Set.range (H2CanonicalRestriction.placeMap K α (C := w.Completion)) =
        {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup v.Completion,
          (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ v.Completion d * s} := by
  obtain ⟨w, k, hmatch⟩ := infinitePlace_compatible_embedding K v s
  let B := v.Completion
  letI : Algebra w.Completion (AlgebraicClosure B) := k.toAlgebra
  haveI : IsScalarTower B w.Completion (AlgebraicClosure B) :=
    .of_algebraMap_eq fun b => (k.commutes b).symm
  haveI : FiniteDimensional B w.Completion := finite_at_infinitePlace v w
  have hc : CompleteSpace B := inferInstance
  letI := ratCompletionNorm v
  haveI : CompleteSpace B := hc
  obtain ⟨u, hu⟩ := H2CanonicalRestriction.canonical_place_image K α s
    (denseRange_algebraMap w) hmatch
  exact ⟨w, u, hu⟩

#print axioms infinitePlace_realizes_canonical_conjugate

/-- Every upper infinite place has a local restriction image of the
conjugate-pullback form. -/
theorem infinitePlace_image_of_place
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : InfinitePlace ℚ) (w : InfinitePlace K)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra v.Completion).toSMul] :
    ∃ (s : Field.absoluteGaloisGroup ℚ)
      (r : Field.absoluteGaloisGroup w.Completion →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup |
        ∃ d : Field.absoluteGaloisGroup v.Completion,
          h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra ℚ v.Completion d * s} := by
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  haveI : FiniteDimensional v.Completion w.Completion := finite_at_infinitePlace v w
  have hc : CompleteSpace v.Completion := inferInstance
  letI := ratCompletionNorm v
  haveI : CompleteSpace v.Completion := hc
  exact H2CompletionGalois.exists_conjugate_completionMap (F := ℚ)
    (B := v.Completion) (C := w.Completion) K (hNormal := hn) (denseRange_algebraMap w)

#print axioms infinitePlace_image_of_place


theorem infinitePlace_canonical_image_of_place
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : InfinitePlace ℚ) (w : InfinitePlace K)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)
    [aLower : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)]
    [hLower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure v.Completion)
      (AlgebraicClosure.instAlgebra ℚ).toSMul aLower.toSMul
      (AlgebraicClosure.instAlgebra v.Completion).toSMul] :
    ∃ (s : Field.absoluteGaloisGroup ℚ) (u : K.fixingSubgroup),
      Set.range (H2CanonicalRestriction.placeMap K α (C := w.Completion)) =
        {j : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup v.Completion,
          (u * j * u⁻¹).val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ v.Completion d * s} := by
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  haveI : FiniteDimensional v.Completion w.Completion := finite_at_infinitePlace v w
  have hc : CompleteSpace v.Completion := inferInstance
  letI := ratCompletionNorm v
  haveI : CompleteSpace v.Completion := hc
  exact H2CanonicalRestriction.exists_canonical_place_image (F := ℚ)
    (B := v.Completion) (C := w.Completion) K (hN := hn) α (denseRange_algebraMap w)

#print axioms infinitePlace_canonical_image_of_place

end

end H2InfiniteCompletion
