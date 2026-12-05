import H2LocalRestrictionCompatibility
import H2LocalEmbeddingAlignment

/-! A completion tower of the normal global field gives a conjugate
pullback image. -/
namespace H2CompletionGalois

open IntermediateField

noncomputable section

variable {F B C : Type*} [Field F] [NontriviallyNormedField B] [CompleteSpace B]
  [Field C] [TopologicalSpace C] [IsTopologicalAddGroup C] [T2Space C]
  [Algebra B C] [ContinuousSMul B C] [FiniteDimensional B C]
  [Algebra F B] [Algebra F C] [IsScalarTower F B C]
  [Algebra (AlgebraicClosure F) (AlgebraicClosure B)]
  [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure B)]

/-- For a compatible tower of completions use the dense upper field and
choose a conjugate of the global embedding so the completion restriction
image is exactly the corresponding pullback. -/
theorem exists_conjugate_completionMap
    (K : IntermediateField F (AlgebraicClosure F)) [hNormal : Normal F K]
    [Algebra K C] [IsScalarTower F K C]
    (dense : DenseRange (algebraMap K C)) :
    ∃ (s : Field.absoluteGaloisGroup F) (r : Field.absoluteGaloisGroup C →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup B,
        h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra F B d * s} := by
  let i : C →ₐ[B] AlgebraicClosure B := IsAlgClosed.lift
  let : Algebra C (AlgebraicClosure B) := i.toAlgebra
  have : IsScalarTower B C (AlgebraicClosure B) := .of_algebraMap_eq fun b => (i.commutes b).symm
  let j : K →ₐ[F] AlgebraicClosure B := (i.restrictScalars F).comp (IsScalarTower.toAlgHom F K C)
  obtain ⟨s, hs⟩ := exists_align_embedding_image K j
  have hj : Set.range j =
      (IsScalarTower.toAlgHom B C (AlgebraicClosure B)) '' Set.range (algebraMap K C) := by
    change Set.range ((fun x : C => i x) ∘ (algebraMap K C : K → C)) =
      (fun x : C => i x) '' Set.range (algebraMap K C : K → C)
    exact Set.range_comp _ _
  obtain ⟨r, hr⟩ := exists_absolute_completionMap K s dense (hs.trans hj)
  exact ⟨s, r, hr⟩

#print axioms exists_conjugate_completionMap

section FinitePlace

open NumberField IsDedekindDomain

open scoped Valued in
/-- The comparison at an actual pair of finite completions, with their
compatible completion algebra and a fixed lower closure embedding. -/
theorem exists_conjugate_finitePlaceMap
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K))
    [Algebra (v.adicCompletion ℚ) (w.adicCompletion K)]
    [ContinuousSMul (v.adicCompletion ℚ) (w.adicCompletion K)]
    [IsScalarTower ℚ (v.adicCompletion ℚ) (w.adicCompletion K)]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))] :
    ∃ (s : Field.absoluteGaloisGroup ℚ)
      (r : Field.absoluteGaloisGroup (w.adicCompletion K) →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup |
        ∃ d : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ (v.adicCompletion ℚ) d * s} := by
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  exact exists_conjugate_completionMap (F := ℚ) (B := v.adicCompletion ℚ)
    (C := w.adicCompletion K) K (hNormal := hn) (w.denseRange_algebraMap K)

#print axioms exists_conjugate_finitePlaceMap

end FinitePlace

end

end H2CompletionGalois
