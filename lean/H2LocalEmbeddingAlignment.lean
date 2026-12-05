import FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup

/-! A global automorphism aligns the two embeddings of the normal
global field into a common local algebraic closure. -/
namespace H2CompletionGalois

noncomputable section

open IntermediateField

variable {F A M : Type*} [Field F] [Field A] [Field M]
  [Algebra F A] [Algebra F M] [Algebra A M] [IsScalarTower F A M] [Normal F A]

/-- Every embedding of the normal global subfield into the local common
closure is the restriction of a conjugate of the chosen global embedding. -/
theorem exists_align_embedding (K : IntermediateField F A) [Normal F K]
    (j : K →ₐ[F] M) :
    ∃ s : A ≃ₐ[F] A, ∀ x : K, algebraMap A M (s x.val) = j x := by
  let a : K ≃ₐ[F] K := j.restrictNormal' K
  have ha (x : K) : algebraMap K M (a x) = j x := by
    simp [a, AlgHom.restrictNormal']
  let s := a.liftNormal A
  refine ⟨s, fun x => ?_⟩
  have hx : (a x).val = s x.val := (a.liftNormal_commutes A x).symm
  calc
    algebraMap A M (s x.val) = algebraMap A M (a x).val := congrArg (algebraMap A M) hx.symm
    _ = algebraMap K M (a x) := (IsScalarTower.algebraMap_apply K A M (a x)).symm
    _ = j x := ha x

/-- The matched embeddings have the same image as sets. -/
theorem exists_align_embedding_image (K : IntermediateField F A) [Normal F K]
    (j : K →ₐ[F] M) :
    ∃ s : A ≃ₐ[F] A,
      ((IsScalarTower.toAlgHom F A M) ∘ s) '' (K : Set A) = Set.range j := by
  obtain ⟨s, hs⟩ := exists_align_embedding K j
  refine ⟨s, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (hs ⟨x, hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, hs x⟩

#print axioms exists_align_embedding_image

end

end H2CompletionGalois
