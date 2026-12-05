import H2CompletionGalois
import H2CompletionGeneration

/-! Compare the restriction image of a compatible completion with the
conjugate pullback, using its dense global field. -/
namespace H2CompletionGalois

open IntermediateField

noncomputable section

variable {F A B C M : Type*} [Field F] [Field A] [NontriviallyNormedField B] [CompleteSpace B]
  [Field C] [TopologicalSpace C] [IsTopologicalAddGroup C] [T2Space C]
  [Algebra B C] [ContinuousSMul B C] [FiniteDimensional B C]
  [Field M] [Algebra F A] [Algebra F M] [Algebra B M] [Algebra C M] [IsScalarTower B C M]
  (e : A →ₐ[F] M) (φ : (M ≃ₐ[B] M) →* (A ≃ₐ[F] A))
  (hcomm : ∀ (g : M ≃ₐ[B] M) x, e (φ g x) = g (e x))
  (K : IntermediateField F A) (s : A ≃ₐ[F] A) [Algebra K C]
  (dense : DenseRange (algebraMap K C))
  (compatible : (e ∘ s) '' (K : Set A) =
      (IsScalarTower.toAlgHom B C M) '' Set.range (algebraMap K C))

include dense compatible in
private theorem compositum_eq :
    localCompositum (B := B) e K s =
      (⊤ : IntermediateField B C).map (IsScalarTower.toAlgHom B C M) := by
  rw [localCompositum, compatible]
  exact H2CompletionGeneration.adjoin_image_eq_range_of_dense _ dense

include dense compatible

private def completionToFixingSubgroup :
    (M ≃ₐ[C] M) →* (localCompositum (B := B) e K s).fixingSubgroup :=
  (AlgEquiv.restrictScalarsHom B).codRestrict _ fun g => by
    rw [compositum_eq e K s dense compatible, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, _, rfl⟩
    exact g.commutes x

private theorem completionToFixingSubgroup_surjective :
    Function.Surjective (completionToFixingSubgroup e K s dense compatible) := by
  intro g
  let g' : M ≃ₐ[C] M := { g.val.toRingEquiv with
    commutes' := fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.property _
      (show algebraMap C M x ∈ localCompositum (B := B) e K s by
        rw [compositum_eq e K s dense compatible]
        exact ⟨x, trivial, rfl⟩) }
  exact ⟨g', Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩

include hcomm in
/-- If the completion embedding is compatible with the indicated global
embedding, then its actual restriction image in the common closure is the
conjugate pullback image. -/
theorem exists_completionMap_of_dense :
    ∃ r : (M ≃ₐ[C] M) →* K.fixingSubgroup,
      Set.range r = {h : K.fixingSubgroup | ∃ d : M ≃ₐ[B] M, h.val = s⁻¹ * φ d * s} ∧
        ∀ g, (r g).val = s⁻¹ * φ (g.restrictScalars B) * s := by
  let J := localCompositum (B := B) e K s
  let p := completionToFixingSubgroup e K s dense compatible
  let r := upperMap e φ hcomm K s
  refine ⟨r.comp (J.fixingSubgroupEquiv.toMonoidHom.comp p), ?_, fun g => ?_⟩
  · rw [← range_upperMap e φ hcomm K s]
    have hs := J.fixingSubgroupEquiv.surjective.comp
      (completionToFixingSubgroup_surjective e K s dense compatible)
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨J.fixingSubgroupEquiv (p x), rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, congrArg r hx⟩
  · change ((MulAut.conj s⁻¹).toMonoidHom.comp φ)
      ((J.fixingSubgroupEquiv.symm (J.fixingSubgroupEquiv (p g))).val) = _
    rw [MulEquiv.symm_apply_apply]
    rfl

#print axioms exists_completionMap_of_dense

end

end H2CompletionGalois
