import FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup

/-! Local Galois restriction in a common algebraic closure. -/
namespace H2CompletionGalois

open IntermediateField

noncomputable section

variable {F A B M : Type*} [Field F] [Field A] [Field B] [Field M]
  [Algebra F A] [Algebra F M] [Algebra B M]
  (e : A →ₐ[F] M) (φ : (M ≃ₐ[B] M) →* (A ≃ₐ[F] A))
  (hcomm : ∀ (g : M ≃ₐ[B] M) x, e (φ g x) = g (e x))
  (K : IntermediateField F A) (s : A ≃ₐ[F] A)

/-- The upper local field inside a common closure, for the embedding of
the global field associated with the chosen conjugate. -/
def localCompositum : IntermediateField B M :=
  adjoin B ((e ∘ s) '' (K : Set A))

include hcomm

private theorem comap_fixingSubgroup :
    (localCompositum (B := B) e K s).fixingSubgroup =
      K.fixingSubgroup.comap
        ((MulAut.conj s⁻¹).toMonoidHom.comp φ) := by
  ext g
  change g ∈ (localCompositum (B := B) e K s).fixingSubgroup ↔ s⁻¹ * φ g * s ∈ K.fixingSubgroup
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le]
  change adjoin B ((e ∘ s) '' (K : Set A)) ≤
      IntermediateField.fixedField (Subgroup.zpowers g) ↔ _
  rw [adjoin_le_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    have hgx : g (e (s x)) = e (s x) :=
      hg ⟨x, hx, rfl⟩ ⟨g, Subgroup.mem_zpowers g⟩
    have he : φ g (s x) = s x := e.injective ((hcomm g (s x)).trans hgx)
    change s.symm (φ g (s x)) = x
    rw [he, s.symm_apply_apply]
  · intro hg z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have he := hg x hx
    change s.symm (φ g (s x)) = x at he
    have hgx : g (e (s x)) = e (s x) := by
      rw [← hcomm, show φ g (s x) = s x by
        simpa only [s.apply_symm_apply] using congrArg s he]
    change e (s x) ∈ (IntermediateField.fixedField (Subgroup.zpowers g) : Set M)
    have hle : Subgroup.zpowers g ≤ _root_.fixingSubgroup (M ≃ₐ[B] M) {e (s x)} :=
      Subgroup.zpowers_le.2 (by simpa only [_root_.mem_fixingSubgroup_iff,
        Set.mem_singleton_iff, forall_eq] using
        (show g • e (s x) = e (s x) from hgx))
    exact fun h => (_root_.mem_fixingSubgroup_iff _).1 (hle h.property) _ rfl

/-- With compatible embeddings, the restriction map from the upper local
Galois group takes values in the fixing subgroup of the global field. -/
def upperMap : (M ≃ₐ[localCompositum (B := B) e K s] M) →* K.fixingSubgroup :=
  (((MulAut.conj s⁻¹).toMonoidHom.comp φ).comp
      ((localCompositum (B := B) e K s).fixingSubgroup.subtype.comp
        (localCompositum (B := B) e K s).fixingSubgroupEquiv.symm.toMonoidHom)).codRestrict
    K.fixingSubgroup fun g => by
      let g' := (localCompositum (B := B) e K s).fixingSubgroupEquiv.symm g
      exact (congrArg (fun S : Subgroup (M ≃ₐ[B] M) => g'.val ∈ S)
        (comap_fixingSubgroup e φ hcomm K s)).mp g'.property

/-- A common closure identifies the upper local restriction image with
the pullback of the conjugate of the lower local restriction image. -/
theorem range_upperMap :
    Set.range (upperMap e φ hcomm K s) =
      {h : K.fixingSubgroup | ∃ d : M ≃ₐ[B] M, h.val = s⁻¹ * φ d * s} := by
  apply Set.ext
  intro h
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨((localCompositum (B := B) e K s).fixingSubgroupEquiv.symm g).val, rfl⟩
  · rintro ⟨g, hg⟩
    have hm : g ∈ (localCompositum (B := B) e K s).fixingSubgroup := by
      rw [comap_fixingSubgroup e φ hcomm K s]
      change s⁻¹ * φ g * s ∈ K.fixingSubgroup
      rw [← hg]
      exact h.property
    refine ⟨(localCompositum (B := B) e K s).fixingSubgroupEquiv ⟨g, hm⟩, Subtype.ext ?_⟩
    change (((MulAut.conj s⁻¹).toMonoidHom.comp φ)
      (((localCompositum (B := B) e K s).fixingSubgroupEquiv.symm
        ((localCompositum (B := B) e K s).fixingSubgroupEquiv ⟨g, hm⟩)).val)) = _
    rw [MulEquiv.symm_apply_apply]
    exact hg.symm

#print axioms range_upperMap

end

end H2CompletionGalois
