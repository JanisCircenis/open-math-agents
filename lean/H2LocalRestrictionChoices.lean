import FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup

/-! Changing the global closure embedding changes the restriction map
by inner conjugation. -/
namespace H2CompletionGalois

noncomputable section

open IntermediateField

variable {F A B M : Type*} [Field F] [Field A] [Field B] [Field M]
  [Algebra F A] [Algebra F M] [Algebra B M] [Normal F A]

/-- If the closure embeddings agree on the global field, the two
restriction maps are conjugate by an element fixing that field. -/
theorem restriction_choices_conjugate
    (K : IntermediateField F A) (e e' : A →ₐ[F] M)
    (agree : ∀ x : K, e x.val = e' x.val)
    (φ φ' : (M ≃ₐ[B] M) →* (A ≃ₐ[F] A))
    (hφ : ∀ (g : M ≃ₐ[B] M) x, e (φ g x) = g (e x))
    (hφ' : ∀ (g : M ≃ₐ[B] M) x, e' (φ' g x) = g (e' x)) :
    ∃ u : K.fixingSubgroup, ∀ g, φ' g = u.val⁻¹ * φ g * u.val := by
  let : Algebra A M := e.toAlgebra
  have : IsScalarTower F A M := .of_algebraMap_eq fun x => (e.commutes x).symm
  let s : A ≃ₐ[F] A := e'.restrictNormal' A
  have hs (x : A) : e (s x) = e' x := by
    exact e'.restrictNormal_commutes A x
  have hK : s ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2
    fun x hx => e.injective ((hs x).trans (agree ⟨x, hx⟩).symm)
  refine ⟨⟨s, hK⟩, fun g => AlgEquiv.ext fun x => ?_⟩
  apply s.injective
  change s (φ' g x) = s (s.symm (φ g (s x)))
  rw [s.apply_symm_apply]
  apply e.injective
  change e (s (φ' g x)) = e (φ g (s x))
  rw [hs, hφ', hφ, hs]

#print axioms restriction_choices_conjugate

end

end H2CompletionGalois
