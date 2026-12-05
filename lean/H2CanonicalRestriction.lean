import H2LocalRestrictionCompatibility

/-! Compare an absolute Galois restriction in a common closure with the
choice of closure embedding in Formal Conjectures. -/
namespace H2CanonicalRestriction

open H2CompletionGalois

noncomputable section

variable {K C : Type*} [Field K] [Field C]

/-- The embedding chosen inside the library's absolute Galois restriction. -/
def chosenEmbedding (f : K →+* C) : AlgebraicClosure K →+* AlgebraicClosure C :=
  letI : Algebra K C := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure C).toRingHom

theorem chosenEmbedding_commutes (f : K →+* C) (x : K) :
    chosenEmbedding f (algebraMap K (AlgebraicClosure K) x) =
      algebraMap C (AlgebraicClosure C) (f x) := by
  letI : Algebra K C := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure C).commutes x

theorem chosenEmbedding_restrict (f : K →+* C) (g : Field.absoluteGaloisGroup C)
    (x : AlgebraicClosure K) :
    chosenEmbedding f ((Field.absoluteGaloisGroup.map f g).toAlgHom x) =
      g.toAlgHom (chosenEmbedding f x) := by
  letI : Algebra K C := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure C := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure C) := e.toAlgebra
  exact mapOfAlgebra_commutes g x

section Comparison

variable {A M : Type*} [Field A] [Field M] [Algebra K A] [Normal K A]
  [Algebra K C] [Algebra K M] [Algebra C M] [IsScalarTower K C M]
  (α : AlgebraicClosure K ≃ₐ[K] A) (β : AlgebraicClosure C ≃ₐ[C] M)
  (e : A →ₐ[K] M)

private def transportedEmbedding : A →ₐ[K] M where
  __ := β.toRingEquiv.toRingHom.comp
    ((chosenEmbedding (algebraMap K C)).comp α.symm.toRingEquiv.toRingHom)
  commutes' x := by
    change β (chosenEmbedding (algebraMap K C) (α.symm (algebraMap K A x))) = _
    rw [α.symm.commutes, chosenEmbedding_commutes, β.commutes,
      IsScalarTower.algebraMap_apply K C M]

private def transportedRestriction : Field.absoluteGaloisGroup C →* (A ≃ₐ[K] A) :=
  α.autCongr.toMonoidHom.comp
    (Field.absoluteGaloisGroup.map (algebraMap K C)).toMonoidHom

private theorem transportedEmbedding_commutes (g : Field.absoluteGaloisGroup C) (x : A) :
    transportedEmbedding α β (transportedRestriction α g x) =
      β (g.toAlgHom (β.symm (transportedEmbedding α β x))) := by
  change β (chosenEmbedding (algebraMap K C)
      (α.symm (α ((Field.absoluteGaloisGroup.map (algebraMap K C) g).toAlgHom (α.symm x))))) =
    β (g.toAlgHom (β.symm (β (chosenEmbedding (algebraMap K C) (α.symm x)))))
  rw [α.symm_apply_apply, β.symm_apply_apply, chosenEmbedding_restrict]

/-- If the completion restriction is built in a common closure using an
embedding over the upper global field, it agrees with the existing restriction
up to a single inner conjugation on the upper global Galois group. -/
theorem restriction_conjugate_to_canonical
    (r : Field.absoluteGaloisGroup C →* (A ≃ₐ[K] A))
    (hr : ∀ (g : Field.absoluteGaloisGroup C) x,
      e (r g x) = β (g.toAlgHom (β.symm (e x)))) :
    ∃ u : A ≃ₐ[K] A, ∀ g,
      transportedRestriction α g = u⁻¹ * r g * u := by
  let e' := transportedEmbedding α β
  letI : Algebra A M := e.toAlgebra
  haveI : IsScalarTower K A M := .of_algebraMap_eq fun x => (e.commutes x).symm
  let u := e'.restrictNormal' A
  have hu (x : A) : e (u x) = e' x := e'.restrictNormal_commutes A x
  refine ⟨u, fun g => AlgEquiv.ext fun x => ?_⟩
  apply u.injective
  change u (transportedRestriction α g x) = u (u.symm (r g (u x)))
  rw [u.apply_symm_apply]
  apply e.injective
  change e (u (transportedRestriction α g x)) = e (r g (u x))
  rw [hu, hr, hu]
  exact transportedEmbedding_commutes α β g x

#print axioms restriction_conjugate_to_canonical

end Comparison

end

end H2CanonicalRestriction
