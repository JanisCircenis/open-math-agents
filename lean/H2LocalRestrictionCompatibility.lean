import H2CompatibleCompletionImage

/-! The lower restriction homomorphism in Formal Conjectures satisfies
the common-closure compatibility equation. -/
namespace H2CompletionGalois

noncomputable section

variable {F B : Type*} [Field F] [Field B]
  [Algebra F B] [Algebra (AlgebraicClosure F) (AlgebraicClosure B)]
  [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure B)]

theorem mapOfAlgebra_commutes (g : Field.absoluteGaloisGroup B) (x : AlgebraicClosure F) :
    algebraMap (AlgebraicClosure F) (AlgebraicClosure B)
      (show AlgebraicClosure F from
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from
          Field.absoluteGaloisGroup.mapOfAlgebra F B g) x) =
      (show AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B from g)
        (algebraMap (AlgebraicClosure F) (AlgebraicClosure B) x) := by
  exact ((show AlgebraicClosure B ≃ₐ[B] AlgebraicClosure B from g).restrictScalars F)
    |>.restrictNormal_commutes (AlgebraicClosure F) x

#print axioms mapOfAlgebra_commutes

section Absolute

open IntermediateField

variable {F₀ B₀ C : Type*} [Field F₀] [NontriviallyNormedField B₀] [CompleteSpace B₀]
  [Field C] [TopologicalSpace C] [IsTopologicalAddGroup C] [T2Space C]
  [Algebra B₀ C] [ContinuousSMul B₀ C] [FiniteDimensional B₀ C]
  [Algebra F₀ B₀] [Algebra (AlgebraicClosure F₀) (AlgebraicClosure B₀)]
  [IsScalarTower F₀ (AlgebraicClosure F₀) (AlgebraicClosure B₀)]
  [Algebra C (AlgebraicClosure B₀)] [IsScalarTower B₀ C (AlgebraicClosure B₀)]

/-- Use the standard absolute Galois group types for both completions.
The stated compatibility is the equality of the two images of the
global field inside the chosen lower algebraic closure. -/
theorem exists_absolute_completionMap
    (K : IntermediateField F₀ (AlgebraicClosure F₀)) (s : Field.absoluteGaloisGroup F₀)
    [Algebra K C] (dense : DenseRange (algebraMap K C))
    (compatible : ((IsScalarTower.toAlgHom F₀ (AlgebraicClosure F₀) (AlgebraicClosure B₀)) ∘
          (show AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀ from s)) ''
          (K : Set (AlgebraicClosure F₀)) =
      (IsScalarTower.toAlgHom B₀ C (AlgebraicClosure B₀)) '' Set.range (algebraMap K C)) :
    ∃ r : Field.absoluteGaloisGroup C →* K.fixingSubgroup,
      Set.range r = {h : K.fixingSubgroup | ∃ d : Field.absoluteGaloisGroup B₀,
        h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra F₀ B₀ d * s} := by
  let e := IsScalarTower.toAlgHom F₀ (AlgebraicClosure F₀) (AlgebraicClosure B₀)
  let φ : (AlgebraicClosure B₀ ≃ₐ[B₀] AlgebraicClosure B₀) →*
      (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀) :=
    (Field.absoluteGaloisGroup.mapOfAlgebra F₀ B₀).toMonoidHom
  obtain ⟨r, hr, _⟩ := exists_completionMap_of_dense e φ
    (mapOfAlgebra_commutes (F := F₀) (B := B₀)) K s dense compatible
  haveI : Algebra.IsAlgebraic C (AlgebraicClosure B₀) :=
    Algebra.IsAlgebraic.tower_top (K := B₀) C
  haveI : IsAlgClosure C (AlgebraicClosure B₀) :=
    ⟨inferInstance, inferInstance⟩
  let α := (IsAlgClosure.equiv C (AlgebraicClosure C) (AlgebraicClosure B₀)).autCongr
  refine ⟨r.comp α.toMonoidHom, ?_⟩
  have h : Set.range (r.comp α.toMonoidHom) = Set.range r := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨α x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := α.surjective y
      exact ⟨x, congrArg r hx⟩
  exact h.trans hr

#print axioms exists_absolute_completionMap

end Absolute

end

end H2CompletionGalois
