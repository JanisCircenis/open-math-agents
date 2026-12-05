import H2QuadraticCorestriction
import H2RationalKummer

/-! Quadratic restriction and transfer for the geometric 2-primary points over the rationals. -/
namespace H2QuadraticGalois

open H2KummerRepresentation H2KummerCocycle H2QuadraticRestriction H2QuadraticCorestriction

noncomputable abbrev subgroup (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Subgroup GQ :=
  K.fixingSubgroup

private theorem index_two (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : Module.finrank ℚ K = 2) : (subgroup K).index = 2 := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  exact K.finrank_eq_fixingSubgroup_index.symm.trans hK

/-- On continuous cohomology with coefficients in the actual 2-primary
torsion representation, quadratic restriction has a transfer whose
composite with restriction is multiplication by two. -/
theorem exists_corestriction (E : WeierstrassCurve.Affine ℚ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hK : Module.finrank ℚ K = 2) :
    let X := rationalTwoTorsion E
    let hX := H2RationalKummer.torsion_orbits E
    let H := subgroup K
    ∃ c : H1 (TopRep.res H.subtype X) (restrictedOrbits H X hX) →ₗ[ℤ] H1 X hX,
      ∀ x, c (restrictH1 H X hX x) = (2 : ℕ) • x := by
  let H := subgroup K
  let X := rationalTwoTorsion E
  let hX := H2RationalKummer.torsion_orbits E
  have hn : H.index = 2 := index_two K hK
  have hf : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by rw [hK]; decide)
  have ho : IsOpen (H : Set GQ) := K.fixingSubgroup_isOpen
  obtain ⟨t, ht, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp hn
  exact ⟨corestrictH1 H hn t ht X ho hX, corestrict_restrict H hn t ht X ho hX⟩

#print axioms exists_corestriction

end H2QuadraticGalois

