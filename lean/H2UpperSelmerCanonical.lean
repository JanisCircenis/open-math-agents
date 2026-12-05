import H2UpperSelmer
import H2QuadraticRationalSelmer
import H2FiniteCompletionCoverage
import H2InfiniteCompletionCoverage
import H2UpperGaloisTopology
import H2ArithmeticSelmerTransport

/-! Put the canonical finite and infinite place maps in the quadratic
Selmer comparison. -/
namespace H2UpperSelmerCanonical

open H2KummerCocycle H2KummerRepresentation H2QuadraticRationalSelmer
open H2CanonicalRestriction H2QuadraticLocal NumberField IsDedekindDomain
open H2UpperCompletionPlaces
open scoped Valued

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

abbrev upperMap := H2ArithmeticSelmerTransport.transportedMap

def finiteBelow (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨w.asIdeal.under (𝓞 ℚ), w.isPrime.comap _, Ideal.under_ne_bot (𝓞 ℚ) w.ne_bot⟩

instance finiteBelow_liesOver (w : HeightOneSpectrum (𝓞 K)) :
    w.asIdeal.LiesOver (finiteBelow K w).asIdeal :=
  (Ideal.liesOver_iff _ _).2 rfl

theorem finiteBelow_eq (w : HeightOneSpectrum (𝓞 K)) (v : HeightOneSpectrum (𝓞 ℚ))
    (h : w.asIdeal.LiesOver v.asIdeal) : finiteBelow K w = v := by
  apply HeightOneSpectrum.ext
  exact ((Ideal.liesOver_iff _ _).1 h).symm

def below : Place K → PlaceQ
  | .inl _ => .inl Rat.infinitePlace
  | .inr w => .inr (finiteBelow K w)

private abbrev lower (v : PlaceQ) := (localMap v : LocalGroup v →* GQ)
private abbrev upper (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) (w : Place K) :=
  (upperMap K α w : Field.absoluteGaloisGroup (localField K w) →* K.fixingSubgroup)

private theorem canonical_toPlace (hK : Module.finrank ℚ K = 2)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) (v : PlaceQ) (s : GQ) :
    ∃ (w : {w : Place K // below K w = v}) (u : K.fixingSubgroup),
      Set.range (upper K α w.val) =
        {j : K.fixingSubgroup | u * j * u⁻¹ ∈ conjugateImage K.fixingSubgroup (lower v) s} := by
  cases v with
  | inl v =>
    let B := v.Completion
    let e := chosenAlgebraEmbedding ℚ B
    letI a : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure B) := e.toAlgebra
    letI : SMul ℚ (AlgebraicClosure ℚ) := (AlgebraicClosure.instAlgebra ℚ).toSMul
    letI : SMul ℚ (AlgebraicClosure B) := (AlgebraicClosure.instAlgebra B).toSMul
    let hTower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
        (AlgebraicClosure.instAlgebra ℚ).toSMul a.toSMul (AlgebraicClosure.instAlgebra B).toSMul :=
      .of_algebraMap_eq fun x => (e.commutes x).symm
    obtain ⟨w, u, hu⟩ := @H2InfiniteCompletion.infinitePlace_realizes_canonical_conjugate K _ v s α a hTower
    have eq := lowerMap_eq_canonical ℚ B
    change Field.absoluteGaloisGroup.mapOfAlgebra ℚ B =
      Field.absoluteGaloisGroup.map (algebraMap ℚ B) at eq
    rw [eq] at hu
    exact ⟨⟨.inl w, congrArg Sum.inl (Subsingleton.elim Rat.infinitePlace v)⟩, u, hu⟩
  | inr v =>
    let B := v.adicCompletion ℚ
    let e := chosenAlgebraEmbedding ℚ B
    letI a : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure B) := e.toAlgebra
    letI : SMul ℚ (AlgebraicClosure ℚ) := (AlgebraicClosure.instAlgebra ℚ).toSMul
    letI : SMul ℚ (AlgebraicClosure B) := (AlgebraicClosure.instAlgebra B).toSMul
    let hTower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
        (AlgebraicClosure.instAlgebra ℚ).toSMul a.toSMul (AlgebraicClosure.instAlgebra B).toSMul :=
      .of_algebraMap_eq fun x => (e.commutes x).symm
    obtain ⟨w, hw, u, hu⟩ := @H2FiniteCompletion.finitePlace_realizes_canonical_conjugate K _ hK v s α a hTower
    have eq := lowerMap_eq_canonical ℚ B
    change Field.absoluteGaloisGroup.mapOfAlgebra ℚ B =
      Field.absoluteGaloisGroup.map (algebraMap ℚ B) at eq
    rw [eq] at hu
    exact ⟨⟨.inr w, congrArg Sum.inr (finiteBelow_eq K w v hw)⟩, u, hu⟩

private theorem canonical_fromPlace (hK : Module.finrank ℚ K = 2)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) (w : Place K) :
    ∃ (s : GQ) (u : K.fixingSubgroup), Set.range (upper K α w) =
      {j : K.fixingSubgroup | u * j * u⁻¹ ∈ conjugateImage K.fixingSubgroup (lower (below K w)) s} := by
  cases w with
  | inl w =>
    let v := Rat.infinitePlace
    let B := v.Completion
    let e := chosenAlgebraEmbedding ℚ B
    letI a : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure B) := e.toAlgebra
    letI : SMul ℚ (AlgebraicClosure ℚ) := (AlgebraicClosure.instAlgebra ℚ).toSMul
    letI : SMul ℚ (AlgebraicClosure B) := (AlgebraicClosure.instAlgebra B).toSMul
    let hTower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
        (AlgebraicClosure.instAlgebra ℚ).toSMul a.toSMul (AlgebraicClosure.instAlgebra B).toSMul :=
      .of_algebraMap_eq fun x => (e.commutes x).symm
    obtain ⟨s, u, hu⟩ := @H2InfiniteCompletion.infinitePlace_canonical_image_of_place K _ hK v w α a hTower
    have eq := lowerMap_eq_canonical ℚ B
    change Field.absoluteGaloisGroup.mapOfAlgebra ℚ B =
      Field.absoluteGaloisGroup.map (algebraMap ℚ B) at eq
    rw [eq] at hu
    exact ⟨s, u, hu⟩
  | inr w =>
    let v := finiteBelow K w
    let B := v.adicCompletion ℚ
    let e := chosenAlgebraEmbedding ℚ B
    letI a : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure B) := e.toAlgebra
    letI : SMul ℚ (AlgebraicClosure ℚ) := (AlgebraicClosure.instAlgebra ℚ).toSMul
    letI : SMul ℚ (AlgebraicClosure B) := (AlgebraicClosure.instAlgebra B).toSMul
    let hTower : @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure B)
        (AlgebraicClosure.instAlgebra ℚ).toSMul a.toSMul (AlgebraicClosure.instAlgebra B).toSMul :=
      .of_algebraMap_eq fun x => (e.commutes x).symm
    obtain ⟨s, u, hu⟩ := @H2FiniteCompletion.finitePlace_canonical_image_of_liesOver K _ hK v w α _ a hTower
    have eq := lowerMap_eq_canonical ℚ B
    change Field.absoluteGaloisGroup.mapOfAlgebra ℚ B =
      Field.absoluteGaloisGroup.map (algebraMap ℚ B) at eq
    rw [eq] at hu
    exact ⟨s, u, hu⟩

/-- All of the pullback tests are exactly the tests at the canonical upper
completion maps. -/
theorem local_tests_iff_canonical (hK : Module.finrank ℚ K = 2)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ)
    (Y : TopRep ℤ GQ) (c : Cocycles (TopRep.res K.fixingSubgroup.subtype Y)) :
    (∀ v, LocalAbove Y K.fixingSubgroup (lower v) c) ↔
      ∀ w, Local (TopRep.res K.fixingSubgroup.subtype Y) (upper K α w) c :=
  H2UpperSelmer.local_tests_iff K.fixingSubgroup (upper K α) lower (below K)
    (canonical_toPlace K hK α) (canonical_fromPlace K hK α) c

/-- Identify the upper pullback Selmer group with the continuous cohomology
kernel at the canonical upper place maps in the fixed-closure model. -/
def canonicalSelmerEquiv (E : WeierstrassCurve.Affine ℚ) (hK : Module.finrank ℚ K = 2)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) :
    H2UpperSelmer.CompletionSelmer (H2RationalKummer.inclusion E) K.fixingSubgroup
      (upperMap K α) ≃ₗ[ℤ] Extension E K := by
  exact @H2UpperSelmer.completionSelmerEquiv GQ _ _
    (Field.instIsTopologicalGroupAbsoluteGaloisGroup ℚ)
    _ _ (H2RationalKummer.inclusion E) _ _ _ _
    lower K.fixingSubgroup _ _ _ _ (upperMap K α)
    (H2RationalKummer.torsion_orbits E) (H2RationalKummer.point_orbits E)
    (local_tests_iff_canonical K hK α E.galoisRepresentation)

#print axioms local_tests_iff_canonical
#print axioms canonicalSelmerEquiv

end

end H2UpperSelmerCanonical
