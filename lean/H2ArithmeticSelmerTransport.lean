import H2UpperCompletionPlaces
import H2UpperSelmer

/-! Compare the arithmetic Selmer kernel with the same kernel in the
fixed rational algebraic closure. -/
namespace H2ArithmeticSelmerTransport

open CategoryTheory ContinuousCohomology NumberField
open H2KummerCocycle H2KummerRepresentation H2QuadraticRestriction
open H2UpperCompletionPlaces H2UpperPointComparison H2CocycleTransport

noncomputable section

set_option maxHeartbeats 1500000

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

/-- Transport the upper absolute Galois restriction to the fixing subgroup. -/
def transportedMap (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) (w : Place K) :
    Field.absoluteGaloisGroup (localField K w) →ₜ* K.fixingSubgroup :=
  { __ := (H2UpperGaloisTopology.mulEquiv K α).toMonoidHom.comp
      (upperAbsMap K w).toMonoidHom
    continuous_toFun := (H2UpperGaloisTopology.continuous_mulEquiv K α).comp
      (upperAbsMap K w).continuous }

/-- The arithmetic Selmer kernel transported to the fixed-closure model. -/
def arithmeticKernelEquiv (E : WeierstrassCurve.Affine ℚ)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) :
    Selmer K E ≃ₗ[ℤ] H2UpperSelmer.CompletionSelmer
      (H2RationalKummer.inclusion E) K.fixingSubgroup (transportedMap K α) := by
  let H := K.fixingSubgroup
  let e := torsionChange E K α
  let a := pointChange E K α
  let zr := restrictedOrbits H E.galoisRepresentation (H2RationalKummer.point_orbits E)
  let xr := restrictedOrbits H (rationalTwoTorsion E) (H2RationalKummer.torsion_orbits E)
  let p := localKernelEquiv e a (standardInclusion E K)
    ((TopRep.resFunctor H.subtype).map (H2RationalKummer.inclusion E))
    (H2UpperCompletionPlaces.upperAbsMap K) (transportedMap K α) (fun _ _ => rfl) (fun _ _ => rfl)
    (change_inclusion E K α)
    (continuousOrbits_from_change e xr) xr (continuousOrbits_from_change a zr) zr
  exact p

#print axioms arithmeticKernelEquiv

end

end H2ArithmeticSelmerTransport
