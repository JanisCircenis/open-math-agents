import H2GlobalKummer
import H2KummerSaturation
import H2KummerLocalization
import H2KummerDyadic

/-! The global Kummer boundary with the usual Mordell–Weil tensor term. -/
namespace H2KummerTensor

open scoped TensorProduct
open H2GlobalKummer H2KummerLocalization H2KummerRepresentation
open H2KummerCocycle H2KummerExact H2KummerSaturation
open H2RationalKummer H2KummerFixedPoints H2DualKummerAlgebra

attribute [local instance] dyadicAddCommMonoid dyadicIntModule dyadicQuotientModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (E : WeierstrassCurve.Affine ℚ)

private noncomputable abbrev saturation := Preimage (inclusion E) (point_orbits E)

private noncomputable def points : E.Point →ₗ[ℤ] saturation E :=
  (rationalInclusion E).toIntLinearMap.codRestrict _ (fun x =>
    (mem_preimage_iff E _).2 ⟨0, x, by simp⟩)

private theorem points_injective : Function.Injective (points E) :=
  fun _ _ h => rationalInclusion_injective E (congrArg Subtype.val h)

private theorem powers_rational (a : saturation E) :
    ∃ (n : ℕ) (x : E.Point), (2 : ℕ) ^ n • a = points E x := by
  obtain ⟨n, x, hx⟩ := (mem_preimage_iff E _).1 a.property
  exact ⟨n, x, Subtype.ext hx⟩

private theorem doubling_surjective [E.IsElliptic] :
    Function.Surjective fun a : saturation E => (2 : ℕ) • a := by
  classical
  have ha : IsAlgClosed (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgClosed ℚ
  have hb : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic :=
    show (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic from inferInstance
  have hdiv : Function.Surjective fun a : E.galoisRepresentation => (2 : ℕ) • a :=
    H2KummerDivision.geometric_two_surjective (E.baseChange (AlgebraicClosure ℚ))
  intro a
  obtain ⟨x, hx⟩ := hdiv a.val
  change (2 : ℕ) • x = a.val at hx
  obtain ⟨n, P, hP⟩ := (mem_preimage_iff E _).1 a.property
  have hmem : x ∈ saturation E := by
    refine (mem_preimage_iff E x).2 ⟨n + 1, P, ?_⟩
    rw [pow_succ, mul_smul, hx, hP]
  exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩

private theorem ker_boundary :
    LinearMap.ker (boundary E) = primary (saturation E) ⊔ LinearMap.range (points E) := by
  ext a
  rw [LinearMap.mem_ker, boundary_eq_zero_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨t, P, ha⟩
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp t.property
    have ht : t.val ∈ saturation E := (mem_preimage_iff E _).2 ⟨n, 0, hn.trans (map_zero (rationalInclusion E)).symm⟩
    let u : saturation E := ⟨t.val, ht⟩
    have hu : u ∈ primary (saturation E) := ⟨n, Subtype.ext hn⟩
    exact ⟨u, hu, points E P, LinearMap.mem_range_self _ _, Subtype.ext ha.symm⟩
  · rintro ⟨t, ht, _, ⟨P, rfl⟩, ha⟩
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp ht
    let u : rationalTwoTorsion E := ⟨t.val, ⟨n, congrArg Subtype.val hn⟩⟩
    exact ⟨u, P, congrArg Subtype.val ha.symm⟩

/-- Identify the usual Mordell–Weil tensor term with the checked geometric
source of the global Kummer boundary. -/
noncomputable def sourceEquiv [E.IsElliptic] :
    (E.Point ⊗[ℤ] Coeff 2) ≃ₗ[ℤ] Source E :=
  (TensorProduct.congr (LinearEquiv.refl ℤ E.Point) H2KummerDyadic.coefficientEquiv.symm).trans
    ((tensorEquiv (points E) (points_injective E) (powers_rational E)
      (doubling_surjective E)).trans (Submodule.quotEquivOfEq _ _ (ker_boundary E).symm))

/-- The global Kummer map in Mathlib continuous cohomology. -/
noncomputable def kummerBoundary [E.IsElliptic] :
    (E.Point ⊗[ℤ] Coeff 2) →ₗ[ℤ] continuousCohomology 1 (rationalTwoTorsion E) :=
  (globalBoundary E).comp (sourceEquiv E).toLinearMap

theorem kummerBoundary_injective [E.IsElliptic] : Function.Injective (kummerBoundary E) :=
  (globalBoundary_injective E).comp (sourceEquiv E).injective

theorem range_kummerBoundary_eq_ker [E.IsElliptic] :
    LinearMap.range (kummerBoundary E) = LinearMap.ker (globalProjection E) := by
  unfold kummerBoundary
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (sourceEquiv E).surjective)]
  exact range_globalBoundary_eq_ker E

#print axioms sourceEquiv
#print axioms kummerBoundary_injective
#print axioms range_kummerBoundary_eq_ker

end H2KummerTensor

