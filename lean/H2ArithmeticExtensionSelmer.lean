import H2UpperSelmerCanonical
import H2ArithmeticSelmerTransport

/-! Identify the extension Selmer model with the usual Selmer kernel
for the base-changed elliptic curve over the quadratic field. -/
namespace H2ArithmeticExtensionSelmer

open CategoryTheory ContinuousCohomology NumberField IsDedekindDomain
open H2KummerCocycle H2KummerRepresentation H2QuadraticRestriction
open H2UpperSelmerCanonical H2UpperPointComparison H2CocycleTransport

noncomputable section

set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

variable (E : WeierstrassCurve.Affine ℚ)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

/-- The arithmetic Selmer kernel for the curve over the upper field. -/
abbrev Selmer := H2UpperCompletionPlaces.Selmer K E

theorem mem_selmer_iff_sha (x : continuousCohomology 1 (standardTorsion E K)) :
    x ∈ Selmer E K ↔ toGlobal (E.baseChange K).galoisRepresentation 2 x ∈
      (E.baseChange K).tateShafarevich :=
  H2UpperCompletionPlaces.mem_selmer_iff_sha K E x

/-- The Selmer group over (K) is the extension local-test group used
by the checked quadratic restriction and corestriction maps. -/
def arithmeticSelmerEquiv (hK : Module.finrank ℚ K = 2)
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ) :
    Selmer E K ≃ₗ[ℤ] H2QuadraticRationalSelmer.Extension E K :=
  (H2ArithmeticSelmerTransport.arithmeticKernelEquiv K E α).trans
    (canonicalSelmerEquiv K E hK α)

/-- The fixed rational algebraic closure is also an algebraic closure of (K). -/
def closureEquiv : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) K
  haveI : IsAlgClosure K (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, inferInstance⟩
  exact IsAlgClosure.equiv K (AlgebraicClosure K) (AlgebraicClosure ℚ)

/-- The checked quadratic maps with the usual Selmer kernel as their
upper endpoint. -/
theorem exists_arithmetic_quadratic_maps (hK : Module.finrank ℚ K = 2) :
    ∃ (r : H2QuadraticRationalSelmer.CheckedSelmer E →ₗ[ℤ] Selmer E K)
      (c : Selmer E K →ₗ[ℤ] H2QuadraticRationalSelmer.CheckedSelmer E)
      (σ : Selmer E K →ₗ[ℤ] Selmer E K),
      Function.Involutive σ ∧ (∀ x, c (r x) = (2 : ℕ) • x) ∧ (∀ y, r (c y) = y + σ y) := by
  let e := arithmeticSelmerEquiv E K hK (closureEquiv K)
  obtain ⟨r, c, σ, hσ, hcr, hrc⟩ :=
    H2QuadraticRationalSelmer.exists_quadratic_maps_with_deck E K hK
  refine ⟨e.symm.toLinearMap.comp r, c.comp e.toLinearMap,
    e.symm.toLinearMap.comp (σ.comp e.toLinearMap), ?_, ?_, ?_⟩
  · intro y
    apply e.injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using hσ (e y)
  · intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, hcr]
  · intro y
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, map_add, hrc]

#print axioms exists_arithmetic_quadratic_maps

#print axioms mem_selmer_iff_sha
#print axioms arithmeticSelmerEquiv

end

end H2ArithmeticExtensionSelmer
