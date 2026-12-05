import H2UnramifiedCompletionFrobenius
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Restrict a quadratic completion involution to the ring of integers. -/
namespace H2GoodReduction

noncomputable section

variable {R S L : Type*} [CommRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
  [Field L] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
  [IsFractionRing S L] [Algebra.IsIntegral R S]

/-- Every involution of the quadratic completion over the lower ring
restricts to an involution of the integral upper ring. -/
theorem exists_integral_deck (σ : L ≃ₐ[R] L) (hinv : ∀ a, σ (σ a) = a) :
    ∃ σS : S ≃ₐ[R] S, (∀ a, σS (σS a) = a) ∧
      ∀ a, algebraMap S L (σS a) = σ (algebraMap S L a) := by
  let i := algebraMap S L
  have hi : Function.Injective i := IsFractionRing.injective S L
  have h (a : S) : ∃ b : S, i b = σ (i a) := by
    have ha : IsIntegral R a := Algebra.IsIntegral.isIntegral (R := R) a
    have hL : IsIntegral R (σ (i a)) := IsIntegral.map σ (ha.algebraMap (B := L))
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (hL.tower_top (A := S))
  choose f hf using h
  let g : S →ₐ[R] S := {
    toFun := f
    map_zero' := hi (by rw [hf, map_zero, map_zero])
    map_one' := hi (by rw [hf, map_one, map_one])
    map_add' a b := hi (by rw [hf, map_add, map_add, map_add, hf, hf])
    map_mul' a b := hi (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
    commutes' a := hi (by rw [hf, ← IsScalarTower.algebraMap_apply, σ.commutes]) }
  have hg (a : S) : g (g a) = a := hi (by
    change i (f (f a)) = i a
    rw [hf, hf, hinv])
  refine ⟨AlgEquiv.ofBijective g ⟨Function.LeftInverse.injective hg,
    Function.RightInverse.surjective hg⟩, hg, hf⟩

#print axioms exists_integral_deck

end

end H2GoodReduction
