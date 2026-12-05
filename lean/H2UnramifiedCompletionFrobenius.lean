import H2QuadraticResidueFrobenius
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The deck action at an odd unramified quadratic complete valuation ring. -/
namespace H2GoodReduction

open IsLocalRing

noncomputable section

variable {S : Type*} [CommRing S] [IsLocalRing S]

/-- At odd residue characteristic an involution fixing a common uniformizer
is detected on the residue field. If it acts trivially there, its difference
from the identity raises the valuation filtration, and on its own image the
difference acts as multiplication by minus two. -/
theorem involution_eq_id_of_residue_eq_id
    [IsHausdorff (maximalIdeal S) S] (σ : S ≃+* S)
    (hinv : ∀ a, σ (σ a) = a) {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) (hfix : σ π = π)
    (h2 : (2 : ResidueField S) ≠ 0)
    (hres : ∀ a, residue S (σ a) = residue S a) : σ = 1 := by
  let m := maximalIdeal S
  have hunit : IsUnit (2 : S) := (residue_ne_zero_iff_isUnit 2).mp (by simpa only [map_ofNat] using h2)
  have hδ (a : S) : σ a - a ∈ m := by
    change σ a - a ∈ maximalIdeal S
    rw [← residue_eq_zero_iff, map_sub, hres, sub_self]
  have hπm : π ∈ m := by
    change π ∈ maximalIdeal S
    rw [hπ]
    exact Ideal.subset_span (by simp)
  have hstep (n : ℕ) {b : S} (hb : b ∈ m^n) : σ b - b ∈ m^(n+1) := by
    change b ∈ (maximalIdeal S)^n at hb
    rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [map_mul, map_pow, hfix, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπm n) (hδ c)
  ext a
  change σ a = a
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := maximalIdeal S) (M := S) inferInstance
  have hpow (n : ℕ) : σ a - a ∈ m^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep n ih
      have hh : σ (σ a - a) - (σ a - a) = -(2*(σ a - a)) := by
        rw [map_sub, hinv]
        ring
      rw [hh, Ideal.neg_mem_iff, Ideal.unit_mul_mem_iff_mem _ hunit] at h
      exact h
  intro n
  rw [SModEq.zero, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
  exact hpow n

omit [IsLocalRing S] in
/-- A nontrivial fraction-field automorphism cannot have trivial restriction
to the valuation ring. -/
theorem restrict_deck_ne_one [IsDomain S] {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    (σ : L ≃+* L) (hσ : σ ≠ 1) (s : S ≃+* S)
    (hcomp : ∀ a, algebraMap S L (s a) = σ (algebraMap S L a)) : s ≠ 1 := by
  intro hs
  apply hσ
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective S x
  change σ (algebraMap S L a / algebraMap S L b) = _
  rw [map_div₀, ← hcomp, ← hcomp, hs]
  rfl

variable {R : Type*} [CommRing R] [IsLocalRing R] [Algebra R S]
variable [IsLocalHom (algebraMap R S)]
variable [Fintype (ResidueField R)] [Fintype (ResidueField S)]

/-- The nontrivial deck automorphism reduces to arithmetic Frobenius in an
unramified quadratic extension with odd residue characteristic. -/
theorem unramified_completion_deck_frobenius
    [IsHausdorff (maximalIdeal S) S] (σ : S ≃ₐ[R] S)
    (hσ : σ ≠ 1) (hinv : ∀ a, σ (σ a) = a) {π : R}
    (hπ : maximalIdeal S = Ideal.span {algebraMap R S π})
    (h2 : (2 : ResidueField S) ≠ 0)
    (hdeg : Module.finrank (ResidueField R) (ResidueField S) = 2) :
    ResidueField.mapAlgEquiv' σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField R) (ResidueField S) := by
  apply quadratic_residue_deck_eq_frobenius hdeg
  intro hres
  apply hσ
  have hh (a : S) : residue S (σ a) = residue S a := by
    rw [← ResidueField.mapAlgEquiv'_residue, hres]
    rfl
  have h := involution_eq_id_of_residue_eq_id σ.toRingEquiv hinv hπ (σ.commutes π) h2 hh
  ext a
  exact congrArg (fun e : S ≃+* S => e a) h

#print axioms unramified_completion_deck_frobenius
#print axioms restrict_deck_ne_one

end

end H2GoodReduction
