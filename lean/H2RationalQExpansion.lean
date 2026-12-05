import FormalConjectures.Wikipedia.ModularityConjecture
import Mathlib.NumberTheory.ModularForms.LFunction

/-! Compare the expansion used by the rational modularity statement with the
width-one expansion used by Mathlib's L-function. -/

namespace H2RationalQExpansion

open Set CongruenceSubgroup UpperHalfPlane
open scoped CongruenceSubgroup

/-- At level `N` the width at infinity is one. Expanding in the parameter
with period `N` puts the width-one coefficients at multiples of `N`. -/
theorem coeff_at_level_period {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0 N) k) (m : ℕ) :
    (qExpansion (N : ℝ) f).coeff m =
      if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0 := by
  let c (n : ℕ) : ℂ := if N ∣ n then (qExpansion 1 f).coeff (n / N) else 0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hPeriod (n : ℕ) :
      (n : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact ⟨(n : ℤ), by simp⟩
  have hOne : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  apply Eq.symm
  change c m = _
  refine ModularFormClass.qExpansion_coeff_unique (by exact_mod_cast hN) (hPeriod N) ?_ m
  intro τ
  let d (n : ℕ) : ℂ := c n • Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ n
  have hi : Function.Injective (fun n : ℕ => N * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hN hab
  have hz (n : ℕ) (hn : n ∉ range (fun j : ℕ => N * j)) : d n = 0 := by
    have hnd : ¬ N ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [d, c, hnd]
  change HasSum d (f τ)
  rw [← hi.hasSum_iff hz]
  have hq : Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ N =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_natCast,
      Complex.ofReal_one, div_one]
    congr 1
    field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne']
  suffices he : (d ∘ fun n : ℕ => N * n) =
      fun n => (qExpansion 1 f).coeff n * Function.Periodic.qParam 1 (τ : ℂ) ^ n by
    rw [he]
    exact ModularForm.hasSum_qExpansion f zero_lt_one hOne τ
  funext n
  simp [d, c, pow_mul, hq, Nat.mul_div_cancel_left n hN, smul_eq_mul]

/-- The current coefficient at index one is zero at all levels greater than
one, so it cannot give the normalized eigenforms needed for the L-function. -/
theorem not_normalised_at_level_gt_one {N : ℕ} [NeZero N] {k : ℤ}
    (hN : 1 < N) (f : CuspForm (Gamma0 N) k) :
    ¬ ModularityConjecture.IsNormalisedEigenform f := by
  intro hf
  have h : (qExpansion (N : ℝ) f).coeff 1 = 1 := hf.1
  have hd : ¬ N ∣ 1 := fun hh => (Nat.not_le_of_lt hN) (Nat.le_of_dvd Nat.zero_lt_one hh)
  rw [coeff_at_level_period f 1, if_neg hd] at h
  exact zero_ne_one h

#print axioms coeff_at_level_period
#print axioms not_normalised_at_level_gt_one

end H2RationalQExpansion
