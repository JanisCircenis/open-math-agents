import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-! The global product and parity steps after the quadratic local formulae. -/
namespace H2QuadraticParity

open scoped BigOperators

/-- Multiply local Kramer–Tunnell identities after Hilbert reciprocity has
made the product of the Hilbert symbols equal to one. -/
theorem root_product_from_local_norms {ι : Type*} (s : Finset ι)
    (w wTw hilbert : ι → ℂ) (index : ι → ℕ)
    (hLocal : ∀ v ∈ s, w v * wTw v * hilbert v = (-1 : ℂ) ^ index v)
    (hHilbert : ∏ v ∈ s, hilbert v = 1) :
    (∏ v ∈ s, w v) * (∏ v ∈ s, wTw v) = (-1 : ℂ) ^ (∑ v ∈ s, index v) := by
  calc
    _ = ∏ v ∈ s, w v * wTw v * hilbert v := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hHilbert, mul_one]
    _ = ∏ v ∈ s, (-1 : ℂ) ^ index v := Finset.prod_congr rfl hLocal
    _ = _ := Finset.prod_pow_eq_pow_sum s index (-1 : ℂ)

private theorem mod_two_eq_of_sign {m n : ℤ} (h : (-1 : ℂ) ^ m = (-1 : ℂ) ^ n) :
    m % 2 = n % 2 := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at h
  by_cases hm : Even m <;> by_cases hn : Even n
  · rw [Int.even_iff.mp hm, Int.even_iff.mp hn]
  · norm_num [hm, hn, Complex.ext_iff] at h
  · norm_num [hm, hn, Complex.ext_iff] at h
  · rw [Int.not_even_iff.mp hm, Int.not_even_iff.mp hn]

/-- Recover the base curve's parity once a twist has known parity and the
analytic and arithmetic quadratic comparisons use the same local indices. -/
theorem parity_from_twist {m mTw : ℤ} {r rTw n : ℕ}
    (hTw : mTw % 2 = (rTw : ℤ) % 2)
    (hNorm : (r + rTw) % 2 = n % 2)
    (hSign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ mTw = (-1 : ℂ) ^ n) :
    m % 2 = (r : ℤ) % 2 := by
  have he : (-1 : ℂ) ^ (m + mTw) = (-1 : ℂ) ^ (n : ℤ) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    exact hSign
  have ha := mod_two_eq_of_sign he
  have hn : ((r : ℤ) + (rTw : ℤ)) % 2 = (n : ℤ) % 2 := by exact_mod_cast hNorm
  omega

#print axioms root_product_from_local_norms
#print axioms parity_from_twist

end H2QuadraticParity

