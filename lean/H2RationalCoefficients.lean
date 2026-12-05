import H2Curve32LocalFactors
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Data.Nat.Factorization.Induction

/-! The multiplicative part of the coefficient comparison over the rationals. -/

namespace H2RationalCoefficients

open ArithmeticFunction NumberField IsDedekindDomain
open CongruenceSubgroup UpperHalfPlane H2Curve32LocalFactors
open scoped CongruenceSubgroup

/-- All rational elliptic-curve Dirichlet coefficients are multiplicative,
independently of the type of reduction at any prime. -/
theorem curve_coefficients_multiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  apply isMultiplicative_eulerProduct
  intro v
  unfold WeierstrassCurve.localEulerFactor
  rw [residue_card]
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow _
    (show IsPrimePow (rationalPrime v) from ⟨_, 1, hp.prime, by decide, by simp⟩)
  simp [WeierstrassCurve.localPowerSeries]

/-- Width-one normalization, multiplicativity, and agreement on prime powers
suffice for the full coefficient match used by the Mellin argument. -/
theorem coefficients_of_prime_power_match (E : WeierstrassCurve ℚ)
    {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ a b : ℕ, a.Coprime b →
      (qExpansion 1 f).coeff (a * b) = (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b)
    (hPower : ∀ p k : ℕ, p.Prime → k ≠ 0 →
      (qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))
    (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  have hE := curve_coefficients_multiplicative E
  refine Nat.recOnPrimePow (motive := fun n => n ≠ 0 →
    (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ?_ ?_ ?_ n hn
  · simp
  · intro _
    simp [hOne, hE.map_one]
  · intro a p k hp hpa hk ih _
    have hc := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).pow_left k
    have ha : a ≠ 0 := by
      intro ha
      exact hpa (ha ▸ dvd_zero p)
    rw [hMul _ _ hc, hE.map_mul_of_coprime hc, Int.cast_mul, hPower p k hp hk.ne', ih ha]

#print axioms curve_coefficients_multiplicative
#print axioms coefficients_of_prime_power_match

end H2RationalCoefficients
