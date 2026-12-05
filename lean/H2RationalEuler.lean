import H2RationalCoefficients

/-! Local-to-global coefficient comparison for the Mathlib L-function over ℚ. -/
namespace H2RationalEuler

open NumberField IsDedekindDomain Finset Filter ArithmeticFunction
open CongruenceSubgroup UpperHalfPlane H2Curve32LocalFactors
open scoped CongruenceSubgroup

/-- The reciprocal of the Mathlib local Euler polynomial at a rational place. -/
noncomputable def localSeries (E : WeierstrassCurve ℚ) (v : Place) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

private noncomputable def factor (E : WeierstrassCurve ℚ) (v : Place) : ArithmeticFunction ℤ :=
  ofPowerSeries (rationalPrime v) (localSeries E v)

private theorem factor_one (E : WeierstrassCurve ℚ) (v : Place) : factor E v 1 = 1 := by
  simp [factor, localSeries, WeierstrassCurve.localPowerSeries]

private theorem rationalPrime_inj : Function.Injective rationalPrime := by
  intro u v h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext h

private instance primeNorthcott : Northcott rationalPrime where
  finite_le n := (Set.finite_Iic n).preimage rationalPrime_inj.injOn

private theorem factor_at_other_power (E : WeierstrassCurve ℚ) {v u : Place} (hne : v ≠ u) (k : ℕ) :
    factor E v (rationalPrime u ^ k) = (1 : ArithmeticFunction ℤ) (rationalPrime u ^ k) := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  have hq := Rat.HeightOneSpectrum.prime_natGenerator u
  cases k with
  | zero => simp [factor_one]
  | succ k =>
    have hpos : rationalPrime u ^ (k+1) ≠ 1 :=
      ne_of_gt (one_lt_pow' hq.one_lt (Nat.succ_ne_zero k))
    rw [factor, ofPowerSeries_apply hp.one_lt, one_apply_ne hpos]
    apply Function.extend_apply'
    rintro ⟨j,hj⟩
    have hj0 : j ≠ 0 := by
      intro hz
      subst j
      exact hpos (by simpa using hj.symm)
    have hd : rationalPrime v ∣ rationalPrime u ^ (k+1) :=
      hj ▸ dvd_pow_self (rationalPrime v) hj0
    exact hne (rationalPrime_inj ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)))

private theorem mul_eq_at_of_eq_on_dvd {a b c d : ArithmeticFunction ℤ} {n : ℕ}
    (ha : ∀ i, i ∣ n → a i = c i) (hb : ∀ i, i ∣ n → b i = d i) :
    (a*b) n = (c*d) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [ha ij.1 ⟨ij.2, (Nat.mem_divisorsAntidiagonal.mp hij).1.symm⟩,
    hb ij.2 ⟨ij.1, by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hij).1.symm⟩]

private theorem partial_other_powers (E : WeierstrassCurve ℚ) (u : Place) (s : Finset Place) (hs : u ∉ s) (k : ℕ) :
    (∏ v ∈ s, factor E v) (rationalPrime u ^ k) =
      (1 : ArithmeticFunction ℤ) (rationalPrime u ^ k) := by
  classical
  have hp := Rat.HeightOneSpectrum.prime_natGenerator u
  induction s using Finset.induction_on generalizing k with
  | empty => rfl
  | insert v s hv ih =>
    rw [Finset.mem_insert, not_or] at hs
    rw [Finset.prod_insert hv, ← one_mul (1 : ArithmeticFunction ℤ)]
    apply mul_eq_at_of_eq_on_dvd
    · intro i hi
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hi
      exact factor_at_other_power E (Ne.symm hs.1) j
    · intro i hi
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hi
      exact ih hs.2 j

private theorem partial_at_own_power (E : WeierstrassCurve ℚ) (u : Place) (s : Finset Place) (hs : u ∈ s) (k : ℕ) :
    (∏ v ∈ s, factor E v) (rationalPrime u ^ k) = factor E u (rationalPrime u ^ k) := by
  classical
  have hp := Rat.HeightOneSpectrum.prime_natGenerator u
  rw [← Finset.mul_prod_erase s (factor E) hs]
  calc
    _ = (factor E u * 1) (rationalPrime u ^ k) := by
      apply mul_eq_at_of_eq_on_dvd (fun i _ => rfl)
      intro i hi
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hi
      exact partial_other_powers E u (s.erase u) (Finset.notMem_erase _ _) j
    _ = _ := by rw [mul_one]

private theorem product_at_power (E : WeierstrassCurve ℚ) (u : Place) (k : ℕ) :
    eulerProduct (factor E) (rationalPrime u ^ k) = factor E u (rationalPrime u ^ k) := by
  classical
  have hc := tendsTo_eulerProduct_ofPowerSeries rationalPrime (localSeries E)
    (by intro i; simp [localSeries, WeierstrassCurve.localPowerSeries])
    (rationalPrime u ^ k)
  have he : ∀ᶠ s : Finset Place in atTop, u ∈ s := by
    refine eventually_atTop.2 ⟨{u}, ?_⟩
    intro s hs
    exact (show ({u} : Finset Place) ⊆ s from hs) (by simp)
  have hev := hc.and he
  obtain ⟨s,hc',he'⟩ := hev.exists
  exact hc'.symm.trans (partial_at_own_power E u s he' k)


/-- The global coefficient at a prime power is the coefficient of the
reciprocal local polynomial. This includes every type of bad reduction. -/
theorem curve_prime_power (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) :
    E.LFunction (rationalPrime v ^ k) = (localSeries E v).coeff k := by
  unfold WeierstrassCurve.LFunction
  have he : (fun u : Place => (E.baseChange (u.adicCompletion ℚ)).localEulerFactor
      (u.adicCompletionIntegers ℚ)) = factor E := by
    funext u
    unfold WeierstrassCurve.localEulerFactor factor localSeries
    rw [residue_card]
  rw [he, product_at_power E, factor,
    ofPowerSeries_apply_pow (Rat.HeightOneSpectrum.prime_natGenerator v).one_lt]

/-- A normalized multiplicative width-one expansion matches the global
L-function as soon as its prime-power coefficients match the reciprocal
local factors at all rational places. -/
theorem coefficients_of_local_match (E : WeierstrassCurve ℚ)
    {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ a b : ℕ, a.Coprime b →
      (qExpansion 1 f).coeff (a * b) = (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b)
    (hLocal : ∀ (v : Place) (k : ℕ), k ≠ 0 →
      (qExpansion 1 f).coeff (rationalPrime v ^ k) = ((localSeries E v).coeff k : ℂ))
    (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  refine H2RationalCoefficients.coefficients_of_prime_power_match E f hOne hMul ?_ n hn
  intro p k hp hk
  let v : Place := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp⟩
  have hv : rationalPrime v = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)
  have he := (hLocal v k hk).trans (congrArg (fun z : ℤ => (z : ℂ)) (curve_prime_power E v k)).symm
  simpa only [hv] using he

/-- The denominator of the reciprocal local factor, before coefficient extension. -/
noncomputable def localDenominator (E : WeierstrassCurve ℚ) (v : Place) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)

theorem localDenominator_constant (E : WeierstrassCurve ℚ) (v : Place) :
    (localDenominator E v).constantCoeff = 1 := by
  unfold localDenominator WeierstrassCurve.localPolynomial
  split_ifs <;> simp [Polynomial.constantCoeff_coe]

/-- The coefficient at a prime is the negative of the linear coefficient of
its local Euler polynomial. The formula also covers all bad primes. -/
theorem curve_prime (E : WeierstrassCurve ℚ) (v : Place) :
    E.LFunction (rationalPrime v) = -(localDenominator E v).coeff 1 := by
  have he : E.LFunction (rationalPrime v) = (localSeries E v).coeff 1 := by
    simpa using curve_prime_power E v 1
  rw [he]
  have h : localDenominator E v * localSeries E v = 1 :=
    PowerSeries.mul_invOfUnit (localDenominator E v) 1 (localDenominator_constant E v)
  have hc := congrArg (PowerSeries.coeff 1) h
  have hs : (localSeries E v).constantCoeff = 1 := by
    simp [localSeries, WeierstrassCurve.localPowerSeries]
  rw [PowerSeries.coeff_one_mul] at hc
  simp [localDenominator_constant, hs] at hc
  omega

/-- The local power series formed from the modular coefficients at powers of one prime. -/
noncomputable def modularPrimeSeries {N : ℕ} (f : CuspForm (Gamma0 N) 2) (p : ℕ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun k => (qExpansion 1 f).coeff (p ^ k)

/-- Matching the local Euler polynomials suffices to identify all global
coefficients. In particular there is no need to compare each power separately. -/
theorem coefficients_of_local_polynomial_match (E : WeierstrassCurve ℚ)
    {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ a b : ℕ, a.Coprime b →
      (qExpansion 1 f).coeff (a * b) = (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b)
    (hDen : ∀ v : Place,
      PowerSeries.map (Int.castRingHom ℂ) (localDenominator E v) *
        modularPrimeSeries f (rationalPrime v) = 1)
    (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  refine coefficients_of_local_match E f hOne hMul ?_ n hn
  intro v k _
  let M := PowerSeries.map (Int.castRingHom ℂ)
  have hc : M (localDenominator E v) * M (localSeries E v) = 1 := by
    rw [← map_mul, ← map_one M]
    congr 1
    exact PowerSeries.mul_invOfUnit (localDenominator E v) 1 (localDenominator_constant E v)
  have he : modularPrimeSeries f (rationalPrime v) = M (localSeries E v) := by
    calc
      _ = modularPrimeSeries f (rationalPrime v) *
          (M (localDenominator E v) * M (localSeries E v)) := by rw [hc, mul_one]
      _ = _ := by
        rw [← mul_assoc, mul_comm (modularPrimeSeries f (rationalPrime v)), hDen v, one_mul]
  have hk := congrArg (PowerSeries.coeff k) he
  simpa [modularPrimeSeries, M, PowerSeries.coeff_map] using hk

#print axioms curve_prime
#print axioms coefficients_of_local_polynomial_match

#print axioms curve_prime_power
#print axioms coefficients_of_local_match

end H2RationalEuler
