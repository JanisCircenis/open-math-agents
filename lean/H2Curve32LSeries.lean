import H2Curve32GaussianEuler
import H2Curve32LocalFactors
import Mathlib.Data.Nat.Factorization.Induction

/-! Full coefficient comparison between the formal level-32 eta product and Mathlib's L-function. -/

open NumberField IsDedekindDomain Finset Filter ArithmeticFunction PowerSeries

namespace H2Curve32LSeries

open H2Curve32LocalFactors H2Curve32GaussianEuler

private noncomputable def factor (v : Place) : ArithmeticFunction ℤ :=
  ofPowerSeries (rationalPrime v) (etaPrimeSeries (rationalPrime v))

private theorem factor_matches (v : Place) :
    ((curve32 ℚ).baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ) = factor v := by
  by_cases h : rationalPrime v = 2
  · rw [localEulerFactor_two v h, factor, h, etaPrimeSeries_two, map_one]
  · have _ : Fact (rationalPrime v).Prime := ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries factor
    rw [residue_card, etaPrimeSeries_odd _ h, localPolynomial_odd v h]
    congr 2
    simp [goodDenominator]

private theorem factor_mul (v : Place) : (factor v).IsMultiplicative := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow _
    (show IsPrimePow (rationalPrime v) from ⟨_,1,hp.prime,by decide,by simp⟩)
  simp [etaPrimeSeries, eta_coeff_one]

private theorem factor_at_own_power (v : Place) (k : ℕ) :
    factor v (rationalPrime v ^ k) = etaArithmetic (rationalPrime v ^ k) := by
  rw [factor, ofPowerSeries_apply_pow (Rat.HeightOneSpectrum.prime_natGenerator v).one_lt]
  simp [etaPrimeSeries,etaArithmetic]

private theorem rationalPrime_inj : Function.Injective rationalPrime := by
  intro u v h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext h

private instance primeNorthcott : Northcott rationalPrime where
  finite_le n := (Set.finite_Iic n).preimage rationalPrime_inj.injOn

private theorem factor_at_other_power {v u : Place} (hne : v ≠ u) (k : ℕ) :
    factor v (rationalPrime u ^ k) = (1 : ArithmeticFunction ℤ) (rationalPrime u ^ k) := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  have hq := Rat.HeightOneSpectrum.prime_natGenerator u
  cases k with
  | zero => simp [factor_mul]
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

private theorem partial_other_powers (u : Place) (s : Finset Place) (hs : u ∉ s) (k : ℕ) :
    (∏ v ∈ s, factor v) (rationalPrime u ^ k) =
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
      exact factor_at_other_power (Ne.symm hs.1) j
    · intro i hi
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hi
      exact ih hs.2 j

private theorem partial_at_own_power (u : Place) (s : Finset Place) (hs : u ∈ s) (k : ℕ) :
    (∏ v ∈ s, factor v) (rationalPrime u ^ k) = factor u (rationalPrime u ^ k) := by
  classical
  have hp := Rat.HeightOneSpectrum.prime_natGenerator u
  rw [← Finset.mul_prod_erase s factor hs]
  calc
    _ = (factor u * 1) (rationalPrime u ^ k) := by
      apply mul_eq_at_of_eq_on_dvd (fun i _ => rfl)
      intro i hi
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hi
      exact partial_other_powers u (s.erase u) (Finset.notMem_erase _ _) j
    _ = _ := by rw [mul_one]

private theorem product_at_power (u : Place) (k : ℕ) :
    eulerProduct factor (rationalPrime u ^ k) = factor u (rationalPrime u ^ k) := by
  classical
  have hc := tendsTo_eulerProduct_ofPowerSeries rationalPrime (etaPrimeSeries ∘ rationalPrime)
    (by intro i; simp [etaPrimeSeries, eta_coeff_one])
    (rationalPrime u ^ k)
  have he : ∀ᶠ s : Finset Place in atTop, u ∈ s := by
    refine eventually_atTop.2 ⟨{u}, ?_⟩
    intro s hs
    exact (show ({u} : Finset Place) ⊆ s from hs) (by simp)
  have hev := hc.and he
  obtain ⟨s,hc',he'⟩ := hev.exists
  exact hc'.symm.trans (partial_at_own_power u s he' k)

private theorem euler_isEta : eulerProduct factor = etaArithmetic := by
  ext n
  have hmul := isMultiplicative_eulerProduct factor factor_mul
  refine Nat.recOnPrimePow (motive := fun n => eulerProduct factor n = etaArithmetic n)
    (by simp) (hmul.map_one.trans eta_isMultiplicative.map_one.symm) ?_ n
  intro a p k hp hpa hk ih
  have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).pow_left k
  let u := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp⟩
  have hu : rationalPrime u = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)
  have hpow := (product_at_power u k).trans (factor_at_own_power u k)
  rw [hu] at hpow
  rw [hmul.map_mul_of_coprime hcop, eta_isMultiplicative.map_mul_of_coprime hcop, hpow, ih]

/-- Every arithmetic coefficient of the curve's Mathlib L-function is the eta coefficient. -/
theorem curve_LFunction_eq_eta : (curve32 ℚ).LFunction = etaArithmetic := by
  unfold WeierstrassCurve.LFunction
  have he : (fun v : Place => ((curve32 ℚ).baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)) = factor := funext factor_matches
  rw [he]
  exact euler_isEta

theorem curve_coefficient (n : ℕ) :
    (curve32 ℚ).LFunction n = coeff n H2Curve32EtaCoefficients.etaQ := by
  rw [curve_LFunction_eq_eta]
  rfl

/-- Equality of the Dirichlet series built from the formal q-coefficients. -/
theorem curve_LSeries_eq_eta_coefficients (s : ℂ) :
    (curve32 ℚ).LSeries s =
      LSeries (fun n => ((coeff n H2Curve32EtaCoefficients.etaQ : ℤ) : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  rw [curve_LFunction_eq_eta]
  rfl

#print axioms curve_LFunction_eq_eta
#print axioms curve_coefficient
#print axioms curve_LSeries_eq_eta_coefficients

end H2Curve32LSeries
