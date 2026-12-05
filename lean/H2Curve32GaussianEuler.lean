import H2Curve32Primary
import H2Curve32EtaCoefficients
import H2Curve32EtaTheta
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Gaussian norm fibers and Euler coefficients for the level-32 eta product. -/

open Finset PowerSeries
open scoped BigOperators

namespace H2Curve32GaussianEuler

open H2Curve32Split H2Curve32EtaTheta H2Curve32EtaCoefficients

private abbrev GI := GaussianInt
private abbrev P (z : GI) : Prop := Primary z.re z.im
private def N (z : GI) : ℕ := z.norm.natAbs

private theorem N_cast (z : GI) : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [N, GaussianInt.abs_natCast_norm, Zsqrtd.norm_def]
  ring

private theorem N_mul (z w : GI) : N (z * w) = N z * N w := by
  simp [N, Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem N_pow (z : GI) (k : ℕ) : N (z ^ k) = N z ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, N_mul, ih, pow_succ]

private theorem N_conj (z : GI) : N (star z) = N z := by
  simp [N, Zsqrtd.norm_conj]

private theorem N_natCast (n : ℕ) : N (n : GI) = n ^ 2 := by
  simp [N, Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]

private theorem intCast_N (z : GI) : (N z : GI) = z * star z := by
  obtain ⟨a,b⟩ := z
  have h := N_cast (⟨a,b⟩ : GI)
  change _ = a ^ 2 + b ^ 2 at h
  rw [← Int.cast_natCast, h, Zsqrtd.mul_star]
  norm_num
  ring

private theorem N_dvd {z w : GI} (h : z ∣ w) : N z ∣ N w := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨N u, N_mul _ _⟩

private theorem N_eq_one {z : GI} : N z = 1 ↔ IsUnit z := Zsqrtd.norm_eq_one_iff

private theorem primary_odd_norm {z : GI} (h : P z) : N z % 2 = 1 := by
  have hr := h.1
  have hi := h.2.1
  have hn := N_cast z
  have ht (a : ℤ) : a^2 % 2 = a % 2 := by
    rcases Int.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [show (t + t)^2 = 2 * (2 * t^2) by ring]
      omega
    · rw [show (2 * t + 1)^2 = 2 * (2 * t^2 + 2 * t) + 1 by ring]
      omega
  have h1 := ht z.re
  have h2 := ht z.im
  omega

private theorem primary_mul {z w : GI} (hz : P z) (hw : P w) : P (z*w) := by
  have hz1 := hz.1
  have hz2 := hz.2.1
  have hz4 := hz.2.2
  have hw1 := hw.1
  have hw2 := hw.2.1
  have hw4 := hw.2.2
  have hzDiv : 2 ∣ z.im := Int.dvd_iff_emod_eq_zero.mpr hz2
  have h4 : 4 ∣ 2 * z.im * w.im := by
    obtain ⟨j,hj⟩ := hzDiv
    exact ⟨j*w.im, by rw [hj]; ring⟩
  have hsum : (z*w).re + (z*w).im =
      (z.re + z.im)*(w.re + w.im) - 2*z.im*w.im := by
    change z.re*w.re + (-1)*z.im*w.im + (z.re*w.im + z.im*w.re) = _
    ring
  have hmod : ((z*w).re + (z*w).im) % 4 = 1 := by
    rw [hsum, Int.sub_emod, Int.mul_emod (z.re + z.im), hz4, hw4,
      Int.dvd_iff_emod_eq_zero.mp h4]
    decide
  have him : (z*w).im % 2 = 0 := by
    change (z.re*w.im + z.im*w.re) % 2 = 0
    rw [Int.add_emod, Int.mul_emod z.re, Int.mul_emod z.im, hz1, hz2, hw1, hw2]
    decide
  exact ⟨by omega, him, hmod⟩

private theorem primary_one : P (1 : GI) := by decide

private theorem primary_pow {z : GI} (hz : P z) (k : ℕ) : P (z^k) := by
  induction k with
  | zero => simpa using primary_one
  | succ k ih => rw [pow_succ]; exact primary_mul ih hz

private theorem primary_conj {z : GI} (h : P z) : P (star z) := by
  change Primary z.re (-z.im)
  change Primary z.re z.im at h
  unfold Primary at h ⊢
  omega

private theorem primary_eq_of_associated {z w : GI} (hz : P z) (hw : P w) (h : Associated z w) :
    z = w := by
  obtain ⟨u, rfl⟩ := h.symm
  have hu := N_cast (u : GI)
  rw [N_eq_one.mpr u.isUnit] at hu
  norm_num at hu
  have hr : -1 ≤ (u : GI).re ∧ (u : GI).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u : GI).im]
  have hi : -1 ≤ (u : GI).im ∧ (u : GI).im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u : GI).re]
  have hrCases : (u : GI).re = -1 ∨ (u : GI).re = 0 ∨ (u : GI).re = 1 := by omega
  have hiCases : (u : GI).im = -1 ∨ (u : GI).im = 0 ∨ (u : GI).im = 1 := by omega
  have hz' := hz
  change Primary (w.re*(u : GI).re + (-1)*w.im*(u : GI).im)
    (w.re*(u : GI).im + w.im*(u : GI).re) at hz'
  change Primary w.re w.im at hw
  unfold Primary at hz' hw
  rcases hrCases with hr | hr | hr <;> rcases hiCases with hi | hi | hi <;>
    norm_num [hr,hi] at hu <;> norm_num [hr,hi] at hz' <;> try omega
  have he : (u : GI) = 1 := by ext <;> assumption
  rw [he, mul_one]

private theorem mem_theta (n : ℕ) (z : GI) :
    (z.re,z.im) ∈ thetaPairs n ↔ N z = n ∧ P z := by
  classical
  rw [thetaPairs, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨Int.natCast_inj.mp ((N_cast z).trans h.2.1), h.2.2⟩
  · rintro ⟨hN,hP⟩
    have h := N_cast z
    rw [hN] at h
    have hn : (n : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast Nat.le_pow (by decide : 0 < 2) (a := n)
    have h0 : 0 ≤ (n : ℤ) := by positivity
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩, h.symm, hP⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.im]) h0))
    · exact Finset.mem_Icc.mpr (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.re]) h0))

/-- The bad-prime coefficients of the formal eta product vanish on all even indices. -/
theorem eta_coeff_even {n : ℕ} (hn : Even n) : coeff n etaQ = 0 := by
  have he : thetaPairs n = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨a,b⟩ hab
    obtain ⟨hN,hP⟩ := (mem_theta n (⟨a,b⟩ : GI)).1 hab
    have hodd := primary_odd_norm hP
    rw [hN] at hodd
    have hev := Nat.even_iff.mp hn
    omega
  have ht := eta_coeff_eq_theta n
  rw [thetaCoeff, he, Finset.sum_empty] at ht
  exact_mod_cast ht

private theorem inert_pow_associated (p k : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    {z : GI} (hz : N z = p^k) :
    ∃ j : ℕ, k = 2*j ∧ Associated z ((p : GI)^j) := by
  have hd : z ∣ (p : GI)^k := by
    refine ⟨star z, ?_⟩
    rw [← Nat.cast_pow, ← hz, intCast_N]
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp) k).1 hd
  refine ⟨j, ?_, hj⟩
  obtain ⟨u, hu⟩ := hj
  have hN := congrArg N hu
  rw [N_mul, N_eq_one.mpr u.isUnit, mul_one, hz, N_pow, N_natCast, ← pow_mul] at hN
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hN

private theorem primary_neg_nat (p : ℕ) (hp : p % 4 = 3) : P (-(p : GI)) := by
  change Primary (-(p : ℤ)) 0
  unfold Primary
  omega

private theorem inert_signed_pow {p k : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {z : GI} (hN : N z = p^k) (hz : P z) :
    ∃ j : ℕ, k = 2*j ∧ z = (-(p : GI))^j := by
  obtain ⟨j,hj,hassoc⟩ := inert_pow_associated p k hp hN
  refine ⟨j,hj,primary_eq_of_associated hz (primary_pow (primary_neg_nat p hp) j) ?_⟩
  have hneg : Associated (p : GI) (-(p : GI)) := ⟨-1, by simp⟩
  exact hassoc.trans hneg.pow_pow

private theorem theta_inert_even (p j : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    thetaCoeff (p^(2*j)) = ((-(p : ℤ))^j : ℂ) := by
  let z : GI := (-(p : GI))^j
  have hN : N z = p^(2*j) := by
    change N ((-(p : GI))^j) = _
    rw [N_pow, show N (-(p : GI)) = N (p : GI) by simp only [N, Zsqrtd.norm_neg],
      N_natCast, ← pow_mul]
  have hP : P z := primary_pow (primary_neg_nat p hp) j
  have hset : thetaPairs (p^(2*j)) = {(z.re,z.im)} := by
    ext xy
    obtain ⟨a,b⟩ := xy
    rw [Finset.mem_singleton]
    change ((⟨a,b⟩ : GI).re,(⟨a,b⟩ : GI).im) ∈ _ ↔ _
    rw [mem_theta]
    constructor
    · rintro ⟨hA,hB⟩
      obtain ⟨l,hl,he⟩ := inert_signed_pow hp hA hB
      have hlj : l = j := by omega
      subst l
      exact congrArg (fun q : GI => (q.re,q.im)) he
    · intro he
      have eq : (⟨a,b⟩ : GI) = z := by
        ext
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
      rw [eq]
      exact ⟨hN,hP⟩
  rw [thetaCoeff, hset, Finset.sum_singleton]
  have hz : z = (((-(p : ℤ))^j : ℤ) : GI) := by push_cast; rfl
  change GaussianInt.toComplex z = _
  rw [hz, map_intCast]
  push_cast
  rfl

/-- At every inert prime, the even powers are given by the geometric Euler factor. -/
theorem eta_coeff_inert_even (p j : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    coeff (p^(2*j)) etaQ = (-(p : ℤ))^j := by
  exact_mod_cast (eta_coeff_eq_theta _).trans (theta_inert_even p j hp)

/-- The odd powers at an inert prime have coefficient zero. -/
theorem eta_coeff_inert_odd (p j : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    coeff (p^(2*j+1)) etaQ = 0 := by
  have he : thetaPairs (p^(2*j+1)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨a,b⟩ hab
    obtain ⟨hN,hP⟩ := (mem_theta _ (⟨a,b⟩ : GI)).1 hab
    obtain ⟨l,hl,_⟩ := inert_signed_pow hp hN hP
    omega
  have ht := eta_coeff_eq_theta (p^(2*j+1))
  rw [thetaCoeff, he, Finset.sum_empty] at ht
  exact_mod_cast ht

#print axioms eta_coeff_even
#print axioms eta_coeff_inert_even
#print axioms eta_coeff_inert_odd

private theorem prime_of_norm_prime {z : GI} {p : ℕ} (hp : p.Prime) (hz : N z = p) :
    Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun h => hp.ne_one (hz ▸ N_eq_one.mpr h), ?_⟩
  intro x y he
  have hn := congrArg N he
  rw [hz, N_mul] at hn
  have hdiv : N x ∣ p := ⟨N y, hn⟩
  rcases (Nat.dvd_prime hp).1 hdiv with h | h
  · exact Or.inl (N_eq_one.mp h)
  · right
    apply N_eq_one.mp
    rw [h] at hn
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hn.symm : p * N y = p * 1)

private theorem split_conj_ne {z : GI} {p : ℕ} (hp : p.Prime) (hz : N z = p) :
    z ≠ star z := by
  intro h
  have him := congrArg Zsqrtd.im h
  change z.im = -z.im at him
  have hz0 : z.im = 0 := by omega
  have hprod := N_cast z
  rw [hz, hz0, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hprod
  have hsq : p = z.re.natAbs ^ 2 := by
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using congrArg Int.natAbs hprod
  exact hp.prime.not_isSquare ⟨z.re.natAbs, by simpa [pow_two] using hsq⟩

private theorem elements_split_power {p : ℕ} (hp : p.Prime) {z : GI} (hP : P z)
    (hz : N z = p) (k : ℕ) {w : GI} (hw : N w = p^k) (hwP : P w) :
    ∃ i j : ℕ, i+j=k ∧ w = z^i * (star z)^j := by
  have hz' : N (star z) = p := (N_conj z).trans hz
  have hpz := prime_of_norm_prime hp hz
  have hpz' := prime_of_norm_prime hp hz'
  have he : z * star z = (p : GI) := by rw [← intCast_N, hz]
  have hwD : w ∣ z^k * (star z)^k := by
    refine ⟨star w, ?_⟩
    rw [← mul_pow, he, ← Nat.cast_pow, ← hw, intCast_N]
  obtain ⟨u,v,hu,hv,heq⟩ := exists_dvd_and_dvd_of_dvd_mul hwD
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow hpz k).1 hu
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow hpz' k).1 hv
  have hassoc : Associated w (z^i * (star z)^j) := heq ▸ hi.mul_mul hj
  have hnorm : N (z^i * (star z)^j) = p^k := by
    obtain ⟨a,ha⟩ := hassoc
    have hh := congrArg N ha
    rwa [N_mul, N_eq_one.mpr a.isUnit, mul_one, hw, eq_comm] at hh
  rw [N_mul, N_pow, N_pow, hz, hz', ← pow_add] at hnorm
  exact ⟨i,j,Nat.pow_right_injective hp.one_lt hnorm,
    primary_eq_of_associated hwP (primary_mul (primary_pow hP i)
      (primary_pow (primary_conj hP) j)) hassoc⟩

private theorem split_powers_injective {p : ℕ} (hp : p.Prime) {z : GI}
    (hP : P z) (hz : N z = p) (k : ℕ) :
    Set.InjOn (fun ij : ℕ × ℕ => z^ij.1 * (star z)^ij.2) (Finset.HasAntidiagonal.antidiagonal k : Set (ℕ × ℕ)) := by
  have hpz := prime_of_norm_prime hp hz
  have hpz' := prime_of_norm_prime hp ((N_conj z).trans hz)
  have hn : ¬ z ∣ star z := fun h =>
    split_conj_ne hp hz (primary_eq_of_associated hP (primary_conj hP)
      (hpz.associated_of_dvd hpz' h))
  rintro ⟨i,j⟩ hi ⟨u,v⟩ hu he
  have hi' : i+j=k := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
  have hu' : u+v=k := Finset.HasAntidiagonal.mem_antidiagonal.1 hu
  change z^i * (star z)^j = z^u * (star z)^v at he
  have hfor {a b c d : ℕ} (h : a < c)
      (he : z^a * (star z)^b = z^c * (star z)^d) : False := by
    have hs : z^(a+1) ∣ z^c * (star z)^d :=
      dvd_mul_of_dvd_left (pow_dvd_pow z (by omega)) _
    rw [← he, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hpz.ne_zero)] at hs
    exact hn (hpz.dvd_of_dvd_pow hs)
  have hiu : i = u := by
    rcases lt_trichotomy i u with h | h | h
    · exact (hfor h he).elim
    · exact h
    · exact (hfor h he.symm).elim
  exact Prod.ext hiu (by omega)

private theorem theta_split_power {p : ℕ} (hp : p.Prime) {z : GI}
    (hP : P z) (hz : N z = p) (k : ℕ) :
    thetaCoeff (p^k) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, (z : ℂ)^ij.1 * ((star z : GI) : ℂ)^ij.2 := by
  classical
  let g (ij : ℕ × ℕ) := z^ij.1 * (star z)^ij.2
  let f (ij : ℕ × ℕ) := ((g ij).re,(g ij).im)
  have hfin : thetaPairs (p^k) = (Finset.HasAntidiagonal.antidiagonal k).image f := by
    ext xy
    obtain ⟨a,b⟩ := xy
    rw [Finset.mem_image]
    change ((⟨a,b⟩ : GI).re,(⟨a,b⟩ : GI).im) ∈ _ ↔ _
    rw [mem_theta]
    constructor
    · rintro ⟨hn,hprim⟩
      obtain ⟨i,j,hij,he⟩ := elements_split_power hp hP hz k hn hprim
      exact ⟨(i,j), Finset.HasAntidiagonal.mem_antidiagonal.2 hij,
        (congrArg (fun w : GI => (w.re,w.im)) he).symm⟩
    · rintro ⟨⟨i,j⟩, hij, he⟩
      have hh : g (i,j) = (⟨a,b⟩ : GI) := by
        ext
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
      rw [← hh]
      refine ⟨?_, primary_mul (primary_pow hP i) (primary_pow (primary_conj hP) j)⟩
      dsimp [g]
      rw [N_mul, N_pow, N_pow, N_conj, hz, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
  rw [thetaCoeff, hfin, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ij _
    change GaussianInt.toComplex (g ij) = _
    simp [g, map_mul, map_pow]
  · intro ij hi uv hu h
    apply split_powers_injective hp hP hz k hi hu
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- At split primes, the eta coefficients at every prime power are the
convolution of the two geometric series for the conjugate Gaussian primes. -/
theorem eta_coeff_split_powers (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ α β : ℂ, α+β = (traceAt p : ℂ) ∧ α*β = p ∧
      ∀ k : ℕ, ((coeff (p^k) etaQ : ℤ) : ℂ) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, α^ij.1 * β^ij.2 := by
  obtain ⟨a,b,hP,hn,ht⟩ := split_trace_primary hp
  let z : GI := ⟨a,b⟩
  have hz : N z = p := Int.natCast_inj.mp ((N_cast z).trans hn)
  refine ⟨(z : ℂ), ((star z : GI) : ℂ), ?_, ?_, fun k => ?_⟩
  · rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def]
    change (a : ℂ) + (b : ℂ)*Complex.I + ((a : ℂ) + ((-b : ℤ) : ℂ)*Complex.I) = _
    rw [ht]
    push_cast
    ring
  · rw [← GaussianInt.toComplex_mul, ← intCast_N, hz]
    exact map_natCast GaussianInt.toComplex p
  · exact (eta_coeff_eq_theta _).trans (theta_split_power (Fact.out : p.Prime) hP hz k)

#print axioms eta_coeff_split_powers

private theorem sq_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rcases Int.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show (t + t)^2 = 2 * (2 * t^2) by ring]
    omega
  · rw [show (2 * t + 1)^2 = 2 * (2 * t^2 + 2 * t) + 1 by ring]
    omega

private theorem assoc_neg (z : GI) : Associated z (-z) := ⟨-1, by simp⟩

private theorem associate_primary_of_re_odd (z : GI) (hr : z.re % 2 = 1)
    (hi : z.im % 2 = 0) : ∃ t : GI, P t ∧ Associated z t := by
  by_cases h : (z.re + z.im) % 4 = 1
  · exact ⟨z, ⟨hr,hi,h⟩, Associated.refl _⟩
  · refine ⟨-z, ?_, assoc_neg z⟩
    change Primary (-z.re) (-z.im)
    unfold Primary
    omega

private theorem associate_primary (z : GI) (hN : N z % 2 = 1) :
    ∃ t : GI, P t ∧ Associated z t := by
  have hn := N_cast z
  have hr := sq_mod_two z.re
  have hi := sq_mod_two z.im
  by_cases h : z.re % 2 = 1
  · exact associate_primary_of_re_odd z h (by omega)
  · let i : GI := ⟨0,1⟩
    have hu : IsUnit i := N_eq_one.mp (by decide)
    have hzi : Associated z (z*i) := ⟨hu.unit, by rw [IsUnit.unit_spec]⟩
    have hre : (z*i).re = -z.im := by
      change z.re*0 + (-1)*z.im*1 = _
      ring
    have him : (z*i).im = z.re := by
      change z.re*1 + z.im*0 = _
      ring
    obtain ⟨t,hp,ht⟩ := associate_primary_of_re_odd (z*i) (by rw [hre]; omega)
      (by rw [him]; omega)
    exact ⟨t,hp,hzi.trans ht⟩

private theorem N_associated {z w : GI} (h : Associated z w) : N z = N w := by
  obtain ⟨u, rfl⟩ := h
  rw [N_mul, N_eq_one.mpr u.isUnit, mul_one]

private theorem isCoprime_of_norms {z w : GI} (h : (N z).Coprime (N w)) :
    IsCoprime z w := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hd he
  apply N_eq_one.mp
  exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd (N_dvd hd) (N_dvd he))

private theorem norm_coprime_factor {m n : ℕ} (hmn : m.Coprime n) {z : GI}
    (hN : N z = m*n) (hP : P z) :
    ∃ a b : GI, N a = m ∧ N b = n ∧ P a ∧ P b ∧ z = a*b := by
  have hdiv : z ∣ (m : GI)*(n : GI) := by
    refine ⟨star z, ?_⟩
    rw [← Nat.cast_mul, ← hN, intCast_N]
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hp : N u * N v = m*n := by rw [← N_mul, ← he, hN]
  have hNu : N u ∣ m^2 := N_natCast m ▸ N_dvd hu
  have hNv : N v ∣ n^2 := N_natCast n ▸ N_dvd hv
  have h1 := (hmn.pow_left 2).coprime_dvd_left hNu
  have h2 := (hmn.pow_right 2).coprime_dvd_right hNv
  have hum : N u ∣ m := h1.dvd_of_dvd_mul_right (hp ▸ dvd_mul_right (N u) (N v))
  have hvn : N v ∣ n := h2.symm.dvd_of_dvd_mul_left (hp ▸ dvd_mul_left (N v) (N u))
  have hmu : m ∣ N u := (hmn.coprime_dvd_right hvn).dvd_of_dvd_mul_right
    (hp.symm ▸ dvd_mul_right m n)
  have hnv : n ∣ N v := (hmn.coprime_dvd_left hum).symm.dvd_of_dvd_mul_left
    (hp.symm ▸ dvd_mul_left n m)
  have hNm := Nat.dvd_antisymm hum hmu
  have hNn := Nat.dvd_antisymm hvn hnv
  have hno := primary_odd_norm hP
  rw [hN] at hno
  have hm : m % 2 = 1 := by
    by_contra hn
    have hz : m % 2 = 0 := by omega
    rw [Nat.mul_mod, hz, zero_mul] at hno
    contradiction
  have hn : n % 2 = 1 := by
    by_contra hn
    have hz : n % 2 = 0 := by omega
    rw [Nat.mul_mod, hz, mul_zero] at hno
    contradiction
  obtain ⟨a,ha,ha'⟩ := associate_primary u (hNm ▸ hm)
  obtain ⟨b,hb,hb'⟩ := associate_primary v (hNn ▸ hn)
  have hAssoc : Associated z (a*b) := he ▸ ha'.mul_mul hb'
  exact ⟨a,b,(N_associated ha').symm.trans hNm,(N_associated hb').symm.trans hNn,
    ha,hb,primary_eq_of_associated hP (primary_mul ha hb) hAssoc⟩

private theorem primary_coprime_mul_inj {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0)
    {a b c d : GI} (ha : N a = m) (hb : N b = n) (hc : N c = m) (hd : N d = n)
    (haP : P a) (hcP : P c) (he : a*b = c*d) : a = c ∧ b = d := by
  have hac : a ∣ c := by
    have hrel := isCoprime_of_norms (z := a) (w := d) (by simpa only [ha,hd] using hmn)
    exact hrel.dvd_of_dvd_mul_right ⟨b,he.symm⟩
  have hca : c ∣ a := by
    have hrel := isCoprime_of_norms (z := c) (w := b) (by simpa only [hc,hb] using hmn)
    exact hrel.dvd_of_dvd_mul_right ⟨d,he⟩
  have h := primary_eq_of_associated haP hcP (associated_of_dvd_dvd hac hca)
  subst c
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hm (ha.symm.trans rfl)
  exact ⟨rfl,mul_left_cancel₀ ha0 he⟩

private def toGI (x : ℤ × ℤ) : GI := ⟨x.1,x.2⟩
private def fromGI (z : GI) : ℤ × ℤ := (z.re,z.im)

private theorem theta_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) :
    thetaCoeff (m*n) = thetaCoeff m * thetaCoeff n := by
  classical
  let f (z : (ℤ × ℤ) × (ℤ × ℤ)) := fromGI (toGI z.1 * toGI z.2)
  have hmem {r : ℕ} {u : ℤ × ℤ} : u ∈ thetaPairs r ↔ N (toGI u) = r ∧ P (toGI u) := by
    exact mem_theta r (toGI u)
  have hset : thetaPairs (m*n) = ((thetaPairs m).product (thetaPairs n)).image f := by
    ext z
    rw [hmem,Finset.mem_image]
    constructor
    · rintro ⟨hN,hP⟩
      obtain ⟨a,b,ha,hb,haP,hbP,he⟩ := norm_coprime_factor hmn hN hP
      refine ⟨(fromGI a,fromGI b), Finset.mem_product.mpr ⟨hmem.mpr ⟨ha,haP⟩,
        hmem.mpr ⟨hb,hbP⟩⟩, ?_⟩
      exact congrArg fromGI he.symm
    · rintro ⟨⟨a,b⟩, h, rfl⟩
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      rw [hmem] at ha hb
      exact ⟨by change N (toGI a * toGI b) = _; rw [N_mul,ha.1,hb.1],
        primary_mul ha.2 hb.2⟩
  rw [thetaCoeff, hset, Finset.sum_image]
  · unfold thetaCoeff
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_product (thetaPairs m) (thetaPairs n)
      (fun x => ((f x).1 : ℂ) + ((f x).2 : ℂ)*Complex.I)).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact GaussianInt.toComplex_mul (toGI a) (toGI b)
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
    rw [hmem] at ha hb hc hd
    have he : toGI a * toGI b = toGI c * toGI d := congrArg toGI h
    obtain ⟨e₁,e₂⟩ := primary_coprime_mul_inj hmn hm ha.1 hb.1 hc.1 hd.1 ha.2 hc.2 he
    exact Prod.ext (congrArg fromGI e₁) (congrArg fromGI e₂)

/-- The formal eta coefficients multiply at coprime indices. -/
theorem eta_coeff_coprime {m n : ℕ} (hmn : m.Coprime n) :
    coeff (m*n) etaQ = coeff m etaQ * coeff n etaQ := by
  by_cases hm : m = 0
  · subst m
    rw [zero_mul, eta_coeff_even (n := 0) (by decide), zero_mul]
  · have h := theta_mul_of_coprime hmn hm
    rw [← eta_coeff_eq_theta, ← eta_coeff_eq_theta, ← eta_coeff_eq_theta] at h
    exact_mod_cast h

#print axioms eta_coeff_coprime

/-- The arithmetic function with the formal eta coefficients. -/
noncomputable def etaArithmetic : ArithmeticFunction ℤ :=
  ⟨fun n => coeff n etaQ, eta_coeff_even (n := 0) (by decide)⟩

theorem eta_coeff_one : coeff 1 etaQ = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using eta_coeff_inert_even 3 0 (by decide)

theorem eta_isMultiplicative : etaArithmetic.IsMultiplicative :=
  ⟨eta_coeff_one, fun h => eta_coeff_coprime h⟩

private theorem trace_inert {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) : traceAt p = 0 := by
  rw [trace_eq_char_sum (by omega : p ≠ 2)]
  let χ (x : ZMod p) := quadraticChar (ZMod p) (x^3-x)
  change -(∑ x : ZMod p, χ x) = 0
  have hneg : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp
  let e : ZMod p ≃ ZMod p := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have hsym : (∑ x : ZMod p, χ x) = -(∑ x : ZMod p, χ x) := by
    calc
      _ = ∑ x : ZMod p, χ (-(x : ZMod p)) := (Equiv.sum_comp e χ).symm
      _ = ∑ x : ZMod p, -χ x := by
        apply Finset.sum_congr rfl
        intro x _
        have hr : (-x)^3 - (-x) = -(x^3-x) := by ring
        dsimp only [χ]
        rw [hr, neg_eq_neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = _ := Finset.sum_neg_distrib χ
  omega

noncomputable def etaPrimeSeries (p : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff (p^k) etaQ

noncomputable def goodDenominator (p : ℕ) [NeZero p] : PowerSeries ℤ :=
  1 - C (traceAt p) * X + C (p : ℤ) * X^2

private theorem goodDenominator_const (p : ℕ) [NeZero p] :
    constantCoeff (goodDenominator p) = (1 : ℤ) := by simp [goodDenominator]

private noncomputable def geom (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (a^·)

private theorem linear_mul_geom (a : ℂ) : (1 - C a * X) * geom a = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  have hX : (X : PowerSeries ℂ) = X^1 := (pow_one _).symm
  nth_rw 1 [hX]
  rw [coeff_X_pow_mul']
  cases n
  · simp [geom, coeff_one]
  · simp [geom, coeff_one, pow_succ']

private theorem good_mul_eta_split (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    goodDenominator p * etaPrimeSeries p = 1 := by
  obtain ⟨a,b,hab,hab',hcoeff⟩ := eta_coeff_split_powers p hp
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hprim : PowerSeries.map f (etaPrimeSeries p) = geom a * geom b := by
    ext k
    rw [PowerSeries.coeff_map,etaPrimeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simpa [f,geom] using hcoeff k
  have hpoly : PowerSeries.map f (goodDenominator p) = (1-C a*X)*(1-C b*X) := by
    simp only [goodDenominator, map_add, map_sub, map_one, map_mul, map_pow,
      PowerSeries.map_C, PowerSeries.map_X]
    have h1 : C (f (traceAt p)) = C a + C b := by rw [← map_add, hab]; rfl
    have h2 : C (f (p : ℤ)) = C a * C b := by rw [← map_mul, hab']; simp [f]
    rw [h1,h2]
    ring
  apply PowerSeries.map_injective (f := f) (Int.cast_injective (α := ℂ))
  rw [map_mul,hprim,hpoly,map_one]
  calc
    _ = ((1 - C a * X) * geom a) * ((1 - C b * X) * geom b) := by ring
    _ = _ := by rw [linear_mul_geom,linear_mul_geom,mul_one]

private theorem inert_recurrence (p k : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    coeff (p^(k+2)) etaQ + (p : ℤ)*coeff (p^k) etaQ = 0 := by
  rcases Nat.even_or_odd k with he | ho
  · have ⟨j,hj⟩ := he
    rw [show k = 2*j by omega, show 2*j+2 = 2*(j+1) by omega,
      eta_coeff_inert_even p (j+1) hp, eta_coeff_inert_even p j hp, pow_succ]
    ring
  · have ⟨j,hj⟩ := ho
    rw [hj, show 2*j+1+2 = 2*(j+1)+1 by omega,
      eta_coeff_inert_odd p (j+1) hp, eta_coeff_inert_odd p j hp, mul_zero, add_zero]

private theorem good_mul_eta_inert (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    goodDenominator p * etaPrimeSeries p = 1 := by
  unfold goodDenominator
  rw [trace_inert hp, map_zero, zero_mul, sub_zero, add_mul, one_mul, mul_assoc]
  ext n
  rw [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_one]
  rcases n with _ | _ | n
  · simp [etaPrimeSeries,eta_coeff_one]
  · simpa [etaPrimeSeries] using eta_coeff_inert_odd p 0 hp
  · simpa [etaPrimeSeries, Nat.add_comm n 2] using inert_recurrence p n hp

/-- At every odd prime, the eta coefficients have the reciprocal of the
quadratic polynomial with trace from the point count. -/
theorem etaPrimeSeries_odd (p : ℕ) [Fact p.Prime] (h : p ≠ 2) :
    etaPrimeSeries p = PowerSeries.invOfUnit (goodDenominator p) 1 := by
  let f := goodDenominator p
  let g := PowerSeries.invOfUnit f 1
  have hf : f * g = 1 := PowerSeries.mul_invOfUnit f 1 (goodDenominator_const p)
  have he : f * etaPrimeSeries p = 1 := by
    have hp := (Fact.out : p.Prime).eq_two_or_odd
    have hh : p%4 = 1 ∨ p%4 = 3 := by
      rcases hp with hh|hh
      · contradiction
      · omega
    exact hh.elim (good_mul_eta_split p) (good_mul_eta_inert p)
  change _ = g
  calc
    etaPrimeSeries p = (g*f) * etaPrimeSeries p := by rw [mul_comm g f,hf,one_mul]
    _ = g := by rw [mul_assoc,he,mul_one]

/-- At 2, the eta prime-power series is the unit series. -/
theorem etaPrimeSeries_two : etaPrimeSeries 2 = 1 := by
  ext k
  cases k with
  | zero => simp [etaPrimeSeries,eta_coeff_one,coeff_one]
  | succ k =>
    have h : Even (2^(k+1)) := by
      rw [pow_succ']
      exact ⟨2^k, by ring⟩
    simp [etaPrimeSeries,eta_coeff_even h,coeff_one]

#print axioms eta_isMultiplicative
#print axioms etaPrimeSeries_odd
#print axioms etaPrimeSeries_two

end H2Curve32GaussianEuler
