import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
Split-prime trace calculations for the conductor-32 curve y² = x³ - x.
-/

open Finset
open scoped BigOperators

namespace H2Curve32Split

def traceAt (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card

theorem trace_eq_char_sum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    traceAt p = -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)) := by
  let rhs (x : ZMod p) := x ^ 3 - x
  have hc : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = rhs xy.1)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = rhs x)).card := by
    simp only [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsqrt (u : ZMod p) :
      ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = u)).card : ℤ) =
      quadraticChar (ZMod p) u + 1 := by
    have he : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = u)) =
        {y : ZMod p | y ^ 2 = u}.toFinset := by
      ext y
      simp
    rw [he]
    exact quadraticChar_card_sqrts hchar u
  change (p : ℤ) - ↑(Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = rhs xy.1)).card = _
  rw [hc, Nat.cast_sum]
  simp only [hsqrt, rhs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ZMod.card, mul_one]
  ring

private theorem sum_pow_zmod {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    (∑ x : ZMod p, x ^ n) = if p - 1 ∣ n then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero (a := x)
  calc
    (∑ x : ZMod p, x ^ n) = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ n := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ,
        sum_singleton, zero_pow hn.ne', add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ n : ZMod p) := by
      simp only [← hmap, sum_map, Function.Embedding.coeFn_mk, φ]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) n

/-- An exact reduction of the split-prime integer trace modulo p to a signed
central binomial coefficient. No modularity assumption enters. -/
theorem split_trace_mod_prime (k : ℕ) [Fact (4 * k + 1).Prime] :
    (traceAt (4 * k + 1) : ZMod (4 * k + 1)) =
      (-1 : ZMod (4 * k + 1)) ^ k * ((2 * k).choose k : ZMod (4 * k + 1)) := by
  let K := ZMod (4 * k + 1)
  have hk : 0 < k := by
    have h := (Fact.out : (4 * k + 1).Prime).one_lt
    omega
  have hp2 : 4 * k + 1 ≠ 2 := by omega
  have hchar : ringChar K ≠ 2 := by dsimp [K]; rwa [ZMod.ringChar_zmod_n]
  have hpow (x : K) : (quadraticChar K x : K) = x ^ (2 * k) := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar]
    have hcard : Fintype.card K = 4 * k + 1 := ZMod.card _
    rw [hcard, show (4 * k + 1) / 2 = 2 * k by omega]
  have hdiv {j : ℕ} (hj : j ∈ range (2 * k + 1)) :
      4 * k ∣ 2 * k + 2 * j ↔ j = k := by
    constructor
    · intro hd
      have hlow : 4 * k ≤ 2 * k + 2 * j := Nat.le_of_dvd (by omega) hd
      have hhigh : (2 * k + 2 * j) / (4 * k) < 2 := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).2
        have := mem_range.mp hj
        omega
      have hpos : 0 < (2 * k + 2 * j) / (4 * k) := Nat.div_pos hlow (by omega)
      have hd' := Nat.mul_div_cancel' hd
      rw [show (2 * k + 2 * j) / (4 * k) = 1 by omega, mul_one] at hd'
      omega
    · intro hjk
      subst j
      rw [show 2 * k + 2 * k = 4 * k by omega]
  let c (j : ℕ) : K := (-1 : K) ^ (2 * k - j) * ((2 * k).choose j : K)
  have hsum : (∑ x : K, (x ^ 3 - x) ^ (2 * k)) = -c k := by
    calc
      _ = ∑ x : K, ∑ j ∈ range (2 * k + 1), x ^ (2 * k + 2 * j) * c j := by
        apply sum_congr rfl
        intro x _
        rw [show x ^ 3 - x = x * (x ^ 2 + -1) by ring, mul_pow, add_pow, Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [c]
        rw [← pow_mul, pow_add]
        ring
      _ = ∑ j ∈ range (2 * k + 1), (∑ x : K, x ^ (2 * k + 2 * j)) * c j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = -c k := by
        rw [Finset.sum_eq_single k]
        · rw [sum_pow_zmod (by omega : 0 < 2 * k + 2 * k),
            show 4 * k + 1 - 1 = 4 * k by omega,
            if_pos ((hdiv (mem_range.mpr (by omega))).mpr rfl), neg_one_mul]
        · intro j hj hjk
          rw [sum_pow_zmod (by omega : 0 < 2 * k + 2 * j),
            show 4 * k + 1 - 1 = 4 * k by omega, if_neg (by simpa only [hdiv hj] using hjk),
            zero_mul]
        · intro h
          exact (h (mem_range.mpr (by omega))).elim
  change (traceAt (4 * k + 1) : K) = _
  rw [trace_eq_char_sum hp2, Int.cast_neg, Int.cast_sum]
  change -(∑ x : K, (quadraticChar K (x ^ 3 - x) : K)) = _
  have he : (∑ x : K, (quadraticChar K (x ^ 3 - x) : K)) =
      ∑ x : K, (x ^ 3 - x) ^ (2 * k) := Finset.sum_congr rfl fun x _ => hpow _
  rw [he, hsum, neg_neg]
  simp only [c, show 2 * k - k = k by omega]

#print axioms split_trace_mod_prime

private noncomputable def phi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private theorem phi_sq (p : ℕ) [Fact p.Prime] : phi p ^ 2 = 1 :=
  ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one

private theorem phi_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : phi p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from
    Int.cast_injective)).2
    (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

private theorem char_eq_of_generator {F : Type} [Field F] {χ ψ : MulChar F ℂ} {g : Fˣ}
    (hg : ∀ u : Fˣ, u ∈ Submonoid.powers g) (h : χ (g : F) = ψ (g : F)) : χ = ψ := by
  apply MulChar.ext
  intro u
  obtain ⟨n, hn⟩ := hg u
  have hpow : (g : F) ^ n = (u : F) := by
    exact_mod_cast hn
  rw [← hpow, map_pow, map_pow, h]

private theorem exists_quartic_root {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = phi p := by
  have hdvd : 4 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hdvd Complex.isPrimitiveRoot_I
  have hpow4 : χ ^ 4 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  have hχ₂ : χ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    simp [hχ] at this
  have hχ₂sq : (χ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hpow4
  have hφ := phi_ne_one (p := p) (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hχg : (χ ^ 2) (g : ZMod p) = -1 := by
    have hsq : ((χ ^ 2) (g : ZMod p)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, hχ₂sq, MulChar.one_apply_coe]
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro h
    apply hχ₂
    exact char_eq_of_generator hg (by simpa only [MulChar.one_apply_coe] using h)
  have hφg : phi p (g : ZMod p) = -1 := by
    have hsq : (phi p (g : ZMod p)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, phi_sq, MulChar.one_apply_coe]
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro h
    apply hφ
    exact char_eq_of_generator hg (by simpa only [MulChar.one_apply_coe] using h)
  exact ⟨χ, hχ, char_eq_of_generator hg (hχg.trans hφg.symm)⟩

private theorem phi_mul_quartic {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ^ 2 = phi p) : phi p * χ = χ⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [mul_assoc, ← pow_two, hχ, ← pow_two, phi_sq]

/-- At every split prime, the point-count trace is the negative sum of a
quartic Jacobi sum and its inverse-character partner. Their product is p. -/
theorem split_trace_jacobi {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = phi p ∧
      (traceAt p : ℂ) = -(jacobiSum χ (phi p) + jacobiSum χ⁻¹ (phi p)) ∧
      jacobiSum χ (phi p) * jacobiSum χ⁻¹ (phi p) = (p : ℂ) := by
  classical
  obtain ⟨χ, hχOrder, hχ⟩ := exists_quartic_root hp
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsign : phi p (-1) = 1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
    have hq := (quadraticChar_one_iff_isSquare (show (-1 : ZMod p) ≠ 0 by simp)).2 hsq
    change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = 1
    rw [hq, Int.cast_one]
  let B (y : ZMod p) : ℂ := χ y * phi p (1 - y)
  have hterm (x : ZMod p) : (quadraticChar (ZMod p) (x ^ 3 - x) : ℂ) = B (x ^ 2) := by
    change phi p (x ^ 3 - x) = _
    have hx : χ (x ^ 2) = phi p x := by rw [map_pow, ← MulChar.pow_apply' _ two_ne_zero, hχ]
    rw [show x ^ 3 - x = (x * (-1)) * (1 - x ^ 2) by ring, map_mul, map_mul,
      hsign, mul_one]
    simp only [B, hx]
  have hcard (y : ZMod p) :
      ((univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℂ) = phi p y + 1 := by
    have he : (univ.filter (fun x : ZMod p => x ^ 2 = y)) =
        {x : ZMod p | x ^ 2 = y}.toFinset := by ext x; simp
    rw [he]
    change (({x : ZMod p | x ^ 2 = y}.toFinset.card : ℕ) : ℂ) =
      (quadraticChar (ZMod p) y : ℂ) + 1
    exact_mod_cast (quadraticChar_card_sqrts hchar y)
  have hsum : (∑ x : ZMod p, B (x ^ 2)) =
      jacobiSum χ (phi p) + jacobiSum χ⁻¹ (phi p) := by
    rw [← Finset.sum_fiberwise' (univ : Finset (ZMod p)) (fun x : ZMod p => x ^ 2) B]
    have hprod := phi_mul_quartic hχ
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, add_mul, one_mul, sum_add_distrib, B]
    rw [add_comm]
    unfold jacobiSum
    congr 1
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc, ← MulChar.mul_apply, hprod]
  refine ⟨χ, hχOrder, hχ, ?_, ?_⟩
  · rw [trace_eq_char_sum hp2, Int.cast_neg, Int.cast_sum]
    simp_rw [hterm]
    rw [hsum]
  · have hχne : χ ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hχOrder
      omega
    have hprod : χ * phi p ≠ 1 := by
      rw [mul_comm, phi_mul_quartic hχ, inv_ne_one]
      exact hχne
    have hsep : ringChar ℂ ≠ ringChar (ZMod p) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
      exact (Fact.out : p.Prime).ne_zero.symm
    have hi : (phi p)⁻¹ = phi p :=
      ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
    simpa only [hi, ZMod.card] using
      jacobiSum_mul_jacobiSum_inv hsep hχne (phi_ne_one hp2) hprod

#print axioms split_trace_jacobi

private theorem quartic_value_gaussian {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ = 4) (x : ZMod p) :
    ∃ a b : ℤ, χ x = (a : ℂ) + (b : ℂ) * Complex.I := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, 0, by simp [MulChar.map_zero]⟩
  have hp4 : χ ^ 4 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  obtain ⟨j, hj, hjx⟩ := MulChar.exists_apply_eq_pow hp4 Complex.isPrimitiveRoot_I hx
  interval_cases j
  · exact ⟨1, 0, by simpa using hjx⟩
  · exact ⟨0, 1, by simpa using hjx⟩
  · exact ⟨-1, 0, by simpa [Complex.I_sq] using hjx⟩
  · exact ⟨0, -1, by simpa [pow_succ, Complex.I_sq] using hjx⟩

private theorem jacobi_gaussian {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ = 4) :
    ∃ a b : ℤ, jacobiSum χ (phi p) = (a : ℂ) + (b : ℂ) * Complex.I := by
  have h x := quartic_value_gaussian hχ x
  choose a b hab using h
  let c (x : ZMod p) := quadraticChar (ZMod p) (1 - x)
  refine ⟨∑ x, a x * c x, ∑ x, b x * c x, ?_⟩
  unfold jacobiSum
  simp only [Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change χ x * (c x : ℂ) = (a x : ℂ) * (c x : ℂ) + ((b x : ℂ) * (c x : ℂ)) * Complex.I
  rw [hab]
  ring

private theorem inv_quartic_value_conj {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ = 4) (x : ZMod p) : χ⁻¹ x = starRingEnd ℂ (χ x) := by
  by_cases hx : x = 0
  · subst x
    rw [MulChar.map_zero, MulChar.map_zero, map_zero]
  have ho : χ ^ 4 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  have hp : (χ x) ^ 4 = 1 := by
    rw [← MulChar.pow_apply' _ (by decide : (4 : ℕ) ≠ 0), ho, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hn := Complex.norm_eq_one_of_pow_eq_one hp (by decide : (4 : ℕ) ≠ 0)
  rw [MulChar.inv_apply_eq_inv']
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- An exact sum-of-two-squares description of the split-prime trace.
The primary Gaussian normalization required to identify the eta coefficient
is a separate step. -/
theorem split_trace_sum_two_squares {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = (p : ℤ) ∧ traceAt p = 2 * a := by
  obtain ⟨χ, hχ, _, htrace, hnorm⟩ := split_trace_jacobi hp
  obtain ⟨a, b, hab⟩ := jacobi_gaussian hχ
  have hconj : jacobiSum χ⁻¹ (phi p) = starRingEnd ℂ (jacobiSum χ (phi p)) := by
    simp only [jacobiSum, map_sum, map_mul, inv_quartic_value_conj hχ]
    apply Finset.sum_congr rfl
    intro x _
    change _ * ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ) =
      _ * starRingEnd ℂ ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ)
    rw [map_intCast]
  rw [hconj, hab] at htrace hnorm
  refine ⟨-a, b, ?_, ?_⟩
  · have hre := congrArg Complex.re hnorm
    simp [Complex.mul_re, Complex.add_re, Complex.add_im] at hre
    have hexact : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (p : ℝ) := by nlinarith
    norm_cast at hexact ⊢
    simpa using hexact
  · have hre := congrArg Complex.re htrace
    simp [Complex.add_re, Complex.mul_re] at hre
    have hh : (traceAt p : ℝ) = 2 * (-(a : ℝ)) := by linarith
    exact_mod_cast hh

#print axioms split_trace_sum_two_squares

/-- For split primes above 16, an integer in the Hasse interval equals the
curve trace as soon as it has the signed binomial residue. -/
theorem split_match_of_binomial_residue (k : ℕ) [Fact (4 * k + 1).Prime]
    (hp : 16 < 4 * k + 1) (a : ℤ)
    (hBound : a ^ 2 ≤ 4 * ((4 * k + 1 : ℕ) : ℤ))
    (hResidue : (a : ZMod (4 * k + 1)) =
      (-1 : ZMod (4 * k + 1)) ^ k * ((2 * k).choose k : ZMod (4 * k + 1))) :
    a = traceAt (4 * k + 1) := by
  let p : ℕ := 4 * k + 1
  let t : ℤ := traceAt p
  have hp4 : p % 4 = 1 := by dsimp [p]; omega
  have hpZ : (16 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have haBound : a ^ 2 ≤ 4 * (p : ℤ) := hBound
  obtain ⟨u, v, huv, ht⟩ := split_trace_sum_two_squares hp4
  have htBound : t ^ 2 ≤ 4 * (p : ℤ) := by
    change (traceAt p) ^ 2 ≤ _
    rw [ht]
    nlinarith [sq_nonneg v]
  have hCong : (a : ZMod p) = (t : ZMod p) :=
    hResidue.trans (split_trace_mod_prime k).symm
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a t p).mp hCong
  change a = t
  by_contra hne
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hd
    exact hne (sub_eq_zero.mp hd).symm
  have hd2 : 1 ≤ d ^ 2 := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · nlinarith [mul_nonneg (show 0 ≤ -d - 1 by omega) (show 0 ≤ -d + 1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ d + 1 by omega)]
  have hlo : (p : ℤ) ^ 2 ≤ (t - a) ^ 2 := by
    rw [hd, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg (p : ℤ)) hd2
  have hup : (t - a) ^ 2 ≤ 16 * (p : ℤ) := by
    nlinarith [sq_nonneg (t + a)]
  have hgt : 16 * (p : ℤ) < (p : ℤ) ^ 2 := by
    nlinarith [mul_pos (show (0 : ℤ) < p by omega) (show (0 : ℤ) < (p : ℤ) - 16 by omega)]
  exact (not_lt_of_ge (hlo.trans hup)) hgt

#print axioms split_match_of_binomial_residue


private theorem phi_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) : phi p (-1) = 1 := by
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hq := (quadraticChar_one_iff_isSquare (show (-1 : ZMod p) ≠ 0 by simp)).2 hsq
  change (quadraticChar (ZMod p) (-1) : ℂ) = 1
  rw [hq, Int.cast_one]

private theorem phi_two_eq_pow (k : ℕ) [Fact (4 * k + 1).Prime] :
    phi (4 * k + 1) 2 = (-1 : ℂ) ^ k := by
  have hchar : ringChar (ZMod (4 * k + 1)) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_two (F := ZMod (4 * k + 1)) hchar
  rw [ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight] at h
  change (quadraticChar (ZMod (4 * k + 1)) 2 : ℂ) = _
  rw [h, if_neg (by omega : (4 * k + 1) % 2 ≠ 0)]
  by_cases hk : Even k
  · have hm : (4 * k + 1) % 8 = 1 := by rw [Nat.even_iff] at hk; omega
    rw [if_pos (Or.inl hm), Int.cast_one, hk.neg_one_pow]
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    have hm : (4 * k + 1) % 8 = 5 := by rw [Nat.odd_iff] at ho; omega
    rw [if_neg (by omega), Int.cast_neg, Int.cast_one, ho.neg_one_pow]

private theorem quartic_neg_one_eq_pow (k : ℕ) [Fact (4 * k + 1).Prime]
    {χ : MulChar (ZMod (4 * k + 1)) ℂ} (hχ : χ ^ 2 = phi (4 * k + 1)) :
    χ (-1) = (-1 : ℂ) ^ k := by
  let F := ZMod (4 * k + 1)
  have hk : 0 < k := by
    have h := (Fact.out : (4 * k + 1).Prime).one_lt
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hOrder : orderOf g = 4 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun u => mem_powers_iff_mem_zpowers.mp (hg u)),
      Nat.card_eq_fintype_card, Fintype.card_units]
    have hc : Fintype.card F = 4 * k + 1 := ZMod.card _
    rw [hc]
    omega
  have hpow : ((g : F) ^ (2 * k)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * k * 2 = 4 * k by omega]
    have he : g ^ (4 * k) = 1 := by simpa only [hOrder] using pow_orderOf_eq_one g
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Fˣ => (u : F)) he
  have hNot : (g : F) ^ (2 * k) ≠ 1 := by
    intro he
    have he' : g ^ (2 * k) = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he
    have hd := orderOf_dvd_of_pow_eq_one he'
    rw [hOrder] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hArg := (sq_eq_one_iff.mp hpow).resolve_left hNot
  have hφg : phi (4 * k + 1) (g : F) = -1 := by
    have hsq : (phi (4 * k + 1) (g : F)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, phi_sq, MulChar.one_apply_coe]
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro h
    apply phi_ne_one (p := 4 * k + 1) (by omega)
    exact char_eq_of_generator hg (by simpa only [MulChar.one_apply_coe] using h)
  change χ (-1 : F) = _
  rw [← hArg, map_pow, pow_mul, ← MulChar.pow_apply_coe, hχ, hφg]

private noncomputable def summand {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (x : ZMod p) : ℂ :=
  χ x * phi p (1 - x)

private theorem summand_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ^ 2 = phi p) : summand χ (-1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  rw [summand, show (1 : ZMod (4 * k + 1)) - (-1) = 2 by ring,
    quartic_neg_one_eq_pow k hχ, phi_two_eq_pow, ← mul_pow]
  simp

private theorem summand_inv {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ^ 2 = phi p) {x : ZMod p} (hx : x ≠ 0) :
    summand χ x⁻¹ = summand χ x := by
  have hArg : 1 - x⁻¹ = (-(1 - x)) * x⁻¹ := by field_simp [hx]; ring
  have hinvφ : (phi p)⁻¹ = phi p :=
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
  have hmul : χ⁻¹ * phi p = χ := by rw [← hχ, pow_two, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [summand, summand, hArg, map_mul, neg_eq_neg_one_mul, map_mul,
    phi_neg_one hp, one_mul, ← MulChar.inv_apply', ← MulChar.inv_apply', hinvφ,
    mul_left_comm, ← MulChar.mul_apply, hmul, mul_comm]

#print axioms summand_neg_one
#print axioms summand_inv

private theorem coords_unique {z : ℂ} {a b c d : ℤ}
    (h₁ : z = (a : ℂ) + (b : ℂ) * Complex.I)
    (h₂ : z = (c : ℂ) + (d : ℂ) * Complex.I) : a = c ∧ b = d := by
  have he := h₁.symm.trans h₂
  constructor
  · have h := congrArg Complex.re he
    simp [Complex.add_re, Complex.mul_re] at h
    exact_mod_cast h
  · have h := congrArg Complex.im he
    simp [Complex.add_im, Complex.mul_im] at h
    exact_mod_cast h

private theorem summand_odd_coords {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ = 4) {x : ZMod p} (hx : x ≠ 0) (hx1 : x ≠ 1)
    {a b : ℤ} (hab : summand χ x = (a : ℂ) + (b : ℂ) * Complex.I) :
    (a + b) % 2 = 1 := by
  have hχ₄ : χ ^ 4 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  have hX : (χ x) ^ 4 = 1 := by
    rw [← MulChar.pow_apply' _ (by decide : (4 : ℕ) ≠ 0), hχ₄,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hY : (phi p (1 - x)) ^ 2 = 1 := by
    rw [← MulChar.pow_apply' _ two_ne_zero, phi_sq,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx1.symm))]
  have hB : (summand χ x) ^ 4 = 1 := by
    rw [summand, mul_pow, hX, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hY]
    norm_num
  have hNorm := Complex.norm_eq_one_of_pow_eq_one hB (by decide : (4 : ℕ) ≠ 0)
  have hSq := Complex.normSq_eq_norm_sq (summand χ x)
  rw [hNorm, one_pow, hab] at hSq
  have hReal : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by
    simpa [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, pow_two] using hSq
  have hInt : a ^ 2 + b ^ 2 = 1 := by exact_mod_cast hReal
  have hCast := congrArg (Int.castRingHom (ZMod 2)) hInt
  simp only [map_add, map_pow, map_one] at hCast
  have hid : ∀ t : ZMod 2, t ^ 2 = t := by decide
  change (a : ZMod 2)^2 + (b : ZMod 2)^2 = 1 at hCast
  rw [hid, hid, ← Int.cast_add] at hCast
  exact (ZMod.intCast_eq_intCast_iff' (a + b) 1 2).mp (by simpa using hCast)

private theorem inverse_sum_zero {p n : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hmem : ∀ x : ZMod p, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1)
    (f : ZMod p → ZMod n) (hf : ∀ x ∈ S, f x + f x⁻¹ = 0) :
    (∑ x ∈ S, f x) = 0 := by
  refine Finset.sum_involution (fun x _ => x⁻¹) hf ?_ ?_ ?_
  · intro x hx _ he
    obtain ⟨hx0, hx1, hxn⟩ := (hmem x).1 hx
    have hsq : x ^ 2 = 1 := by
      calc
        x ^ 2 = x * x⁻¹ := by rw [he, pow_two]
        _ = 1 := mul_inv_cancel₀ hx0
    exact (sq_eq_one_iff.mp hsq).elim hx1 hxn
  · intro x hx
    obtain ⟨hx0, hx1, hxn⟩ := (hmem x).1 hx
    refine (hmem _).2 ⟨inv_ne_zero hx0, ?_, ?_⟩
    · intro he
      apply hx1
      simpa using congrArg Inv.inv he
    · intro he
      apply hxn
      simpa using congrArg Inv.inv he
  · intro x hx
    exact inv_inv x

/-- The arithmetic sign of the level-32 Jacobi sum. Its negative has odd
real coordinate, even imaginary coordinate, and coordinate sum 1 mod 4. -/
theorem jacobi_primary_coordinates {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (hχOrder : orderOf χ = 4) (hχ : χ ^ 2 = phi p) :
    ∃ a b : ℤ, jacobiSum χ (phi p) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 3 := by
  classical
  let F := ZMod p
  let S : Finset F := ((univ.erase 0).erase 1).erase (-1)
  have hS (x : F) : x ∈ S ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
    simp only [S, Finset.mem_erase, mem_univ, and_true]
    tauto
  have hchar : ringChar F ≠ 2 := by dsimp [F]; rw [ZMod.ringChar_zmod_n]; omega
  have hMinus : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  have hMinusMem : (-1 : F) ∈ (univ.erase 0).erase 1 := by simp [hMinus]
  have hOneMem : (1 : F) ∈ univ.erase 0 := by simp
  have hCount : S.card = p - 3 := by
    simp only [S, card_erase_of_mem hMinusMem, card_erase_of_mem hOneMem,
      card_erase_of_mem (mem_univ (0 : F)), card_univ]
    have hc : Fintype.card F = p := ZMod.card _
    rw [hc]
    omega
  have hSum (f : F → ℤ) :
      ∑ x : F, f x = (∑ x ∈ S, f x) + f (-1) + f 1 + f 0 := by
    dsimp [S]
    rw [Finset.sum_erase_add _ _ hMinusMem, Finset.sum_erase_add _ _ hOneMem,
      Finset.sum_erase_add _ _ (mem_univ (0 : F))]
  have hG (x : F) : ∃ a b : ℤ, summand χ x = (a : ℂ) + (b : ℂ) * Complex.I := by
    obtain ⟨a, b, hab⟩ := quartic_value_gaussian hχOrder x
    let q := quadraticChar F (1 - x)
    refine ⟨a * q, b * q, ?_⟩
    change χ x * (q : ℂ) = _
    rw [hab]
    push_cast
    ring
  choose u v huv using hG
  have hzero : u 0 = 0 ∧ v 0 = 0 :=
    coords_unique (huv 0) (by simp [summand, MulChar.map_zero])
  have hone : u 1 = 0 ∧ v 1 = 0 :=
    coords_unique (huv 1) (by simp [summand, phi, MulChar.map_zero])
  have hminus : u (-1) = 1 ∧ v (-1) = 0 :=
    coords_unique (huv (-1)) (by simp [summand_neg_one hp hχ])
  have hinv (x : F) (hx : x ∈ S) : u x⁻¹ = u x ∧ v x⁻¹ = v x :=
    coords_unique ((summand_inv hp hχ ((hS x).1 hx).1).symm.trans (huv x⁻¹)) (huv x)
  have hUcancel := inverse_sum_zero hS (fun x => (u x : ZMod 2)) (by
    intro x hx
    rw [(hinv x hx).1, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul])
  have hVcancel := inverse_sum_zero hS (fun x => (v x : ZMod 2)) (by
    intro x hx
    rw [(hinv x hx).2, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul])
  have hU2 : ((∑ x : F, u x : ℤ) : ZMod 2) = 1 := by
    rw [hSum u, hzero.1, hone.1, hminus.1, add_zero, add_zero, Int.cast_add, Int.cast_sum,
      hUcancel]
    norm_num
  have hV2 : ((∑ x : F, v x : ℤ) : ZMod 2) = 0 := by
    rw [hSum v, hzero.2, hone.2, hminus.2, add_zero, add_zero, add_zero, Int.cast_sum]
    exact hVcancel
  let w (x : F) := u x + v x
  have hWcancel := inverse_sum_zero hS (fun x => (w x : ZMod 4) - 1) (by
    intro x hx
    obtain ⟨hx0, hx1, _⟩ := (hS x).1 hx
    have hodd : w x % 2 = 1 := summand_odd_coords hχOrder hx0 hx1 (huv x)
    change (w x : ZMod 4) - 1 + ((w x⁻¹ : ZMod 4) - 1) = 0
    have he : w x⁻¹ = w x := by dsimp [w]; rw [(hinv x hx).1, (hinv x hx).2]
    rw [he]
    calc
      _ = ((2 * (w x - 1) : ℤ) : ZMod 4) := by push_cast; ring
      _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 ⟨(w x - 1) / 2, by omega⟩)
  have hWsum : (∑ x ∈ S, (w x : ZMod 4)) = (S.card : ZMod 4) := by
    apply sub_eq_zero.mp
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] using hWcancel
  have hW4 : ((∑ x : F, w x : ℤ) : ZMod 4) = 3 := by
    rw [hSum w, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_sum, hWsum, hCount]
    dsimp [w]
    rw [hminus.1, hminus.2, hone.1, hone.2, hzero.1, hzero.2]
    have hge : 3 ≤ p := by
      have hh := (Fact.out : p.Prime).one_lt
      omega
    rw [Nat.cast_sub hge]
    have hp' : (p : ZMod 4) = 1 := by
      obtain ⟨k, he⟩ : ∃ k : ℕ, p = 4 * k + 1 := ⟨p / 4, by omega⟩
      rw [he]
      push_cast
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    rw [hp']
    decide
  let a : ℤ := ∑ x : F, u x
  let b : ℤ := ∑ x : F, v x
  have hJ : jacobiSum χ (phi p) = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [a, b]
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact huv x
  have ha : a % 2 = 1 := (ZMod.intCast_eq_intCast_iff' a 1 2).1 (by change ((∑ x : F, u x : ℤ) : ZMod 2) = 1; exact hU2)
  have hb : b % 2 = 0 := (ZMod.intCast_eq_intCast_iff' b 0 2).1 (by change ((∑ x : F, v x : ℤ) : ZMod 2) = 0; exact hV2)
  have hab : (a + b) % 4 = 3 := by
    apply (ZMod.intCast_eq_intCast_iff' (a + b) 3 4).1
    rw [← Finset.sum_add_distrib]
    simpa [w] using hW4
  exact ⟨a, b, hJ, ha, hb, hab⟩

#print axioms jacobi_primary_coordinates
/-- The primary lattice condition used by the level-32 weighted theta series. -/
def Primary (a b : ℤ) : Prop := a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1

instance (a b : ℤ) : Decidable (Primary a b) := by unfold Primary; infer_instance

/-- Reindex the lattice in (2.3) of Huber–Liu–McLaughlin–Ye–Yuan–Zhang. -/
theorem primary_iff_theta_lattice (a b : ℤ) :
    Primary a b ↔ ∃ m n : ℤ, a = 2 * m - 2 * n + 1 ∧ b = 2 * m + 2 * n := by
  unfold Primary
  constructor
  · intro h
    refine ⟨(a + b - 1) / 4, (b - a + 1) / 4, ?_, ?_⟩ <;> omega
  · rintro ⟨m, n, rfl, rfl⟩
    omega

private theorem eq_zero_of_even_dvd_odd_of_bound {p x : ℤ} (hp : 0 < p) (hpOdd : p % 2 = 1)
    (hx : x % 2 = 0) (hb : |x| ≤ p) (hd : p ∣ x) : x = 0 := by
  obtain ⟨q, rfl⟩ := hd
  rw [abs_mul, abs_of_pos hp] at hb
  have hq : |q| ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using hb) hp
  have hinterval := abs_le.mp hq
  have hcases : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases hcases with h | h | h
  · rw [h, mul_neg_one] at hx
    omega
  · simp [h]
  · rw [h, mul_one] at hx
    omega

/-- At odd prime norm, primary Gaussian representations are unique up to
conjugation. -/
theorem primary_norm_unique {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a b c d : ℤ} (hab : Primary a b) (hcd : Primary c d)
    (h₁ : a ^ 2 + b ^ 2 = (p : ℤ)) (h₂ : c ^ 2 + d ^ 2 = (p : ℤ)) :
    c = a ∧ (d = b ∨ d = -b) := by
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpOdd : (p : ℤ) % 2 = 1 := by omega
  have hProd : (a * d - b * c) * (a * d + b * c) = (p : ℤ) * (a ^ 2 - c ^ 2) := by
    linear_combination a ^ 2 * h₂ - c ^ 2 * h₁
  have hDiv : (p : ℤ) ∣ (a * d - b * c) * (a * d + b * c) := ⟨_, hProd⟩
  have hPrime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have habEven : Even b := Int.even_iff.mpr hab.2.1
  have hcdEven : Even d := Int.even_iff.mpr hcd.2.1
  have ht1 : (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * h₂ + (p : ℤ) * h₁
  have ht2 : (a * d + b * c) ^ 2 + (a * c - b * d) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * h₂ + (p : ℤ) * h₁
  have hz : a * d - b * c = 0 ∨ a * d + b * c = 0 := by
    rcases hPrime.dvd_mul.mp hDiv with h | h
    · left
      apply eq_zero_of_even_dvd_odd_of_bound hp0 hpOdd
        (Int.even_iff.mp ((hcdEven.mul_left a).sub (habEven.mul_right c))) _ h
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (a * c + b * d)]) hp0.le
    · right
      apply eq_zero_of_even_dvd_odd_of_bound hp0 hpOdd
        (Int.even_iff.mp ((hcdEven.mul_left a).add (habEven.mul_right c))) _ h
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (a * c - b * d)]) hp0.le
  have haSq : a ^ 2 = c ^ 2 := by
    have hz' : (p : ℤ) * (a ^ 2 - c ^ 2) = 0 := by
      rw [← hProd]
      rcases hz with h | h <;> simp [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hp0.ne')
  have hbSq : b ^ 2 = d ^ 2 := by linarith
  have haOr : c = a ∨ c = -a := by
    have h : (c - a) * (c + a) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hbOr : d = b ∨ d = -b := by
    have h : (d - b) * (d + b) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨?_, hbOr⟩
  rcases haOr with h | h
  · exact h
  · unfold Primary at hab hcd
    rcases hbOr with hd | hd <;> omega

/-- The primary Gaussian pairs of the given norm, within the finite coefficient range. -/
noncomputable def thetaPairs (p : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(p : ℤ)) (p : ℤ)).product (Finset.Icc (-(p : ℤ)) (p : ℤ))).filter
    (fun z => z.1 ^ 2 + z.2 ^ 2 = (p : ℤ) ∧ Primary z.1 z.2)

/-- The weighted theta coefficient in equation (2.3) of Huber–Liu–McLaughlin–Ye–Yuan–Zhang. -/
noncomputable def thetaCoeff (p : ℕ) : ℂ :=
  ∑ z ∈ thetaPairs p, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)

theorem thetaCoeff_of_primary {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a b : ℤ} (hprim : Primary a b) (hn : a ^ 2 + b ^ 2 = (p : ℤ)) :
    thetaCoeff p = 2 * a := by
  classical
  have hp1 : 1 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpSq : (p : ℤ) ≤ (p : ℤ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ) by omega) (show 0 ≤ (p : ℤ) - 1 by omega)]
  have haB : |a| ≤ (p : ℤ) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by omega)
  have hbB : |b| ≤ (p : ℤ) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by omega)
  have hne : b ≠ 0 := by
    intro hb
    have he : a.natAbs ^ 2 = p := by
      simpa only [hb, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Int.natAbs_pow,
        Int.natAbs_natCast] using congrArg Int.natAbs hn
    have hDvd : a.natAbs ∣ p := ⟨_, by simpa only [pow_two] using he.symm⟩
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hDvd with ha | ha
    · rw [ha, one_pow] at he
      omega
    · rw [ha] at he
      have hpN := (Fact.out : p.Prime).one_lt
      have hlt : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hpN (by omega)
      rw [mul_one, ← pow_two, he] at hlt
      exact (lt_irrefl _ hlt)
  have hset : thetaPairs p = {(a, b), (a, -b)} := by
    ext z
    obtain ⟨c, d⟩ := z
    simp only [thetaPairs, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hnorm, hprim'⟩
      obtain ⟨hc, hd⟩ := primary_norm_unique hp hprim hprim' hn hnorm
      exact hd.imp (fun h => ⟨hc, h⟩) (fun h => ⟨hc, h⟩)
    · intro h
      have haI := abs_le.mp haB
      have hbI := abs_le.mp hbB
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr haI, Finset.mem_Icc.mpr hbI⟩, hn, hprim⟩
      · refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr haI, Finset.mem_Icc.mpr ?_⟩,
          by simpa using hn, ?_⟩
        · omega
        · unfold Primary at hprim ⊢
          omega
  rw [thetaCoeff, hset, Finset.sum_pair]
  · push_cast
    ring
  · intro he
    have h := congrArg Prod.snd he
    simp only at h
    exact hne (by omega)

#print axioms primary_iff_theta_lattice
#print axioms primary_norm_unique
#print axioms thetaCoeff_of_primary

/-- The negative quartic Jacobi sum represents the split-prime trace in the
primary lattice of the level-32 theta series. -/
theorem split_trace_primary {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a b : ℤ, Primary a b ∧ a ^ 2 + b ^ 2 = (p : ℤ) ∧ traceAt p = 2 * a := by
  obtain ⟨χ, hχOrder, hχ, htrace, hnorm⟩ := split_trace_jacobi hp
  obtain ⟨a, b, hab, ha, hb, hs⟩ := jacobi_primary_coordinates hp hχOrder hχ
  have hconj : jacobiSum χ⁻¹ (phi p) = starRingEnd ℂ (jacobiSum χ (phi p)) := by
    simp only [jacobiSum, map_sum, map_mul, inv_quartic_value_conj hχOrder]
    apply Finset.sum_congr rfl
    intro x _
    change _ * ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ) =
      _ * starRingEnd ℂ ((quadraticChar (ZMod p) (1 - x) : ℤ) : ℂ)
    rw [map_intCast]
  rw [hconj, hab] at htrace hnorm
  refine ⟨-a, -b, ?_, ?_, ?_⟩
  · unfold Primary
    omega
  · have hre := congrArg Complex.re hnorm
    simp [Complex.mul_re, Complex.add_re, Complex.add_im] at hre
    have hexact : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (p : ℝ) := by nlinarith
    norm_cast at hexact ⊢
    simpa using hexact
  · have hre := congrArg Complex.re htrace
    simp [Complex.add_re, Complex.mul_re] at hre
    have hh : (traceAt p : ℝ) = 2 * (-(a : ℝ)) := by linarith
    exact_mod_cast hh

/-- At every split prime, the coefficient of the weighted primary theta
series equals the point-count trace of the curve y² = x³ - x. -/
theorem thetaCoeff_eq_split_trace {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    thetaCoeff p = (traceAt p : ℂ) := by
  obtain ⟨a, b, hprim, hnorm, htrace⟩ := split_trace_primary hp
  exact (thetaCoeff_of_primary hp hprim hnorm).trans (by exact_mod_cast htrace.symm)

#print axioms split_trace_primary
#print axioms thetaCoeff_eq_split_trace

end H2Curve32Split
