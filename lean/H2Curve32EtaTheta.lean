import H2Curve32Primary
import H2Curve32EtaCoefficients
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Data.Nat.Choose.Basic
import RogersRamanujan.NumberTheory.QTheory.JacobiTriangular
import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean

/-!
The formal level-32 eta–theta identity. The Jacobi product and cube formulas are
from Lau–Lee–Ono's RogersRamanujan library (revision f391e2763f47243d4c252604aad65bbb2a22751a).
-/

open Finset PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace H2Curve32EtaTheta

open H2Curve32Split

private def sign (k : ℕ) (s : ℤ) : ℤ := (-1) ^ (k + s.natAbs)

private def gaussian (z : ℕ × ℤ) : ℤ × ℤ :=
  (sign z.1 z.2 * (2 * (z.1 : ℤ) + 1), 2 * z.2)

private def degree (z : ℕ × ℤ) : ℕ :=
  1 + 4 * z.1 * (z.1 + 1) + 4 * z.2.natAbs ^ 2

private theorem abs_cast_cases (s : ℤ) :
    (s.natAbs : ℤ) = s ∨ (s.natAbs : ℤ) = -s := by
  rcases s.eq_nat_or_neg with ⟨n, rfl | rfl⟩ <;> simp

private theorem gaussian_primary (z : ℕ × ℤ) :
    Primary (gaussian z).1 (gaussian z).2 := by
  obtain ⟨k,s⟩ := z
  have hs : (s.natAbs : ℤ) % 2 = s % 2 := by
    rcases abs_cast_cases s with h | h <;> omega
  unfold gaussian Primary sign
  dsimp
  rcases Nat.even_or_odd (k + s.natAbs) with h | h
  · have hh := Nat.even_iff.mp h
    rw [h.neg_one_pow, one_mul]
    omega
  · have hh := Nat.odd_iff.mp h
    rw [h.neg_one_pow, neg_one_mul]
    omega

private theorem gaussian_norm (z : ℕ × ℤ) :
    (gaussian z).1 ^ 2 + (gaussian z).2 ^ 2 = (degree z : ℤ) := by
  obtain ⟨k,s⟩ := z
  unfold gaussian sign degree
  dsimp
  push_cast
  rcases neg_one_pow_eq_or ℤ (k + s.natAbs) with h | h <;> rw [h] <;>
    rw [Int.abs_eq_natAbs] <;> rcases abs_cast_cases s with h' | h' <;> rw [h'] <;> ring

private theorem gaussian_injective : Function.Injective gaussian := by
  rintro ⟨k,s⟩ ⟨l,t⟩ h
  have h2 := congrArg Prod.snd h
  change 2 * s = 2 * t at h2
  obtain rfl : s = t := by omega
  have ha (j : ℕ) : (gaussian (j,s)).1.natAbs = 2 * j + 1 := by
    simp only [gaussian, sign, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul]
    have he : (2 * (j : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [he, Int.natAbs_natCast]
  have h1 := congrArg (fun z : ℤ × ℤ => z.1.natAbs) h
  change (gaussian (k,s)).1.natAbs = (gaussian (l,s)).1.natAbs at h1
  rw [ha, ha] at h1
  obtain rfl : k = l := by omega
  rfl

private theorem gaussian_surjective_primary {a b : ℤ} (h : Primary a b) :
    ∃ z, gaussian z = (a,b) := by
  have ha := h.1
  have hb := h.2.1
  have hs := h.2.2
  let k := (a.natAbs - 1) / 2
  let s := b / 2
  have hk : (2 * (k : ℤ) + 1) = (a.natAbs : ℤ) := by
    dsimp [k]
    rcases abs_cast_cases a with he | he <;> omega
  have hsb : 2 * s = b := by dsimp [s]; omega
  have hp := gaussian_primary (k,s)
  change Primary (sign k s * (2 * (k : ℤ) + 1)) (2 * s) at hp
  rw [hk, hsb] at hp
  have he : sign k s * (a.natAbs : ℤ) = a := by
    have hh := hp.2.2
    rcases neg_one_pow_eq_or ℤ (k + s.natAbs) with hv | hv <;>
      change (-1 : ℤ) ^ (k + s.natAbs) = _ at hv <;>
      change sign k s = _ at hv <;> rw [hv] at hh ⊢ <;>
      simp only [one_mul, neg_one_mul] at hh ⊢ <;>
      rcases abs_cast_cases a with e | e <;> omega
  exact ⟨(k,s), Prod.ext (by change sign k s * (2 * (k : ℤ) + 1) = a; rw [hk, he]) hsb⟩

private theorem thetaPairs_iff (n : ℕ) (z : ℤ × ℤ) :
    z ∈ thetaPairs n ↔ z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) ∧ Primary z.1 z.2 := by
  classical
  rw [thetaPairs, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Finset.mem_product.mpr
  have hn : (n : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast Nat.le_pow (by decide : 0 < 2) (a := n)
  have h0 : 0 ≤ (n : ℤ) := by positivity
  exact ⟨Finset.mem_Icc.mpr (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [h.1, sq_nonneg z.2]) h0)),
    Finset.mem_Icc.mpr (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [h.1, sq_nonneg z.1]) h0))⟩

private theorem gaussian_mem_thetaPairs (n : ℕ) (z : ℕ × ℤ) :
    gaussian z ∈ thetaPairs n ↔ degree z = n := by
  rw [thetaPairs_iff, gaussian_norm, and_iff_left (gaussian_primary z), Nat.cast_inj]

private noncomputable def indices (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range (n+1)).product (Icc (-(n : ℤ)) n)).filter (fun z => degree z = n)

private theorem mem_indices (n : ℕ) (z : ℕ × ℤ) : z ∈ indices n ↔ degree z = n := by
  rw [indices, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
     Finset.mem_Icc.mpr ?_⟩, h⟩⟩
  · unfold degree at h
    nlinarith
  · unfold degree at h
    have hz : z.2.natAbs ≤ n := by nlinarith
    have hz' : (z.2.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hz
    rcases abs_cast_cases z.2 with he | he <;> omega

/-- The real coefficient of the primary Gaussian theta series as a signed sum
over nonnegative real-coordinate magnitudes and integer imaginary coordinates. -/
theorem signed_sum_eq_theta_real (n : ℕ) :
    ((∑ z ∈ indices n, (gaussian z).1 : ℤ) : ℝ) = (thetaCoeff n).re := by
  classical
  unfold thetaCoeff
  rw [Int.cast_sum]
  change _ = Complex.reAddGroupHom (∑ z ∈ thetaPairs n, _)
  rw [map_sum]
  change (∑ z ∈ indices n, ((gaussian z).1 : ℝ)) =
    ∑ z ∈ thetaPairs n, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I).re
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  refine Finset.sum_bij (fun z _ => gaussian z) (fun z hz =>
    (gaussian_mem_thetaPairs n z).2 ((mem_indices n z).1 hz)) (fun _ _ _ _ h =>
    gaussian_injective h) ?_ (fun _ _ => rfl)
  rintro ⟨a,b⟩ hz
  obtain ⟨z, he⟩ := gaussian_surjective_primary ((thetaPairs_iff n (a,b)).1 hz).2
  exact ⟨z, (mem_indices n z).2 ((gaussian_mem_thetaPairs n z).1 (he ▸ hz)), he⟩

#print axioms signed_sum_eq_theta_real

private theorem conj_mem_thetaPairs (n : ℕ) (z : ℤ × ℤ) (hz : z ∈ thetaPairs n) :
    (z.1, -z.2) ∈ thetaPairs n := by
  obtain ⟨hn, hp⟩ := (thetaPairs_iff n z).1 hz
  refine (thetaPairs_iff n (z.1, -z.2)).2 ⟨by simpa using hn, ?_⟩
  unfold Primary at hp ⊢
  dsimp
  omega

private theorem theta_im_zero (n : ℕ) : (thetaCoeff n).im = 0 := by
  classical
  unfold thetaCoeff
  change Complex.imAddGroupHom (∑ z ∈ thetaPairs n, _) = _
  rw [map_sum]
  change (∑ z ∈ thetaPairs n, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I).im) = _
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have h : (∑ z ∈ thetaPairs n, (z.2 : ℝ)) = ∑ z ∈ thetaPairs n, -(z.2 : ℝ) := by
    refine Finset.sum_bij (fun z _ => (z.1, -z.2)) (fun z hz => conj_mem_thetaPairs n z hz)
      ?_ ?_ (fun z _ => by simp)
    · intro a _ b _ hab
      have he := Prod.mk.inj hab
      exact Prod.ext he.1 (by simpa using he.2)
    · intro z hz
      exact ⟨(z.1, -z.2), conj_mem_thetaPairs n z hz, by simp⟩
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem signed_sum_eq_theta (n : ℕ) :
    ((∑ z ∈ indices n, (gaussian z).1 : ℤ) : ℂ) = thetaCoeff n := by
  apply Complex.ext
  · simpa only [Complex.intCast_re] using signed_sum_eq_theta_real n
  · rw [Complex.intCast_im, theta_im_zero]

#print axioms signed_sum_eq_theta

open scoped PowerSeries.DiscreteTopology QTheory

private noncomputable abbrev q : PowerSeries ℤ := X

private theorem q_nil (d : ℕ) (hd : d ≠ 0) : IsTopologicallyNilpotent (q ^ d) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow d).2 hd

/-- Euler's product with q replaced by X^d. -/
private noncomputable def euler (d : ℕ) : PowerSeries ℤ :=
  qPochhammerInf (q ^ d) (q ^ d)

private noncomputable def oddFactors : PowerSeries ℤ :=
  qPochhammerInf (q ^ 4) (q ^ 8)

private theorem euler_four_split : euler 4 = oddFactors * euler 8 := by
  unfold euler oddFactors
  rw [qPochhammerInf_eq_prod_range (m := 2) (by decide) (q_nil 4 (by decide))]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, pow_zero,
    mul_one, one_mul, pow_one]
  rw [← pow_mul, ← pow_add]

private theorem etaQ_eq_euler :
    H2Curve32EtaCoefficients.etaQ = q * euler 4 ^ 2 * euler 8 ^ 2 := by
  have he (d : ℕ) (hd : d ≠ 0) :
      (∏' j : ℕ, (1 - q ^ (d * (j + 1))) ^ 2) = euler d ^ 2 := by
    have hh := (hasProd_qPochhammerInf (a := q ^ d) (q_nil d hd)).pow 2
    exact (hh.congr_fun (fun j => by
      rw [pow_mul q d, pow_succ' (q ^ d) j])).tprod_eq
  change q * (∏' j : ℕ, (1 - q ^ (4 * (j + 1))) ^ 2) *
    (∏' j : ℕ, (1 - q ^ (8 * (j + 1))) ^ 2) = _
  rw [he 4 (by decide), he 8 (by decide)]

private theorem choose_succ_double (k : ℕ) : 2 * (k + 1).choose 2 = k * (k + 1) := by
  simpa [Nat.mul_comm] using Nat.two_mul_choose_two_right (k + 1)

private theorem choose_double_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  simpa only [pow_two] using Nat.two_mul_choose_two_add_self k

private noncomputable def triangularTerm (k : ℕ) : PowerSeries ℤ :=
  monomial (4 * k * (k + 1)) ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1))

private noncomputable def squareTerm (s : ℤ) : PowerSeries ℤ :=
  monomial (4 * s.natAbs ^ 2) ((-1 : ℤ) ^ s.natAbs)

private theorem monomial_cast_mul_pow (n : ℕ) (a : ℤ) :
    monomial n a = (a : PowerSeries ℤ) * q ^ n := by
  have hc : (a : PowerSeries ℤ) = C a := (map_intCast (C : ℤ →+* PowerSeries ℤ) a).symm
  rw [hc, monomial_eq_C_mul_X_pow]

private theorem triangular_hasSum : HasSum triangularTerm (euler 8 ^ 3) := by
  apply (hasSum_qPochhammerInf_self_pow_three (q_nil 8 (by decide))).congr_fun
  intro k
  unfold triangularTerm
  rw [monomial_cast_mul_pow,
    show 4 * k * (k + 1) = 8 * (k + 1).choose 2 by
      rw [mul_assoc, ← choose_succ_double k]; ring,
    pow_mul q 8]
  push_cast
  rfl

/-- Jacobi's triple product with base X⁸ and both parameters −X⁴. -/
private theorem square_hasSum :
    HasSum squareTerm (euler 8 * oddFactors ^ 2) := by
  have hab : (-(q ^ 4)) * (-(q ^ 4)) = q ^ 8 := by rw [neg_mul_neg, ← pow_add]
  have h : HasSum (fun s : ℤ => abPow (-(q ^ 4)) (-(q ^ 4)) s *
      (q ^ 8) ^ s.natAbs.choose 2) (euler 8 * oddFactors ^ 2) := by
    simpa only [euler, oddFactors, neg_neg, pow_two, mul_assoc] using
      jacobi_triple_product_hasSum (q_nil 8 (by decide)) hab
  apply h.congr_fun
  intro s
  unfold squareTerm
  rw [monomial_cast_mul_pow]
  have ha : abPow (-(q ^ 4)) (-(q ^ 4)) s = (-(q ^ 4)) ^ s.natAbs := by
    rcases s.eq_nat_or_neg with ⟨k, rfl | rfl⟩ <;> simp
  rw [ha, neg_pow (q ^ 4) s.natAbs, ← pow_mul q 4, ← pow_mul q 8]
  push_cast
  rw [mul_assoc, ← pow_add]
  have he : 4 * s.natAbs ^ 2 = 4 * s.natAbs + 8 * s.natAbs.choose 2 := by
    calc
      4 * s.natAbs ^ 2 = 4 * (2 * s.natAbs.choose 2 + s.natAbs) := by rw [choose_double_add]
      _ = _ := by ring
  rw [he]

private noncomputable def weightedTerm (z : ℕ × ℤ) : PowerSeries ℤ :=
  monomial (degree z) (gaussian z).1

/-- Multiply the triangular and square sums, using the even–odd split of Euler's product. -/
private theorem eta_hasSum : HasSum weightedTerm H2Curve32EtaCoefficients.etaQ := by
  have h : HasSum weightedTerm (q * (euler 8 ^ 3 * (euler 8 * oddFactors ^ 2))) := by
    refine ((triangular_hasSum.mul_of_nonarchimedean square_hasSum).mul_left q).congr_fun ?_
    intro z
    unfold weightedTerm triangularTerm squareTerm gaussian sign degree
    rw [show q = monomial 1 1 from PowerSeries.X_eq,
      PowerSeries.monomial_mul_monomial, PowerSeries.monomial_mul_monomial]
    rw [Nat.add_assoc 1]
    congr 1
    simp only [pow_add, one_mul]
    ring
  have he : H2Curve32EtaCoefficients.etaQ = q * (euler 8 ^ 3 * (euler 8 * oddFactors ^ 2)) := by
    rw [etaQ_eq_euler, euler_four_split]
    ring
  rwa [he]

/-- The level-32 eta–theta identity, as equality of every formal q-coefficient. -/
theorem eta_coeff_eq_theta (n : ℕ) :
    ((coeff n H2Curve32EtaCoefficients.etaQ : ℤ) : ℂ) = thetaCoeff n := by
  classical
  rw [← signed_sum_eq_theta]
  congr 1
  have hc := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff (f := weightedTerm)).1 eta_hasSum n
  rw [← hc.tsum_eq]
  calc
    (∑' z : ℕ × ℤ, coeff n (weightedTerm z)) =
        ∑ z ∈ indices n, coeff n (weightedTerm z) := by
      apply tsum_eq_sum
      intro z hz
      have hn : degree z ≠ n := fun he => hz ((mem_indices n z).2 he)
      simp [weightedTerm, coeff_monomial, Ne.symm hn]
    _ = _ := Finset.sum_congr rfl fun z hz => by
      simp [weightedTerm, (mem_indices n z).1 hz]

/-- The formal eta product equals the primary Gaussian theta series over ℂ. -/
theorem etaQ_eq_thetaQ :
    PowerSeries.map (Int.castRingHom ℂ) H2Curve32EtaCoefficients.etaQ =
      PowerSeries.mk thetaCoeff := by
  ext n
  simpa only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Int.coe_castRingHom] using
    eta_coeff_eq_theta n

/-- At each split prime the eta q-product coefficient is the curve point-count trace. -/
theorem eta_coeff_eq_split_trace {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    coeff p H2Curve32EtaCoefficients.etaQ = traceAt p := by
  exact_mod_cast (eta_coeff_eq_theta p).trans (thetaCoeff_eq_split_trace hp)

#print axioms eta_coeff_eq_theta
#print axioms etaQ_eq_thetaQ
#print axioms eta_coeff_eq_split_trace

end H2Curve32EtaTheta
