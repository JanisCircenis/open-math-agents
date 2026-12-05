import H2Curve32EtaTheta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute Dirichlet convergence of the level-32 eta coefficients for Re(s) > 3/2. -/

open Finset PowerSeries
open scoped BigOperators

namespace H2Curve32EtaBound

open H2Curve32Split H2Curve32EtaCoefficients H2Curve32EtaTheta

private noncomputable def coordinateBound (r : ℝ) (x : ℤ) : ℝ :=
  (max 1 |(x : ℝ)|) ^ r

private noncomputable def latticeBound (r : ℝ) (z : ℤ × ℤ) : ℝ :=
  coordinateBound r z.1 * coordinateBound r z.2

private theorem coordinateBound_nonneg (r : ℝ) (x : ℤ) : 0 ≤ coordinateBound r x := by
  unfold coordinateBound
  positivity

private theorem latticeBound_nonneg (r : ℝ) (z : ℤ × ℤ) : 0 ≤ latticeBound r z :=
  mul_nonneg (coordinateBound_nonneg _ _) (coordinateBound_nonneg _ _)

private theorem summable_coordinateBound (r : ℝ) (hr : r < -1) : Summable (coordinateBound r) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable fun n : ℕ => coordinateBound r (n : ℤ) := by
    apply (summable_nat_add_iff 1).1
    have hh := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hr)
    refine hh.congr fun n => ?_
    unfold coordinateBound
    push_cast
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), max_eq_right hn]
  exact ⟨h, h.congr fun n => by simp [coordinateBound]⟩

private theorem summable_latticeBound (r : ℝ) (hr : r < -1) : Summable (latticeBound r) :=
  (summable_coordinateBound r hr).mul_of_nonneg (summable_coordinateBound r hr)
    (coordinateBound_nonneg r) (coordinateBound_nonneg r)

private theorem pair_norm {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ thetaPairs n) :
    z.1^2 + z.2^2 = (n : ℤ) := by
  rw [thetaPairs, Finset.mem_filter] at hz
  exact hz.2.1

private noncomputable def latticeWeight (z : ℤ × ℤ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ)*Complex.I

private theorem weight_norm_sq {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ thetaPairs n) :
    ‖latticeWeight z‖ ^ 2 = (n : ℝ) := by
  have he : (z.1 : ℝ)^2 + (z.2 : ℝ)^2 = (n : ℝ) := by exact_mod_cast pair_norm hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  simpa [latticeWeight, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    pow_two] using he

private theorem weighted_norm_le {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 3/2 < σ)
    {z : ℤ × ℤ} (hz : z ∈ thetaPairs n) :
    ‖latticeWeight z‖ * (n : ℝ)^(-σ) ≤ latticeBound (1/2-σ) z := by
  have hsq := weight_norm_sq hz
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnorm1 : 1 ≤ ‖latticeWeight z‖ := by nlinarith [norm_nonneg (latticeWeight z)]
  have hre : |(z.1 : ℝ)| ≤ ‖latticeWeight z‖ := by
    simpa [latticeWeight, Complex.add_re, Complex.mul_re] using Complex.abs_re_le_norm (latticeWeight z)
  have him : |(z.2 : ℝ)| ≤ ‖latticeWeight z‖ := by
    simpa [latticeWeight, Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm (latticeWeight z)
  have hp : (max 1 |(z.1 : ℝ)|) * (max 1 |(z.2 : ℝ)|) ≤ (n : ℝ) := by
    rw [← hsq, pow_two]
    exact mul_le_mul (max_le hnorm1 hre) (max_le hnorm1 him) (by positivity) (norm_nonneg _)
  have hsqrt : ‖latticeWeight z‖ = (n : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hsqrt, ← Real.rpow_add hnR]
  change (n : ℝ) ^ (1/2 + -σ) ≤ _
  rw [show (1/2 + -σ : ℝ) = 1/2-σ by ring, latticeBound, coordinateBound, coordinateBound,
    ← Real.mul_rpow (by positivity : 0 ≤ max 1 |(z.1 : ℝ)|) (by positivity : 0 ≤ max 1 |(z.2 : ℝ)|)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hp (by linarith)

private theorem summed_bound (r : ℝ) (hr : r < -1) :
    Summable (fun n : ℕ => ∑ z ∈ thetaPairs (n+1), latticeBound r z) := by
  classical
  have hs := summable_latticeBound r hr
  refine summable_of_sum_le (c := ∑' z : ℤ × ℤ, latticeBound r z)
    (fun n => Finset.sum_nonneg fun z _ => latticeBound_nonneg r z) fun s => ?_
  have hd : Set.PairwiseDisjoint (↑s : Set ℕ) (fun n => thetaPairs (n+1)) := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro z hz hzm
    have h1 := pair_norm hz
    have h2 := pair_norm hzm
    exact hnm (by omega)
  rw [← Finset.sum_biUnion hd]
  exact hs.sum_le_tsum _ (fun z _ => latticeBound_nonneg r z)

/-- The absolute coefficient bound used for termwise Mellin integration. -/
theorem summable_eta_weighted (σ : ℝ) (hσ : 3/2 < σ) :
    Summable (fun n : ℕ => ‖((coeff n etaQ : ℤ) : ℂ)‖ * (n : ℝ)^(-σ)) := by
  apply (summable_nat_add_iff 1).1
  refine (summed_bound (1/2-σ) (by linarith)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [eta_coeff_eq_theta, thetaCoeff]
  change ‖∑ z ∈ thetaPairs (n+1), latticeWeight z‖ * _ ≤ _
  calc
    _ ≤ (∑ z ∈ thetaPairs (n+1), ‖latticeWeight z‖) * ((n+1 : ℕ) : ℝ)^(-σ) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ z ∈ thetaPairs (n+1), ‖latticeWeight z‖ * ((n+1 : ℕ) : ℝ)^(-σ) :=
      Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun z hz => weighted_norm_le (Nat.succ_pos n) hσ hz

#print axioms summable_eta_weighted

end H2Curve32EtaBound
