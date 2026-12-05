import Mathlib.RingTheory.PowerSeries.PiTopology

/-! Formal q-product coefficients for the level-32 eta product. -/

open Filter Finset PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

namespace H2Curve32EtaCoefficients

private noncomputable def factor (d j : ℕ) : PowerSeries ℤ :=
  (1 - X ^ (d * (j + 1))) ^ 2

private theorem multipliable_factor (d : ℕ) (hd : 0 < d) :
    Multipliable (factor d) := by
  have h : Multipliable (fun j : ℕ => (1 : PowerSeries ℤ) - X ^ (d * (j + 1))) := by
    simp_rw [sub_eq_add_neg]
    apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    rw [order_neg, order_X_pow]
    norm_cast
    exact (Nat.lt_succ_of_le hm).trans_le (Nat.le_mul_of_pos_left _ hd)
  exact h.pow 2

private noncomputable def partialEta (m : ℕ) : PowerSeries ℤ :=
  X * (∏ j ∈ range m, factor 4 j) * (∏ j ∈ range m, factor 8 j)

/-- The formal q-product q ∏(1-q^(4j))² ∏(1-q^(8j))². -/
noncomputable def etaQ : PowerSeries ℤ :=
  X * (∏' j, factor 4 j) * (∏' j, factor 8 j)

private theorem partial_tendsto : Tendsto partialEta atTop (𝓝 etaQ) := by
  exact (tendsto_const_nhds.mul (multipliable_factor 4 (by decide)).hasProd.tendsto_prod_nat).mul
    (multipliable_factor 8 (by decide)).hasProd.tendsto_prod_nat

private theorem coeff_mul_factor_high (P : PowerSeries ℤ) {d j n : ℕ} (h : n < d * (j + 1)) :
    coeff n (P * factor d j) = coeff n P := by
  let z : PowerSeries ℤ := X ^ (d * (j + 1))
  have he : P * factor d j = P + X ^ (d * (j + 1)) * (P * (z - 2)) := by
    change P * (1 - z) ^ 2 = P + z * (P * (z - 2))
    ring
  rw [he, map_add, coeff_X_pow_mul', if_neg h.not_ge, add_zero]

private theorem partial_succ (m : ℕ) : partialEta (m + 1) =
    (partialEta m * factor 4 m) * factor 8 m := by
  simp only [partialEta, Finset.prod_range_succ]
  ring

private theorem stable_coeff (n m : ℕ) (hm : n ≤ m) :
    coeff n (partialEta m) = coeff n (partialEta n) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [partial_succ, coeff_mul_factor_high _ (by omega : n < 8 * (m + 1)),
      coeff_mul_factor_high _ (by omega : n < 4 * (m + 1)), ih]

/-- Every coefficient of the formal infinite eta product is determined by
the associated finite calculation, uniformly in the coefficient index. -/
theorem eta_coeff_eq_partial (n m : ℕ) (hm : n ≤ m) :
    coeff n etaQ = coeff n (partialEta m) := by
  have h₁ := (PowerSeries.WithPiTopology.continuous_coeff ℤ n).tendsto etaQ |>.comp partial_tendsto
  have he : (fun k : ℕ => coeff n (partialEta k)) =ᶠ[atTop] fun _ => coeff n (partialEta m) :=
    Filter.eventually_atTop.mpr ⟨m, fun k hk =>
      (stable_coeff n k (hm.trans hk)).trans (stable_coeff n m hm).symm⟩
  exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' he.symm)

#print axioms eta_coeff_eq_partial

end H2Curve32EtaCoefficients
