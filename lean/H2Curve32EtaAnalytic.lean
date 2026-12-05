import H2Curve32EtaCoefficients
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-! Evaluation of the formal eta coefficients on the open unit disc. -/

open Filter Finset PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

namespace H2Curve32EtaAnalytic

open H2Curve32EtaCoefficients

private noncomputable def eulerQ (d : ℕ) : PowerSeries ℤ :=
  ∏' j : ℕ, (1 - X ^ (d * (j + 1)))

private noncomputable def eulerEval (d : ℕ) (q : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - q ^ (d * (j + 1)))

private noncomputable def formalTerm (d j : ℕ) : PowerSeries ℤ :=
  -(X ^ (d * (j + 1)))

private noncomputable def complexTerm (d : ℕ) (q : ℂ) (j : ℕ) : ℂ :=
  -(q ^ (d * (j + 1)))

private def degree (d : ℕ) (s : Finset ℕ) : ℕ := ∑ j ∈ s, d * (j + 1)

private theorem formalOrder (d : ℕ) (hd : 0 < d) :
    Tendsto (fun j => (formalTerm d j).order) atTop (𝓝 ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n, ?_⟩
  intro j hj
  rw [formalTerm, order_neg, order_X_pow]
  norm_cast
  exact (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_left _ hd)

private theorem complexSummable (d : ℕ) (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j => ‖complexTerm d q j‖ := by
  have hh : ‖q‖^d < 1 := pow_lt_one₀ (norm_nonneg _) hq hd.ne'
  simpa only [complexTerm, norm_neg, norm_pow, pow_mul] using
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg _) _) hh)

private theorem formal_expansion (d : ℕ) (hd : 0 < d) :
    HasSum (fun s : Finset ℕ => ∏ j ∈ s, formalTerm d j) (eulerQ d) := by
  have h := PowerSeries.WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top ℤ (formalOrder d hd)
  have he := tprod_one_add h
  simp only [formalTerm, ← sub_eq_add_neg] at he
  unfold eulerQ
  rw [he]
  exact h.hasSum

private theorem complex_expansion (d : ℕ) (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun s : Finset ℕ => ∏ j ∈ s, complexTerm d q j) (eulerEval d q) := by
  have h := summable_finsetProd_of_summable_norm (complexSummable d hd hq)
  have he := tprod_one_add h
  simp only [complexTerm, ← sub_eq_add_neg] at he
  unfold eulerEval
  rw [he]
  exact h.hasSum

private theorem product_term {A : Type*} [CommRing A] (x : A) (d : ℕ) (s : Finset ℕ) :
    (∏ j ∈ s, -(x^(d*(j+1)))) = (-1)^s.card * x^(degree d s) := by
  rw [show (∏ j ∈ s, -(x^(d*(j+1)))) = ∏ j ∈ s, (-1) * x^(d*(j+1)) by simp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, degree]

private theorem coeff_formalTerm_prod (n d : ℕ) (s : Finset ℕ) :
    coeff n (∏ j ∈ s, formalTerm d j) = if degree d s = n then (-1)^s.card else 0 := by
  simp only [formalTerm, product_term]
  have hc : (-1 : PowerSeries ℤ)^s.card = C ((-1 : ℤ)^s.card) := by simp
  rw [hc, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all [eq_comm]

private theorem euler_hasSum (d : ℕ) (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => ((coeff n (eulerQ d) : ℤ) : ℂ) * q^n) (eulerEval d q) := by
  have h := (complex_expansion d hd hq).tsum_fiberwise (degree d)
  apply h.congr_fun
  intro n
  have hf := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).1 (formal_expansion d hd) n
  have hc := (hf.map (Int.castRingHom ℂ).toAddMonoidHom (by fun_prop)).mul_right (q^n)
  change HasSum (fun s : Finset ℕ => (((coeff n (∏ j ∈ s, formalTerm d j) : ℤ) : ℂ) * q^n))
    (((coeff n (eulerQ d) : ℤ) : ℂ) * q^n) at hc
  rw [← hc.tsum_eq]
  refine (tsum_congr ?_).trans (_root_.tsum_subtype (degree d ⁻¹' {n})
    (fun s : Finset ℕ => ∏ j ∈ s, complexTerm d q j)).symm
  intro s
  by_cases hs : degree d s = n
  · simp [Set.indicator, hs, complexTerm, product_term, coeff_formalTerm_prod]
  · simp [Set.indicator, hs, coeff_formalTerm_prod]

private noncomputable def evalTerms (q : ℂ) (P : PowerSeries ℤ) (n : ℕ) : ℂ :=
  ((coeff n P : ℤ) : ℂ) * q^n

private theorem evalTerms_mul (q : ℂ) (P Q : PowerSeries ℤ) (n : ℕ) :
    evalTerms q (P*Q) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, evalTerms q P ij.1 * evalTerms q Q ij.2 := by
  simp only [evalTerms, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij, pow_add]
  ring

private theorem hasSum_eval_mul {q : ℂ} {P Q : PowerSeries ℤ} {p v : ℂ}
    (hP : HasSum (evalTerms q P) p) (hQ : HasSum (evalTerms q Q) v) :
    HasSum (evalTerms q (P*Q)) (p*v) := by
  have hpn := summable_norm_iff.mpr hP.summable
  have hqn := summable_norm_iff.mpr hQ.summable
  have hh := (summable_norm_sum_mul_antidiagonal_of_summable_norm hpn hqn).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpn hqn, hP.tsum_eq, hQ.tsum_eq] at hh
  exact hh.congr_fun fun n => evalTerms_mul q P Q n

private theorem hasSum_eval_X (q : ℂ) : HasSum (evalTerms q (X : PowerSeries ℤ)) q := by
  have h : HasSum (evalTerms q X) (evalTerms q X 1) :=
    hasSum_single 1 (fun n hn => by simp [evalTerms, coeff_X, hn]) _
  simpa [evalTerms, coeff_X] using h

private theorem etaQ_eq_euler : etaQ = X * (eulerQ 4)^2 * (eulerQ 8)^2 := by
  have hm (d : ℕ) (hd : 0 < d) :
      Multipliable (fun j : ℕ => (1 : PowerSeries ℤ) - X^(d*(j+1))) := by
    simp only [sub_eq_add_neg]
    exact PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ
      (formalOrder d hd)
  change X * (∏' j : ℕ, (1 - X^(4*(j+1)))^2) *
    (∏' j : ℕ, (1 - X^(8*(j+1)))^2) = _
  unfold eulerQ
  rw [(hm 4 (by decide)).tprod_pow 2, (hm 8 (by decide)).tprod_pow 2]

/-- On the open unit disc, the level-32 formal q-series evaluates to the two analytic Euler products. -/
theorem etaQ_hasSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => ((coeff n etaQ : ℤ) : ℂ) * q^n)
      (q * (eulerEval 4 q)^2 * (eulerEval 8 q)^2) := by
  have h4 : HasSum (evalTerms q (eulerQ 4)) (eulerEval 4 q) := euler_hasSum 4 (by decide) hq
  have h8 : HasSum (evalTerms q (eulerQ 8)) (eulerEval 8 q) := euler_hasSum 8 (by decide) hq
  change HasSum (evalTerms q etaQ) _
  rw [etaQ_eq_euler, pow_two, pow_two, pow_two, pow_two]
  exact hasSum_eval_mul (hasSum_eval_mul (hasSum_eval_X _) (hasSum_eval_mul h4 h4))
    (hasSum_eval_mul h8 h8)

#print axioms etaQ_hasSum

/-- The Taylor series from the formal product evaluates to the classical eta product. -/
theorem analytic_eta_hasSum {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasSum (fun n => ((coeff n etaQ : ℤ) : ℂ) * Function.Periodic.qParam 1 z ^ n)
      (ModularForm.eta (4*z)^2 * ModularForm.eta (8*z)^2) := by
  let q := Function.Periodic.qParam 1 z
  have hq : ‖q‖ < 1 := by
    simpa [q] using UpperHalfPlane.norm_qParam_lt_one 1 (⟨z,hz⟩ : UpperHalfPlane)
  have he (d : ℕ) : Function.Periodic.qParam 1 ((d:ℂ)*z) = q^d := by
    simp only [q, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hp : Function.Periodic.qParam 24 (4*z)^2 * Function.Periodic.qParam 24 (8*z)^2 = q := by
    simp only [q, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    norm_num
    congr 1
    ring
  have hE (d : ℕ) : ModularForm.eta ((d:ℂ)*z) =
      Function.Periodic.qParam 24 ((d:ℂ)*z) * eulerEval d q := by
    simp only [ModularForm.eta, ModularForm.eta_q, he, ← pow_mul, eulerEval]
  have h4 : ModularForm.eta (4*z) = Function.Periodic.qParam 24 (4*z) * eulerEval 4 q := hE 4
  have h8 : ModularForm.eta (8*z) = Function.Periodic.qParam 24 (8*z) * eulerEval 8 q := hE 8
  rw [h4,h8,mul_pow,mul_pow]
  convert etaQ_hasSum hq using 1
  rw [← hp]
  ring

#print axioms analytic_eta_hasSum

end H2Curve32EtaAnalytic
