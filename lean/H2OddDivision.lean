import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-! Geometric division by two from the affine duplication formula. -/
namespace H2OddDivision

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F : Type*} [Field F] [NeZero (2 : F)] (W : WeierstrassCurve.Affine F)

def den (x : F) := 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆
def num (x : F) := x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈
private def derivHalf (x : F) := 6 * x ^ 2 + W.b₂ * x + W.b₄

theorem eq_iff_square (x y : F) : W.Equation x y ↔
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = den W x := by
  rw [equation_iff]
  constructor <;> intro h <;> simp only [den, b₂, b₄, b₆] at h ⊢
  · linear_combination 4 * h
  · apply (mul_left_inj' (show (4 : F) ≠ 0 by
      rw [show (4 : F) = 2 * 2 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _))).mp
    linear_combination h

omit [NeZero (2 : F)] in
private theorem num_identity (x : F) :
    4 * num W x = derivHalf W x ^ 2 - (8 * x + W.b₂) * den W x := by
  simp only [num, derivHalf, den, b₂, b₄, b₆, b₈]
  ring

private noncomputable def quartic (u : F) : F[X] :=
  X ^ 4 - C (4 * u) * X ^ 3 - C (W.b₄ + u * W.b₂) * X ^ 2 -
    C (2 * W.b₆ + 2 * u * W.b₄) * X - C (W.b₈ + u * W.b₆)

omit [NeZero (2 : F)] in
private theorem exists_duplication_root [IsAlgClosed F] (u : F) :
    ∃ x : F, num W x = u * den W x := by
  have hc : (quartic W u).coeff 4 = 1 := by
    simp only [quartic, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdeg := Polynomial.le_natDegree_of_ne_zero (show (quartic W u).coeff 4 ≠ 0 by rw [hc]; exact one_ne_zero)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (quartic W u)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hdeg)).ne'
  change (quartic W u).eval x = 0 at hx
  simp only [quartic, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx
  refine ⟨x, ?_⟩
  unfold num den
  linear_combination hx

private theorem den_ne_zero_of_root [W.IsElliptic] (u x : F)
    (hx : num W x = u * den W x) : den W x ≠ 0 := by
  intro hd
  have hh : derivHalf W x ^ 2 = 0 := by
    linear_combination -num_identity W x + 4 * hx + (8 * x + W.b₂ + 4 * u) * hd
  have hh' : derivHalf W x = 0 := by
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hh)).elim id id
  let y := -(W.a₁ * x + W.a₃) / 2
  have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by dsimp [y]; field_simp [NeZero.ne (2 : F)]; ring
  have hEq : W.Equation x y := (eq_iff_square W x y).2 (by rw [hy, hd]; norm_num)
  have hn := ((nonsingular_iff' x y).1 (equation_iff_nonsingular.mp hEq)).2
  have hk : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 := by
    simp only [derivHalf, b₂, b₄] at hh'
    apply (mul_left_inj' (NeZero.ne (2 : F))).mp
    linear_combination -hh' + W.a₁ * hy
  exact hn.elim (fun h => h hk) (fun h => h hy)

theorem exists_double_x_of_root [W.IsElliptic] [DecidableEq F] (u x t : F)
    (hx : num W x = u * den W x) (ht : t ^ 2 = den W x) (ht0 : t ≠ 0) :
    ∃ (y v : F) (hQ : W.Nonsingular x y) (hv : W.Nonsingular u v),
      Point.some x y hQ + Point.some x y hQ = .some u v hv := by
  obtain ⟨y, hyt⟩ : ∃ y : F, 2 * y + W.a₁ * x + W.a₃ = t := by
    refine ⟨(t - W.a₁ * x - W.a₃) / 2, ?_⟩
    rw [mul_comm (2 : F), div_mul_cancel₀ _ (NeZero.ne (2 : F))]
    ring
  have hy : W.Equation x y := (eq_iff_square W x y).2 (hyt ▸ ht)
  let hQ := equation_iff_nonsingular.mp hy
  let Q : W.Point := .some x y hQ
  have hden : y - W.negY x y = t := by
    unfold WeierstrassCurve.Affine.negY
    linear_combination hyt
  have hyne : y ≠ W.negY x y := by
    intro he
    exact ht0 (hden.symm.trans (sub_eq_zero.mpr he))
  let k := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  have hderiv : derivHalf W x = 2 * k + W.a₁ * t := by
    simp only [derivHalf, b₂, b₄, k]
    linear_combination W.a₁ * hyt
  have hsq : (2 * k + W.a₁ * t) ^ 2 = (8 * x + W.b₂ + 4 * u) * t ^ 2 := by
    rw [← hderiv, ht]
    linear_combination -num_identity W x + 4 * hx
  have hX : W.addX x x (W.slope x x y y) = u := by
    rw [slope_of_Y_ne rfl hyne, hden, addX]
    change (k / t) ^ 2 + W.a₁ * (k / t) - W.a₂ - x - x = u
    field_simp [ht0]
    simp only [b₂] at hsq
    apply (mul_left_inj' (show (4 : F) ≠ 0 by
      rw [show (4 : F) = 2 * 2 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _))).mp
    linear_combination hsq
  have hxy : ¬(x = x ∧ y = W.negY x y) := fun h => hyne h.2
  have he := Point.add_some (W := W) hxy (h₁ := hQ) (h₂ := hQ)
  subst u
  exact ⟨y, _, hQ, _, he⟩

private theorem exists_double_x [W.IsElliptic] [IsAlgClosed F] [DecidableEq F] (u : F) :
    ∃ (Q : W.Point) (v : F) (hv : W.Nonsingular u v), Q + Q = .some u v hv := by
  obtain ⟨x, hx⟩ := exists_duplication_root W u
  have hd := den_ne_zero_of_root W u x hx
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (den W x) (by decide : 0 < 2)
  have ht0 : t ≠ 0 := fun h => hd (by rw [← ht, h]; norm_num)
  obtain ⟨y, v, hy, hv, he⟩ := exists_double_x_of_root W u x t hx ht ht0
  exact ⟨Point.some x y hy, v, hv, he⟩

/-- Doubling is onto the geometric points of an elliptic curve in characteristic different from two. -/
theorem geometric_two_surjective [W.IsElliptic] [IsAlgClosed F] [DecidableEq F] :
    Function.Surjective fun P : W.Point => (2 : ℕ) • P := by
  classical
  intro P
  cases P with
  | zero => exact ⟨0, nsmul_zero 2⟩
  | some u y hy =>
    obtain ⟨Q, v, hv, hQ⟩ := exists_double_x W u
    have he : (v - y) * (v - W.negY u y) = 0 := by
      have hv' := (equation_iff u v).1 hv.1
      have hy' := (equation_iff u y).1 hy.1
      unfold WeierstrassCurve.Affine.negY
      linear_combination hv' - hy'
    rcases mul_eq_zero.mp he with h | h
    · have h' := sub_eq_zero.mp h
      subst v
      exact ⟨Q, (two_nsmul Q).trans hQ⟩
    · have h' := sub_eq_zero.mp h
      subst v
      refine ⟨-Q, ?_⟩
      change (2 : ℕ) • (-Q) = _
      rw [two_nsmul, ← neg_add, hQ, ← Point.neg_some hy, neg_neg]

#print axioms geometric_two_surjective

end H2OddDivision
