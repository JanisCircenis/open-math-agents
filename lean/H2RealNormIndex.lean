import H2RealNormPoints
import Mathlib.Algebra.Field.ZMod

/-! The real Kramer–Tunnell norm-index term. -/
namespace H2RealNorm

open WeierstrassCurve.Affine

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (a b : ℝ)

/-- The real abscissa of a nonvertical sum of two negative-abscissa
points is nonnegative. -/
theorem sum_isNorm_of_neg_x [hE : (model a b).IsElliptic]
    (hb : 0 < b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t)
    {x y z w : ℝ} (hP : (WR a b).Nonsingular x y)
    (hQ : (WR a b).Nonsingular z w) (hx : x < 0) (hz : z < 0) :
    IsNorm a b (Point.some x y hP + Point.some z w hQ) := by
  by_cases hxz : x = z
  · rcases Point.X_eq_iff.mp hxz with he | he
    · rw [he]
      exact double_isNorm a b _
    · rw [he, neg_add_cancel]
      exact ⟨0, by simp⟩
  · let l := (y - w) / (x - z)
    let k := y - l * x
    have hl : l * (x - z) = y - w := div_mul_cancel₀ _ (sub_ne_zero.mpr hxz)
    have h₁ : l * x + k = y := by dsimp [k]; ring
    have h₂ : l * z + k = w := by dsimp [k]; linear_combination -hl
    have ex := hP.1
    have ez := hQ.1
    rw [real_model, equation, ← h₁] at ex
    rw [real_model, equation, ← h₂] at ez
    have he := secant_product hxz ex ez
    have hp : 0 ≤ l ^ 2 - a - x - z := by
      by_contra! h
      exact (not_lt_of_ge (sq_nonneg k)) (he ▸ mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx hz) h)
    rw [Point.add_of_X_ne hxz]
    apply isNorm_of_nonneg_x a b hb hpos
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxz, real_model, addX_model]
    exact hp

/-- The sign on an affine point distinguishes the real norm cosets. -/
def normSubgroup : Submodule ℤ (WR a b).Point where
  carrier := {P | IsNorm a b P}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro P Q ⟨X, hX⟩ ⟨Y, hY⟩
    exact ⟨X + Y, by rw [map_add, map_add, hX, hY, add_add_add_comm]⟩
  smul_mem' := by
    rintro n P ⟨X, hX⟩
    refine ⟨n • X, ?_⟩
    change embed a b (n • P) = n • X + conjugation a b (n • X)
    rw [map_zsmul, map_zsmul, hX, zsmul_add]

abbrev RealQuotient := (WR a b).Point ⧸ normSubgroup a b

private theorem two_smul_realQuotient (x : RealQuotient a b) : (2 : ℕ) • x = 0 := by
  obtain ⟨P, rfl⟩ := (normSubgroup a b).mkQ_surjective x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, two_nsmul]
  exact double_isNorm a b P

noncomputable instance realQuotientModule : Module (ZMod 2) (RealQuotient a b) :=
  AddCommGroup.zmodModule (two_smul_realQuotient a b)

private theorem eq_zero_mk_of_isNorm {P : (WR a b).Point} (h : IsNorm a b P) :
    (normSubgroup a b).mkQ P = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 h

private theorem sub_isNorm_of_neg_x [hE : (model a b).IsElliptic]
    (hb : 0 < b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t)
    {x y z w : ℝ} (hP : (WR a b).Nonsingular x y)
    (hQ : (WR a b).Nonsingular z w) (hx : x < 0) (hz : z < 0) :
    IsNorm a b (Point.some x y hP - Point.some z w hQ) := by
  rw [sub_eq_add_neg, Point.neg_some]
  exact sum_isNorm_of_neg_x a b hb hpos hP _ hx hz

#print axioms sum_isNorm_of_neg_x
#print axioms two_smul_realQuotient

/-- Compute the real norm index for the translated model. -/
theorem norm_index [hE : (model a b).IsElliptic]
    (hb : 0 < b) (hΔ : a ^ 2 ≠ 4 * b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t) :
    Module.finrank (ZMod 2) (RealQuotient a b) = if 0 < a ^ 2 - 4 * b then 1 else 0 := by
  by_cases hd : 0 < a ^ 2 - 4 * b
  · rw [if_pos hd]
    let r := (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2
    have hrq : r ^ 2 + a * r + b = 0 := by
      dsimp [r]
      nlinarith [Real.sq_sqrt hd.le]
    have hr0 : cubic a b r = 0 := by simp [cubic, hrq]
    have hr : r < 0 := by
      by_contra! h
      rcases h.eq_or_lt with he | hp
      · rw [← he] at hrq
        linarith
      · exact (hpos r hp).ne' hr0
    have hP : (WR a b).Nonsingular r 0 := by
      rw [real_model]
      exact (equation_iff_nonsingular (W := model a b)).mp
        ((equation a b r 0).mpr (by simp [hr0]))
    let P := Point.some r 0 hP
    let x := (normSubgroup a b).mkQ P
    have hx : x ≠ 0 := by
      intro hx
      exact (not_le_of_gt hr) (nonneg_x_of_isNorm a b hP ((Submodule.Quotient.mk_eq_zero _).mp hx))
    let f := LinearMap.toSpanSingleton (ZMod 2) (RealQuotient a b) x
    have hi : Function.Injective f := by
      intro m n h
      have hh : (m - n) • x = 0 := by
        change f (m - n) = 0
        rw [map_sub, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hx)
    have hs : Function.Surjective f := by
      intro q
      obtain ⟨Q, rfl⟩ := (normSubgroup a b).mkQ_surjective q
      cases Q with
      | zero => exact ⟨0, f.map_zero.trans ((normSubgroup a b).mkQ.map_zero).symm⟩
      | some z w hQ =>
        by_cases hz : 0 ≤ z
        · exact ⟨0, (f.map_zero).trans
            (eq_zero_mk_of_isNorm a b (isNorm_of_nonneg_x a b hb hpos hQ hz)).symm⟩
        · refine ⟨1, ?_⟩
          change (1 : ZMod 2) • x = _
          rw [one_smul]
          apply (Submodule.Quotient.eq _).mpr
          exact sub_isNorm_of_neg_x a b hb hpos hP hQ hr (lt_of_not_ge hz)
    exact (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq.symm.trans (CommSemiring.finrank_self _)
  · rw [if_neg hd]
    have hd' : a ^ 2 - 4 * b < 0 :=
      lt_of_le_of_ne (le_of_not_gt hd) (sub_ne_zero.mpr hΔ)
    have hzero (q : RealQuotient a b) : q = 0 := by
      obtain ⟨Q, rfl⟩ := (normSubgroup a b).mkQ_surjective q
      cases Q with
      | zero => exact map_zero _
      | some x y hQ =>
        have he := hQ.1
        rw [real_model, equation] at he
        have hq : 0 < x ^ 2 + a * x + b := by nlinarith [sq_nonneg (2*x+a)]
        have hx : 0 ≤ x := by
          by_contra! hn
          have hc : cubic a b x < 0 := mul_neg_of_neg_of_pos hn hq
          linarith [sq_nonneg y]
        exact eq_zero_mk_of_isNorm a b (isNorm_of_nonneg_x a b hb hpos hQ hx)
    let : Subsingleton (RealQuotient a b) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- Kramer–Tunnell at a real place on this model. Both real elliptic
root numbers are −1, for the curve and its real quadratic twist. -/
theorem real_kramer_tunnell [hE : (model a b).IsElliptic]
    (hb : 0 < b) (hΔ : a ^ 2 ≠ 4 * b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t) :
    (-1 : ℂ) * (-1) * realHilbert (-(model a b).Δ) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2) (RealQuotient a b) := by
  rw [realHilbert_neg_discriminant hb hΔ, norm_index a b hb hΔ hpos]
  split <;> norm_num

#print axioms norm_index
#print axioms real_kramer_tunnell

end

end H2RealNorm

