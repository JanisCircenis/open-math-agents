import H2QuadraticNorm
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

/-! Coordinate identities for the real quadratic norm at a model whose
largest real root has been translated to the origin. -/
namespace H2RealNorm

open WeierstrassCurve.Affine

noncomputable section

def model {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F :=
  ⟨0, a, 0, b, 0⟩

def cubic {F : Type*} [Field F] (a b x : F) : F := x * (x ^ 2 + a * x + b)

theorem equation {F : Type*} [Field F] (a b x y : F) :
    (model a b).Equation x y ↔ y ^ 2 = cubic a b x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [model, cubic, mul_add, pow_succ, mul_comm, mul_left_comm]

theorem discriminant {F : Type*} [Field F] (a b : F) :
    (model a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

@[simp] theorem negY_model {F : Type*} [Field F] (a b x y : F) :
    (model a b).negY x y = -y := by simp [model, WeierstrassCurve.Affine.negY]

@[simp] theorem addX_model {F : Type*} [Field F] (a b x z l : F) :
    (model a b).addX x z l = l ^ 2 - a - x - z := by
  simp [model, WeierstrassCurve.Affine.addX]

/-- The product of the three section abscissae equals the square
of the intercept of the secant line. -/
theorem secant_product {F : Type*} [Field F] {a b x z l k : F} (hxz : x ≠ z)
    (hx : (l * x + k) ^ 2 = cubic a b x)
    (hz : (l * z + k) ^ 2 = cubic a b z) :
    x * z * (l ^ 2 - a - x - z) = k ^ 2 := by
  apply (mul_left_inj' (sub_ne_zero.mpr hxz)).mp
  dsimp [cubic] at hx hz
  linear_combination z * hx - x * hz

/-- The abscissa of a double, on the same model. -/
theorem double_x {F : Type*} [Field F] [CharZero F] [DecidableEq F] {a b x y : F} (hy : y ≠ 0)
    (he : y ^ 2 = cubic a b x) :
    (model a b).addX x x ((model a b).slope x x y y) =
      (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
  have hn : y ≠ -y := by intro h; apply hy; linear_combination h / 2
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by simpa only [negY_model] using hn),
    addX_model]
  rw [negY_model, show y - -y = 2 * y by ring]
  simp only [model, zero_mul, sub_zero]
  have hden : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
  apply (eq_div_iff hden).mpr
  calc
    _ = (3 * x ^ 2 + 2 * a * x + b) ^ 2 - (a + 2 * x) * (4 * y ^ 2) := by
      rw [sub_mul, sub_mul, sub_mul, div_pow, show (2*y)^2 = 4*y^2 by ring,
        div_mul_cancel₀ _ hden]
      ring
    _ = _ := by
      dsimp [cubic] at he
      linear_combination -(4 * a + 8 * x) * he

/-- A nonzero real element is a complex scalar norm precisely when it is positive. -/
theorem real_scalar_norm_iff {x : ℝ} (hx : x ≠ 0) :
    (∃ z : ℂ, z * starRingEnd ℂ z = (x : ℂ)) ↔ 0 < x := by
  constructor
  · rintro ⟨z, hz⟩
    rw [Complex.mul_conj, Complex.ofReal_inj] at hz
    exact lt_of_le_of_ne (hz ▸ Complex.normSq_nonneg z) (Ne.symm hx)
  · intro h
    refine ⟨(Real.sqrt x : ℂ), ?_⟩
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt h.le]

/-- The real Hilbert symbol for the nontrivial quadratic extension,
defined from the scalar norm criterion. -/
def realHilbert (x : ℝ) : ℂ := by
  classical
  exact if ∃ z : ℂ, z * starRingEnd ℂ z = (x : ℂ) then 1 else -1

theorem realHilbert_neg_discriminant {a b : ℝ} (hb : 0 < b) (hΔ : a ^ 2 ≠ 4 * b) :
    realHilbert (-(model a b).Δ) = if 0 < a ^ 2 - 4 * b then -1 else 1 := by
  have hD : (model a b).Δ ≠ 0 := by
    rw [discriminant]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb.ne')) (sub_ne_zero.mpr hΔ)
  rw [realHilbert, real_scalar_norm_iff (neg_ne_zero.mpr hD), discriminant]
  have hc : 0 < 16 * b ^ 2 := by positivity
  by_cases h : 0 < a ^ 2 - 4 * b
  · simp [h, not_lt.mpr (neg_nonpos.mpr (mul_nonneg hc.le h.le))]
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (sub_ne_zero.mpr hΔ)
    simp [h, neg_pos.mpr (mul_neg_of_pos_of_neg hc hn)]

open Polynomial Filter Set
open scoped Topology

/-- On the nonnegative branch, the duplication formula attains each
nonnegative abscissa. -/
theorem exists_double_x {a b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t) :
    ∃ t : ℝ, 0 < t ∧ (t ^ 2 - b) ^ 2 = 4 * x * cubic a b t := by
  let p : ℝ[X] := X ^ 4 - C (4*x) * X^3 - C (2*b + 4*x*a) * X^2 -
    C (4*x*b) * X + C (b^2)
  have he (t : ℝ) : p.eval t = (t ^ 2 - b) ^ 2 - 4 * x * cubic a b t := by
    simp [p, cubic]
    ring
  have hd : p.degree = 4 := by
    change (X ^ 4 - C (4*x) * X^3 - C (2*b + 4*x*a) * X^2 -
      C (4*x*b) * X + C (b^2) : ℝ[X]).degree = _
    compute_degree!
  have hm : p.Monic := by
    change (X ^ 4 - C (4*x) * X^3 - C (2*b + 4*x*a) * X^2 -
      C (4*x*b) * X + C (b^2) : ℝ[X]).Monic
    monicity!
  let r := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.2 hb
  have ha : p.eval r ≤ 0 := by
    rw [he, Real.sq_sqrt hb.le, sub_self, zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hx) (hpos r hr).le)
  have hc : Continuous (fun t => p.eval t) := by
    simp_rw [he, cubic]
    fun_prop
  have htop : Tendsto (fun t => p.eval t) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg (by simp [hd]) (by simp [hm.leadingCoeff])
  obtain ⟨z, hz⟩ := Filter.eventually_atTop.1 (htop.eventually_ge_atTop (0 : ℝ))
  have hrz : r ≤ max r z := le_max_left _ _
  have hab : 0 ∈ Icc (p.eval r) (p.eval (max r z)) :=
    ⟨ha, hz _ (le_max_right _ _)⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hrz hc.continuousOn hab
  exact ⟨t, hr.trans_le ht.1, sub_eq_zero.mp ((he t).symm.trans hzero)⟩

#print axioms exists_double_x
#print axioms secant_product
#print axioms double_x
#print axioms realHilbert_neg_discriminant

end

end H2RealNorm

