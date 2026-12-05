import H2RealNorm

/-! The norm subgroup of a real Weierstrass curve in coordinates. -/
namespace H2RealNorm

open WeierstrassCurve.Affine

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (a b : ℝ)

abbrev W := model a b
abbrev WR := (W a b).baseChange ℝ
abbrev WC := (W a b).baseChange ℂ

theorem baseChange_model (F : Type*) [Field F] [Algebra ℝ F] :
    (model a b).baseChange F = model (algebraMap ℝ F a) (algebraMap ℝ F b) := by
  ext <;> simp [model, WeierstrassCurve.baseChange, WeierstrassCurve.map]

@[simp] theorem real_model : WR a b = model a b := by
  change (model a b).baseChange ℝ = model a b
  rw [baseChange_model]
  rfl

@[simp] theorem complex_model : WC a b = model (a : ℂ) (b : ℂ) :=
  baseChange_model a b ℂ

abbrev embed : (WR a b).Point →+ (WC a b).Point :=
  Point.baseChange (W' := W a b) ℝ ℂ

abbrev conjugation : (WC a b).Point →+ (WC a b).Point :=
  Point.map (W' := W a b) (RCLike.conjAe (K := ℂ)).toAlgHom

def IsNorm (P : (WR a b).Point) : Prop :=
  ∃ Q : (WC a b).Point, embed a b P = Q + conjugation a b Q

theorem conjugation_embed (P : (WR a b).Point) :
    conjugation a b (embed a b P) = embed a b P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [embed, conjugation, Point.map_some, Point.some.injEq]
    exact ⟨Complex.conj_ofReal x, Complex.conj_ofReal y⟩

theorem double_isNorm (P : (WR a b).Point) : IsNorm a b (P + P) := by
  exact ⟨embed a b P, by rw [map_add, conjugation_embed]⟩

theorem neg_isNorm {P : (WR a b).Point} (h : IsNorm a b P) : IsNorm a b (-P) := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨-Q, by rw [map_neg, map_neg, hQ, neg_add]⟩

/-- Every point on the unbounded branch is a double of a real point. -/
theorem isNorm_of_nonneg_x [hE : (model a b).IsElliptic]
    (hb : 0 < b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t)
    {x y : ℝ} (hP : (WR a b).Nonsingular x y) (hx : 0 ≤ x) :
    IsNorm a b (Point.some x y hP) := by
  obtain ⟨t, ht, hquartic⟩ := exists_double_x hb hx hpos
  let v := Real.sqrt (cubic a b t)
  have hv : 0 < v := Real.sqrt_pos.2 (hpos t ht)
  have he : v ^ 2 = cubic a b t := Real.sq_sqrt (hpos t ht).le
  have hn : (WR a b).Nonsingular t v := by
    rw [real_model]
    exact (equation_iff_nonsingular (W := model a b)).mp ((equation a b t v).mpr he)
  have hnY : v ≠ (WR a b).negY t v := by
    rw [real_model, negY_model]
    linarith
  let l := (WR a b).slope t t v v
  have hxD : (WR a b).addX t t l = x := by
    dsimp [l]
    rw [real_model]
    change (model a b).addX t t ((model a b).slope t t v v) = x
    rw [double_x hv.ne' he, he, hquartic]
    field_simp [(hpos t ht).ne']
  have hD := double_isNorm a b (Point.some t v hn)
  rw [Point.add_self_of_Y_ne hnY] at hD
  rcases Point.X_eq_iff.mp hxD with h | h
  · rwa [h] at hD
  · rw [h] at hD
    simpa only [neg_neg] using neg_isNorm a b hD


/-- For distinct conjugate abscissae, the abscissa of their sum is
nonnegative whenever the sum has real coordinates. -/
private theorem nonneg_of_conj_secant {x y : ℂ} {p : ℝ} (hx : x ≠ starRingEnd ℂ x)
    (hy : y ^ 2 = cubic (a : ℂ) (b : ℂ) x)
    (hp : ((p : ℂ)) = ((y - starRingEnd ℂ y) / (x - starRingEnd ℂ x)) ^ 2 -
      (a : ℂ) - x - starRingEnd ℂ x) : 0 ≤ p := by
  let c := starRingEnd ℂ
  let l := (y - c y) / (x - c x)
  let k := y - l * x
  have hd : l * (x - c x) = y - c y :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
  have hl : c l = l := by
    change c ((y - c y) / (x - c x)) = _
    simp only [c, map_div₀, map_sub, Complex.conj_conj]
    rw [← neg_sub y (starRingEnd ℂ y), ← neg_sub x (starRingEnd ℂ x), neg_div_neg_eq]
  have hk : c k = k := by
    change c (y - l * x) = _
    rw [map_sub, map_mul, hl]
    dsimp [k]
    linear_combination hd
  have hy₁ : l * x + k = y := by dsimp [k]; ring
  have hy₂ : l * c x + k = c y := by
    dsimp [k]
    linear_combination -hd
  have hcy : (c y) ^ 2 = cubic (a : ℂ) (b : ℂ) (c x) := by
    simpa only [c, cubic, map_mul, map_add, map_pow, Complex.conj_ofReal] using congrArg c hy
  have H₁ : (l * x + k) ^ 2 = cubic (a : ℂ) (b : ℂ) x := by rwa [hy₁]
  have H₂ : (l * c x + k) ^ 2 = cubic (a : ℂ) (b : ℂ) (c x) := by rwa [hy₂]
  have h := secant_product hx H₁ H₂
  change x * c x * (l ^ 2 - (a : ℂ) - x - c x) = k ^ 2 at h
  change (p : ℂ) = l ^ 2 - (a : ℂ) - x - c x at hp
  rw [← hp] at h
  have hx0 : x ≠ 0 := by
    intro hz
    apply hx
    simp [hz]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hk
  have hn : 0 < Complex.normSq x := (Complex.normSq_pos).mpr hx0
  rw [show x * c x = (Complex.normSq x : ℂ) from Complex.mul_conj x, hr,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
  by_contra! hneg
  exact (not_lt_of_ge (sq_nonneg r)) (h ▸ mul_neg_of_pos_of_neg hn hneg)

/-- A finite real point in the complex norm image has nonnegative abscissa
on the translated model. -/
theorem nonneg_x_of_isNorm {p q : ℝ} (hP : (WR a b).Nonsingular p q)
    (h : IsNorm a b (Point.some p q hP)) : 0 ≤ p := by
  obtain ⟨Q, hQ⟩ := h
  cases Q with
  | zero =>
    simp only [embed, conjugation, Point.map_some] at hQ
    contradiction
  | some x y hC =>
    have he : y ^ 2 = cubic (a : ℂ) (b : ℂ) x := by
      have hh := hC.1
      rwa [complex_model, equation] at hh
    simp only [embed, conjugation, Point.map_some] at hQ
    let c := starRingEnd ℂ
    have hconj : (WC a b).Nonsingular (c x) (c y) :=
      ((W a b).baseChange_nonsingular (RCLike.conjAe (K := ℂ)).toAlgHom.injective ..).mpr hC
    change Point.some (p : ℂ) (q : ℂ) _ =
      Point.some x y hC + Point.some (c x) (c y) hconj at hQ
    by_cases hx : x = c x
    · have hnot : ¬ (Point.some x y hC = -(Point.some (c x) (c y) hconj)) := by
        intro h
        have hh : Point.some x y hC + Point.some (c x) (c y) hconj = 0 := by
          rw [h, neg_add_cancel]
        rw [hh] at hQ
        contradiction
      have hy : y = c y := by
        rcases Point.X_eq_iff.mp hx with hh | hh
        · exact (Point.some.inj hh).2
        · exact (hnot hh).elim
      have hY : y ≠ (WC a b).negY x y := by
        intro hY
        rw [Point.add_of_Y_eq hx (by rwa [← hx, ← hy])] at hQ
        contradiction
      have hy0 : y ≠ 0 := by
        intro hh
        exact hY (by rw [complex_model, negY_model, hh, neg_zero])
      have hn : ¬ (x = c x ∧ y = (WC a b).negY (c x) (c y)) :=
        fun H => hY (by simpa only [← hx, ← hy] using H.2)
      rw [Point.add_some hn] at hQ
      have hp := (Point.some.inj hQ).1
      rw [← hx, ← hy, complex_model] at hp
      change (p : ℂ) = (model (a : ℂ) (b : ℂ)).addX x x
        ((model (a : ℂ) (b : ℂ)).slope x x y y) at hp
      rw [double_x hy0 he] at hp
      obtain ⟨rx, hrx⟩ := Complex.conj_eq_iff_real.mp hx.symm
      obtain ⟨ry, hry⟩ := Complex.conj_eq_iff_real.mp hy.symm
      rw [hrx, hry, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj] at hp
      rw [hp]
      positivity
    · rw [Point.add_of_X_ne hx] at hQ
      have hp := (Point.some.inj hQ).1
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx, complex_model] at hp
      change (p : ℂ) = (model (a : ℂ) (b : ℂ)).addX x (c x) ((y - c y) / (x - c x)) at hp
      rw [addX_model] at hp
      exact nonneg_of_conj_secant a b hx he hp

#print axioms nonneg_x_of_isNorm

#print axioms double_isNorm
#print axioms isNorm_of_nonneg_x

end

end H2RealNorm

