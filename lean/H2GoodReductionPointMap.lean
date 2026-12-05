import H2GoodReductionKernel
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Reduction of good integral Weierstrass points on their coordinate charts. -/
namespace H2GoodReduction

open IsLocalRing Polynomial
open WeierstrassCurve.Affine

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

abbrev Modelk (W : WeierstrassCurve R) := (W.map (residue R)).toAffine

omit [IsDomain R] in
private theorem reduces_equation (W : WeierstrassCurve R) {a b : R} {x y : K}
    (ha : algebraMap R K a = x) (hb : algebraMap R K b = y)
    (h : (ModelK (K := K) W).Equation x y) :
    (Modelk W).Equation (residue R a) (residue R b) := by
  apply (equation_iff _ _).mpr
  apply congrArg (residue R)
  apply (IsFractionRing.injective R K)
  rw [equation_iff] at h
  simpa only [map_add, map_mul, map_pow, ha, hb, ModelK, Modelk,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using h

/-- Coordinate reduction as a function. Points without integral affine coordinates
are assigned to infinity. -/
def reducePoint (W : WeierstrassCurve R) [(Modelk W).IsElliptic] :
    (ModelK (K := K) W).Point → (Modelk W).Point
  | .zero => .zero
  | .some x y h => by
    classical
    by_cases hxy : ∃ a b : R, algebraMap R K a = x ∧ algebraMap R K b = y
    · let a := hxy.choose
      let b := hxy.choose_spec.choose
      exact Point.some (residue R a) (residue R b)
        (equation_iff_nonsingular.mp
          (reduces_equation W hxy.choose_spec.choose_spec.1 hxy.choose_spec.choose_spec.2 h.1))
    · exact .zero

omit [IsDomain R] in
theorem reducePoint_integral (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    {a b : R} (h : (ModelK (K := K) W).Nonsingular (algebraMap R K a) (algebraMap R K b)) :
    reducePoint W (Point.some _ _ h) =
      Point.some (residue R a) (residue R b)
        (equation_iff_nonsingular.mp (reduces_equation W rfl rfl h.1)) := by
  classical
  have hex : ∃ a' b' : R, algebraMap R K a' = algebraMap R K a ∧
      algebraMap R K b' = algebraMap R K b := ⟨a, b, rfl, rfl⟩
  simp only [reducePoint, dif_pos hex, Point.some.injEq]
  exact ⟨congrArg (residue R)
    ((IsFractionRing.injective R K) hex.choose_spec.choose_spec.1),
    congrArg (residue R) ((IsFractionRing.injective R K) hex.choose_spec.choose_spec.2)⟩

omit [IsDomain R] in
/-- Hensel lifting gives surjectivity of coordinate reduction. -/
theorem reducePoint_surjective (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    [(ModelK (K := K) W).IsElliptic] :
    Function.Surjective (reducePoint (K := K) W) := by
  intro P
  cases P with
  | zero => exact ⟨.zero, rfl⟩
  | some x y h =>
    obtain ⟨a, b, he, ha, hb⟩ := lift_affine W.toAffine h
    have hK : (ModelK (K := K) W).Nonsingular (algebraMap R K a) (algebraMap R K b) :=
      equation_iff_nonsingular.mp ((W.toAffine.map_equation (f := algebraMap R K) (IsFractionRing.injective R K) a b).mpr he)
    exact ⟨Point.some _ _ hK,
      (reducePoint_integral W hK).trans ((Point.some.injEq ..).mpr ⟨ha, hb⟩)⟩

section Secants

variable [DecidableEq K] [DecidableEq (k R)]

omit [IsDomain R] in
/-- Coordinate reduction preserves the secant law when the two reduced
abscissae are distinct. -/
theorem reducePoint_add_of_distinct_residue_x (W : WeierstrassCurve R)
    [(Modelk W).IsElliptic] {a b c d : R}
    (hP : (ModelK (K := K) W).Nonsingular (algebraMap R K a) (algebraMap R K b))
    (hQ : (ModelK (K := K) W).Nonsingular (algebraMap R K c) (algebraMap R K d))
    (hac : residue R a ≠ residue R c) :
    reducePoint W (Point.some _ _ hP + Point.some _ _ hQ) =
      reducePoint W (Point.some _ _ hP) + reducePoint W (Point.some _ _ hQ) := by
  let i := algebraMap R K
  let j := residue R
  have hk : i a ≠ i c := fun h => hac (congrArg j (IsFractionRing.injective R K h))
  have hu : IsUnit (a - c) := (residue_ne_zero_iff_isUnit _).mp
    (by simpa only [map_sub] using sub_ne_zero.mpr hac)
  obtain ⟨u, heu⟩ := hu
  let l := (b - d) * (↑u⁻¹ : R)
  have hl : l * (a-c) = b-d := by rw [← heu]; simp [l, mul_assoc]
  have hlK : (ModelK (K := K) W).slope (i a) (i c) (i b) (i d) = i l := by
    rw [slope_of_X_ne hk, div_eq_iff (sub_ne_zero.mpr hk)]
    simpa only [i, map_mul, map_sub] using (congrArg i hl).symm
  have hlk : (Modelk W).slope (j a) (j c) (j b) (j d) = j l := by
    rw [slope_of_X_ne hac, div_eq_iff (sub_ne_zero.mpr hac)]
    simpa only [j, map_mul, map_sub] using (congrArg j hl).symm
  let x := W.toAffine.addX a c l
  let y := W.toAffine.addY a c b l
  have hKx : (ModelK (K := K) W).addX (i a) (i c) (i l) = i x :=
    W.toAffine.map_addX i a c l
  have hKy : (ModelK (K := K) W).addY (i a) (i c) (i b) (i l) = i y :=
    W.toAffine.map_addY i a b c l
  have hkx : (Modelk W).addX (j a) (j c) (j l) = j x := W.toAffine.map_addX j a c l
  have hky : (Modelk W).addY (j a) (j c) (j b) (j l) = j y := W.toAffine.map_addY j a b c l
  have hmap := Point.add_of_X_ne hk (h₁ := hP) (h₂ := hQ)
  have hxy : (ModelK (K := K) W).Nonsingular (i x) (i y) := by
    have hh := nonsingular_add hP hQ (fun h => hk h.1)
    rw [hlK, hKx, hKy] at hh
    exact hh
  have hsum : Point.some _ _ hP + Point.some _ _ hQ = Point.some (i x) (i y) hxy := by
    rw [hmap]
    exact (Point.some.injEq ..).mpr ⟨by rw [hlK, hKx], by rw [hlK, hKy]⟩
  rw [hsum, reducePoint_integral W, reducePoint_integral W, reducePoint_integral W,
    Point.add_of_X_ne hac]
  exact (Point.some.injEq ..).mpr ⟨by rw [hlk, hkx], by rw [hlk, hky]⟩

end Secants

section Valuation

variable [ValuationRing R] [IsIntegrallyClosed R] [NeZero (2 : K)]

omit [IsDomain R] [HenselianLocalRing R] [ValuationRing R] [NeZero (2 : K)] in
private theorem integral_y_of_integral_x (W : WeierstrassCurve R) {a : R} {y : K}
    (h : (ModelK (K := K) W).Equation (algebraMap R K a) y) :
    ∃ b : R, algebraMap R K b = y := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  let p : R[X] := X^2 + C (W.a₁*a + W.a₃) * X -
    C (a^3 + W.a₂*a^2 + W.a₄*a + W.a₆)
  refine ⟨p, by dsimp [p]; monicity!, ?_⟩
  rw [equation_iff] at h
  simp only [p, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    map_pow, map_add, map_mul, ModelK, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h ⊢
  linear_combination h

omit [NeZero (2 : K)] in
/-- Coordinate reduction has the expected identity fibre over a valuation ring. -/
theorem reducePoint_eq_zero_iff (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    (P : (ModelK (K := K) W).Point) :
    reducePoint W P = 0 ↔ NearIdentity W P := by
  classical
  cases P with
  | zero => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | some x y h =>
    constructor
    · intro hred
      have hnon : ¬ ∃ a : R, algebraMap R K a = x := by
        rintro ⟨a, ha⟩
        have hx := h.1
        rw [← ha] at hx
        obtain ⟨b, hb⟩ := integral_y_of_integral_x W hx
        subst x
        subst y
        rw [reducePoint_integral W h] at hred
        exact Point.some_ne_zero _ hred
      have hx0 : x ≠ 0 := fun h0 => hnon ⟨0, by simp [h0]⟩
      obtain ⟨s, hs⟩ := (ValuationRing.isFractionRing_iff (𝒪 := R) (K := K)).mp inferInstance |>.1 x
      rcases hs with hs | hs
      · exact (hnon ⟨s, hs.symm⟩).elim
      · refine ⟨hx0, s, hs.symm, ?_⟩
        by_contra hn
        obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit s).mp hn
        apply hnon
        refine ⟨↑u⁻¹, ?_⟩
        have hi : algebraMap R K (↑u : R) = x⁻¹ := hu ▸ hs.symm
        change (↑((Units.map (algebraMap R K).toMonoidHom) u)⁻¹ : K) = x
        rw [Units.val_inv_eq_inv_val]
        change (algebraMap R K (↑u : R))⁻¹ = x
        rw [hi, inv_inv]
    · rintro ⟨hx, s, hs, hs0⟩
      have hn : ¬ ∃ a b : R, algebraMap R K a = x ∧ algebraMap R K b = y := by
        rintro ⟨a, b, ha, _⟩
        have hprod : s * a = 1 := (IsFractionRing.injective R K) (by
          rw [map_mul, hs, ha, inv_mul_cancel₀ hx, map_one])
        have he := congrArg (residue R) hprod
        rw [map_mul, hs0, zero_mul, map_one] at he
        exact zero_ne_one he
      simp only [reducePoint, dif_neg hn]
      rfl

/-- Once coordinate reduction is supplied as a homomorphism, both surjectivity
and unique halving in its kernel follow from the checked point theorems. -/
theorem geometric_reduction_hypotheses [DecidableEq K] [DecidableEq (k R)]
    (W : WeierstrassCurve R) [(Modelk W).IsElliptic] [(ModelK (K := K) W).IsElliptic]
    (h2 : (2 : k R) ≠ 0)
    (r : (ModelK (K := K) W).Point →ₗ[ℤ] (Modelk W).Point)
    (hr : ∀ P, r P = reducePoint W P) :
    Function.Surjective r ∧ Function.Bijective (fun P : LinearMap.ker r => (2 : ℕ) • P) := by
  constructor
  · intro y
    obtain ⟨P, hP⟩ := reducePoint_surjective (K := K) W y
    exact ⟨P, (hr P).trans hP⟩
  · apply doubling_bijective_of_near_identity W h2
    intro P
    rw [LinearMap.mem_ker, hr, reducePoint_eq_zero_iff]

end Valuation

#print axioms reducePoint_surjective
#print axioms reducePoint_eq_zero_iff
#print axioms reducePoint_add_of_distinct_residue_x
#print axioms geometric_reduction_hypotheses

end

end H2GoodReduction
