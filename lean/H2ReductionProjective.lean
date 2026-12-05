import H2GoodReductionPointMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-! Primitive projective representatives and good reduction of distinct points. -/
namespace H2GoodReduction

open IsLocalRing
open WeierstrassCurve.Projective WeierstrassCurve.Projective.Point
open scoped WeierstrassCurve.Projective

local notation "x" => (0 : Fin 3)
local notation "y" => (1 : Fin 3)
local notation "z" => (2 : Fin 3)

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R] [ValuationRing R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
variable [DecidableEq (k R)]

private abbrev WK (W : WeierstrassCurve R) := (W.baseChange K).toProjective
private abbrev Wk (W : WeierstrassCurve R) := (W.map (residue R)).toProjective

omit [HenselianLocalRing R] [DecidableEq K] [DecidableEq (k R)] in
private theorem normalize_rep (p : Fin 3 → K) (hp : p ≠ 0) :
    ∃ (r : Fin 3 → R), (∃ i, r i = 1) ∧ (algebraMap R K ∘ r) ≈ p := by
  let v := ValuationRing.valuation R K
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => v (p i)) Finset.univ_nonempty
  have hj0 : p j ≠ 0 := by
    intro hz
    apply hp
    funext i
    have hh := hj i (Finset.mem_univ _)
    rw [hz, map_zero, le_zero_iff, Valuation.zero_iff] at hh
    exact hh
  have hr (i : Fin 3) : ∃ a : R, algebraMap R K a = p i / p j := by
    apply (ValuationRing.mem_integer_iff R K _).mp
    show v (p i / p j) ≤ 1
    rw [v.map_div]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hj0))).mpr
      (hj i (Finset.mem_univ _))
  choose r hrs using hr
  refine ⟨r, ⟨j, IsFractionRing.injective R K ?_⟩, ?_⟩
  · rw [hrs, div_self hj0, map_one]
  · refine ⟨(Units.mk0 (p j) hj0)⁻¹, ?_⟩
    funext i
    change (p j)⁻¹ * p i = algebraMap R K (r i)
    rw [hrs, div_eq_mul_inv, mul_comm]

private theorem nonsingular_of_primitive (W : WeierstrassCurve.Projective K)
    [W.toAffine.IsElliptic] {p : Fin 3 → K} (h : W.Equation p) (hp : p ≠ 0) :
    W.Nonsingular p := by
  by_cases hz : p z = 0
  · have hx : p x = 0 := X_eq_zero_of_Z_eq_zero h hz
    have hy : p y ≠ 0 := by
      intro hy
      apply hp
      funext i
      fin_cases i <;> first | exact hx | exact hy | exact hz
    exact (nonsingular_of_Z_eq_zero hz).mpr ⟨h, Or.inr (by simpa [hx] using pow_ne_zero 2 hy)⟩
  · exact (nonsingular_of_Z_ne_zero hz).mpr
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((equation_of_Z_ne_zero hz).mp h))

omit [DecidableEq K] in
private theorem primitive_of_nonsingular {W : WeierstrassCurve.Projective K}
    {p : Fin 3 → K} (hp : W.Nonsingular p) : p ≠ 0 := by
  intro h
  subst p
  have hz : (0 : Fin 3 → K) z = 0 := rfl
  exact Y_ne_zero_of_Z_eq_zero hp hz rfl

theorem affine_rep_reduce (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    (p : Fin 3 → R) (hP : (WK (K := K) W).Nonsingular (algebraMap R K ∘ p))
    (hp : (Wk W).Nonsingular (residue R ∘ p)) :
    reducePoint W (toAffine (WK (K := K) W) (algebraMap R K ∘ p)) =
      toAffine (Wk W) (residue R ∘ p) := by
  classical
  let i := algebraMap R K
  let j := residue R
  change _ = toAffine (Wk W) (j ∘ p)
  by_cases hz : j (p z) = 0
  · rw [toAffine_of_Z_eq_zero (show (j ∘ p) z = 0 from hz)]
    by_cases hZ : i (p z) = 0
    · rw [toAffine_of_Z_eq_zero (show (i ∘ p) z = 0 from hZ)]
      rfl
    · rw [toAffine_of_Z_ne_zero hP (show (i ∘ p) z ≠ 0 from hZ)]
      have hn : ¬ ∃ a b : R, i a = i (p x) / i (p z) ∧ i b = i (p y) / i (p z) := by
        rintro ⟨a, b, _, hb⟩
        have hby : b * p z = p y := (IsFractionRing.injective R K) (by
          rw [map_mul, hb, div_mul_cancel₀ _ hZ])
        have hy : j (p y) ≠ 0 := Y_ne_zero_of_Z_eq_zero hp hz
        apply hy
        rw [← hby, map_mul, hz, mul_zero]
      simp only [reducePoint, Function.comp_apply]
      split
      · rename_i h
        exact (hn h).elim
      · rfl
  · have hZ : i (p z) ≠ 0 := fun h => hz (by
      have hh := (IsFractionRing.injective R K) (h.trans (map_zero i).symm)
      rw [hh, map_zero])
    obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit (p z)).mp hz
    let a := p x * (↑u⁻¹ : R)
    let b := p y * (↑u⁻¹ : R)
    have ha : a * p z = p x := by rw [← hu]; simp [a, mul_assoc]
    have hb : b * p z = p y := by rw [← hu]; simp [b, mul_assoc]
    have hax : i a = i (p x) / i (p z) := (eq_div_iff hZ).mpr (by rw [← map_mul, ha])
    have hby : i b = i (p y) / i (p z) := (eq_div_iff hZ).mpr (by rw [← map_mul, hb])
    have hak : j a = j (p x) / j (p z) := (eq_div_iff hz).mpr (by rw [← map_mul, ha])
    have hbk : j b = j (p y) / j (p z) := (eq_div_iff hz).mpr (by rw [← map_mul, hb])
    rw [toAffine_of_Z_ne_zero hP (show (i ∘ p) z ≠ 0 from hZ),
      toAffine_of_Z_ne_zero hp (show (j ∘ p) z ≠ 0 from hz)]
    have hN := (nonsingular_of_Z_ne_zero (show (i ∘ p) z ≠ 0 from hZ)).mp hP
    have hab : (ModelK W).Nonsingular (i a) (i b) := by rwa [hax, hby]
    have he : WeierstrassCurve.Affine.Point.some _ _ hN =
        WeierstrassCurve.Affine.Point.some _ _ hab :=
      (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hax.symm, hby.symm⟩
    rw [he, reducePoint_integral W hab]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hak, hbk⟩


private theorem integral_proj_rep (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    (P : (ModelK (K := K) W).Point) :
    ∃ (r : Fin 3 → R),
      (WK (K := K) W).Nonsingular (algebraMap R K ∘ r) ∧
      (Wk W).Nonsingular (residue R ∘ r) ∧
      toAffine (WK (K := K) W) (algebraMap R K ∘ r) = P := by
  let e := toAffineAddEquiv (WK (K := K) W)
  let Q := e.symm P
  have hQ : e Q = P := e.apply_symm_apply P
  rcases Q with @⟨⟨p⟩, hp⟩
  have he : toAffine (WK (K := K) W) p = P := hQ
  obtain ⟨r, hr, hq⟩ := normalize_rep (R := R) p (primitive_of_nonsingular hp)
  have hn := (nonsingular_of_equiv (W' := WK (K := K) W) hq).mpr hp
  have hR : W.toProjective.Equation r :=
    (map_equation (W' := W.toProjective) (f := algebraMap R K)
      (IsFractionRing.injective R K) r).mp hn.1
  have hk : (Wk W).Equation (residue R ∘ r) :=
    WeierstrassCurve.Projective.Equation.map (residue R) hR
  have hrk : residue R ∘ r ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hr
    have hh := congrFun h i
    change residue R (r i) = 0 at hh
    rw [hi, map_one] at hh
    exact one_ne_zero hh
  exact ⟨r, hn, nonsingular_of_primitive (Wk W) hk hrk, (toAffine_of_equiv hq).trans he⟩

private theorem residue_equiv_of_equiv
    (W : WeierstrassCurve R) {p q : Fin 3 → R}
    (hp : (Wk W).Nonsingular (residue R ∘ p)) (hq : (Wk W).Nonsingular (residue R ∘ q))
    (h : (algebraMap R K ∘ p) ≈ (algebraMap R K ∘ q)) :
    (residue R ∘ p) ≈ (residue R ∘ q) := by
  let i := algebraMap R K
  let j := residue R
  have hx : j (p x) * j (q z) = j (q x) * j (p z) := by
    rw [← map_mul, ← map_mul]
    apply congrArg j
    apply IsFractionRing.injective R K
    simpa only [map_mul, Function.comp_apply] using X_eq_of_equiv h
  have hy : j (p y) * j (q z) = j (q y) * j (p z) := by
    rw [← map_mul, ← map_mul]
    apply congrArg j
    apply IsFractionRing.injective R K
    simpa only [map_mul, Function.comp_apply] using Y_eq_of_equiv h
  by_cases hpz : j (p z) = 0
  · have hqz : j (q z) = 0 := by
      rw [hpz, mul_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left (Y_ne_zero_of_Z_eq_zero hp hpz)
    exact equiv_of_Z_eq_zero hp hq hpz hqz
  · have hqz : j (q z) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hy
      exact (Y_ne_zero_of_Z_eq_zero hq hz)
        ((mul_eq_zero.mp hy.symm).resolve_right hpz)
    exact equiv_of_X_eq_of_Y_eq hpz hqz hx hy

/-- Distinct reduced points admit the same projective secant law on both fibres.
This includes the case where one of the two points reduces to infinity. -/
theorem reducePoint_add_of_distinct_reductions (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    {P Q : (ModelK (K := K) W).Point} (h : reducePoint W P ≠ reducePoint W Q) :
    reducePoint W (P + Q) = reducePoint W P + reducePoint W Q := by
  let i := algebraMap R K
  let j := residue R
  obtain ⟨p, hp, hp', hP⟩ := integral_proj_rep W P
  obtain ⟨q, hq, hq', hQ⟩ := integral_proj_rep W Q
  have hne' : ¬ (j ∘ p) ≈ (j ∘ q) := by
    intro he
    apply h
    rw [← hP, ← hQ, affine_rep_reduce W p hp hp', affine_rep_reduce W q hq hq']
    exact toAffine_of_equiv he
  have hne : ¬ (i ∘ p) ≈ (i ∘ q) := fun he => hne' (residue_equiv_of_equiv W hp' hq' he)
  let r := W.toProjective.addXYZ p q
  have hr : (WK (K := K) W).add (i ∘ p) (i ∘ q) = i ∘ r := by
    rw [add_of_not_equiv hne]
    exact map_addXYZ (W' := W.toProjective) i p q
  have hr' : (Wk W).add (j ∘ p) (j ∘ q) = j ∘ r := by
    rw [add_of_not_equiv hne']
    exact map_addXYZ (W' := W.toProjective) j p q
  have hNr : (WK (K := K) W).Nonsingular (i ∘ r) := hr ▸ nonsingular_add hp hq
  have hNr' : (Wk W).Nonsingular (j ∘ r) := hr' ▸ nonsingular_add hp' hq'
  rw [← hP, ← hQ, affine_rep_reduce W p hp hp', affine_rep_reduce W q hq hq',
    ← toAffine_add hp hq, ← toAffine_add hp' hq', hr, hr']
  exact affine_rep_reduce W r hNr hNr'

/-- The projective duplication polynomials specialize over the valuation ring. -/
theorem reducePoint_double (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    (P : (ModelK (K := K) W).Point) :
    reducePoint W (P + P) = reducePoint W P + reducePoint W P := by
  let i := algebraMap R K
  let j := residue R
  obtain ⟨p, hp, hp', hP⟩ := integral_proj_rep W P
  let r := W.toProjective.dblXYZ p
  have hr : (WK (K := K) W).add (i ∘ p) (i ∘ p) = i ∘ r := by
    rw [add_of_equiv (Setoid.refl _)]
    exact map_dblXYZ (W' := W.toProjective) i p
  have hr' : (Wk W).add (j ∘ p) (j ∘ p) = j ∘ r := by
    rw [add_of_equiv (Setoid.refl _)]
    exact map_dblXYZ (W' := W.toProjective) j p
  have hNr : (WK (K := K) W).Nonsingular (i ∘ r) := hr ▸ nonsingular_add hp hp
  have hNr' : (Wk W).Nonsingular (j ∘ r) := hr' ▸ nonsingular_add hp' hp'
  rw [← hP, affine_rep_reduce W p hp hp', ← toAffine_add hp hp, ← toAffine_add hp' hp', hr, hr']
  exact affine_rep_reduce W r hNr hNr'

/-- Inversion specializes on primitive projective representatives. -/
theorem reducePoint_neg (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    (P : (ModelK (K := K) W).Point) :
    reducePoint W (-P) = -reducePoint W P := by
  let i := algebraMap R K
  let j := residue R
  obtain ⟨p, hp, hp', hP⟩ := integral_proj_rep W P
  let r := W.toProjective.neg p
  have hr : (WK (K := K) W).neg (i ∘ p) = i ∘ r :=
    WeierstrassCurve.Projective.map_neg (W' := W.toProjective) i p
  have hr' : (Wk W).neg (j ∘ p) = j ∘ r :=
    WeierstrassCurve.Projective.map_neg (W' := W.toProjective) j p
  have hNr : (WK (K := K) W).Nonsingular (i ∘ r) := hr ▸ nonsingular_neg hp
  have hNr' : (Wk W).Nonsingular (j ∘ r) := hr' ▸ nonsingular_neg hp'
  rw [← hP, affine_rep_reduce W p hp hp', ← toAffine_neg hp, ← toAffine_neg hp', hr, hr']
  exact affine_rep_reduce W r hNr hNr'

#print axioms reducePoint_add_of_distinct_reductions
#print axioms reducePoint_double
#print axioms reducePoint_neg

#print axioms affine_rep_reduce

end

end H2GoodReduction
