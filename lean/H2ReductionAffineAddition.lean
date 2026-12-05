import H2GoodReductionPointMap

/-! Reduction of affine sums at coincident reduced abscissae. -/
namespace H2GoodReduction

open IsLocalRing Polynomial WeierstrassCurve.Affine

noncomputable section

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
variable [DecidableEq (k R)]

omit [HenselianLocalRing R] [DecidableEq (k R)] in
private theorem secant_relation {W : WeierstrassCurve.Affine R} {a b c d : R}
    (hP : W.Equation a b) (hQ : W.Equation c d) :
    (b-d)*(b+d+W.a₁*c+W.a₃) =
      (a-c)*(a^2+a*c+c^2+W.a₂*(a+c)+W.a₄-W.a₁*b) := by
  rw [equation_iff] at hP hQ
  linear_combination hP - hQ

private def slopeNum (W : WeierstrassCurve R) (a b c : R) :=
  a^2+a*c+c^2+W.a₂*(a+c)+W.a₄-W.a₁*b

private def slopeDen (W : WeierstrassCurve R) (b c d : R) :=
  b+d+W.a₁*c+W.a₃

omit [HenselianLocalRing R] [DecidableEq (k R)] in
private theorem map_slope_num (W : WeierstrassCurve R) {S : Type*} [CommRing S]
    (f : R →+* S) (a b c : R) :
    f (slopeNum W a b c) = slopeNum (W.map f) (f a) (f b) (f c) := by
  simp [slopeNum]

omit [HenselianLocalRing R] [DecidableEq (k R)] in
private theorem map_slope_den (W : WeierstrassCurve R) {S : Type*} [CommRing S]
    (f : R →+* S) (b c d : R) :
    f (slopeDen W b c d) = slopeDen (W.map f) (f b) (f c) (f d) := by
  simp [slopeDen]

omit [HenselianLocalRing R] [IsFractionRing R K] [DecidableEq (k R)] in
private theorem slope_relation (W : WeierstrassCurve R) {a b c d : K}
    (hP : (ModelK W).Equation a b) (hQ : (ModelK W).Equation c d)
    (hvert : ¬(a = c ∧ b = (ModelK W).negY c d)) :
    (ModelK W).slope a c b d * slopeDen (W.baseChange K) b c d =
      slopeNum (W.baseChange K) a b c := by
  by_cases hx : a = c
  · subst c
    have hne := not_and.mp hvert rfl
    have hy : b = d := by
      rcases Y_eq_of_X_eq hP hQ rfl with he | he
      · exact he
      · exact (hne he).elim
    subst d
    rw [slope_of_Y_ne rfl hne]
    have hD : b - (ModelK W).negY a b = slopeDen (W.baseChange K) b a b := by
      simp only [slopeDen, WeierstrassCurve.Affine.negY, ModelK]
      ring
    rw [← hD, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    simp only [slopeNum, ModelK]
    ring
  · have hh := secant_relation hP hQ
    rw [slope_of_X_ne hx]
    apply (mul_left_inj' (sub_ne_zero.mpr hx)).mp
    rw [mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), mul_comm _ (a-c)]
    exact hh

omit [DecidableEq K] [DecidableEq (k R)] in
private theorem reduction_eq_zero_of_nonintegral_x (W : WeierstrassCurve R)
    [(Modelk W).IsElliptic] {x y : K} (h : (ModelK W).Nonsingular x y)
    (hx : ¬ ∃ a : R, algebraMap R K a = x) :
    reducePoint W (Point.some x y h) = 0 := by
  have hn : ¬ ∃ a b : R, algebraMap R K a = x ∧ algebraMap R K b = y := by
    rintro ⟨a, _, ha, _⟩
    exact hx ⟨a, ha⟩
  simp only [reducePoint, dif_neg hn]
  rfl

omit [HenselianLocalRing R] [DecidableEq K] [DecidableEq (k R)] in
private theorem nonintegral_addX [IsDomain R] [IsIntegrallyClosed R]
    (W : WeierstrassCurve R) {a c : R} {l : K} (hl : ¬ ∃ s : R, algebraMap R K s = l) :
    ¬ ∃ x : R, algebraMap R K x = (ModelK W).addX (algebraMap R K a) (algebraMap R K c) l := by
  rintro ⟨x, hx⟩
  apply hl
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  let p : R[X] := X^2 + C W.a₁ * X - C (W.a₂+a+c+x)
  refine ⟨p, by dsimp [p]; monicity!, ?_⟩
  simp only [p, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    map_add, hx, addX, ModelK, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
  ring


/-- Two affine points with the same reduced two-torsion point sum to a point
reducing to infinity. A nonvertical secant or tangent has nonintegral slope. -/
theorem reducePoint_add_of_equal_two_torsion_affine [IsDomain R] [IsIntegrallyClosed R]
    (W : WeierstrassCurve R) [(Modelk W).IsElliptic] {a b c d : R}
    (hP : (ModelK (K := K) W).Nonsingular (algebraMap R K a) (algebraMap R K b))
    (hQ : (ModelK (K := K) W).Nonsingular (algebraMap R K c) (algebraMap R K d))
    (hax : residue R a = residue R c) (hby : residue R b = residue R d)
    (hneg : residue R b = (Modelk W).negY (residue R a) (residue R b)) :
    reducePoint W (Point.some _ _ hP + Point.some _ _ hQ) = 0 := by
  let i := algebraMap R K
  let j := residue R
  by_cases hv : i a = i c ∧ i b = (ModelK W).negY (i c) (i d)
  · rw [Point.add_of_Y_eq hv.1 hv.2]
    rfl
  · have hD₀ : j (slopeDen W b c d) = 0 := by
      have hh := hneg
      unfold WeierstrassCurve.Affine.negY at hh
      rw [map_slope_den]
      simp only [j, slopeDen, ← hax, ← hby, Modelk, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₃] at hh ⊢
      linear_combination hh
    have hPk : (Modelk W).Nonsingular (j a) (j b) := by
      have hh : W.toAffine.Equation a b :=
        (W.toAffine.map_equation (f := i) (IsFractionRing.injective R K) a b).mp hP.1
      exact equation_iff_nonsingular.mp (WeierstrassCurve.Affine.Equation.map j hh)
    have hN : j (slopeNum W a b c) ≠ 0 := by
      rcases ((nonsingular_iff' _ _).mp hPk).2 with hx | hy
      · intro h0
        apply hx
        rw [map_slope_num] at h0
        simp only [j, slopeNum, ← hax, Modelk, WeierstrassCurve.map_a₁,
          WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄] at h0 ⊢
        linear_combination -h0
      · apply (hy ?_).elim
        have hh := hneg
        unfold WeierstrassCurve.Affine.negY at hh
        linear_combination hh
    let l := (ModelK W).slope (i a) (i c) (i b) (i d)
    have hrel : l * i (slopeDen W b c d) = i (slopeNum W a b c) := by
      rw [map_slope_den, map_slope_num]
      exact slope_relation W hP.1 hQ.1 hv
    have hl : ¬ ∃ s : R, i s = l := by
      rintro ⟨s, hs⟩
      rw [← hs, ← map_mul] at hrel
      have hh := congrArg j ((IsFractionRing.injective R K) hrel)
      rw [map_mul, hD₀, mul_zero] at hh
      exact hN hh.symm
    rw [Point.add_some hv]
    exact reduction_eq_zero_of_nonintegral_x W _ (nonintegral_addX W hl)

/-- The coincident reduced two-torsion case for arbitrary local points
with nonidentity reduction. -/
theorem reducePoint_add_of_equal_two_torsion [IsDomain R] [IsIntegrallyClosed R]
    (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    {P Q : (ModelK (K := K) W).Point} (h₀ : reducePoint W P ≠ 0)
    (h : reducePoint W P = reducePoint W Q)
    (ht : reducePoint W P = -reducePoint W P) :
    reducePoint W (P + Q) = 0 := by
  classical
  have intCoords (T : (ModelK (K := K) W).Point) (hT : reducePoint W T ≠ 0) :
      ∃ (a b : R) (hn : (ModelK W).Nonsingular (algebraMap R K a) (algebraMap R K b)),
        T = Point.some _ _ hn := by
    cases T with
    | zero => exact (hT rfl).elim
    | some x y hxy =>
      by_cases hi : ∃ a b : R, algebraMap R K a = x ∧ algebraMap R K b = y
      · obtain ⟨a, b, ha, hb⟩ := hi
        subst x
        subst y
        exact ⟨a, b, hxy, rfl⟩
      · exact (hT (by simp only [reducePoint, dif_neg hi]; rfl)).elim
  obtain ⟨a, b, hp, rfl⟩ := intCoords P h₀
  obtain ⟨c, d, hq, rfl⟩ := intCoords Q (fun hz => h₀ (h.trans hz))
  rw [reducePoint_integral W, reducePoint_integral W] at h
  rw [reducePoint_integral W, Point.neg_some] at ht
  exact reducePoint_add_of_equal_two_torsion_affine W hp hq
    (Point.some.inj h).1 (Point.some.inj h).2 (Point.some.inj ht).2

#print axioms reducePoint_add_of_equal_two_torsion

#print axioms slope_relation
#print axioms nonintegral_addX

end

end H2GoodReduction
