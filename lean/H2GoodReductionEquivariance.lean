import H2GoodReductionPointMap

/-! Equivariance of coordinate reduction under compatible actions on the
valuation ring, its fraction field, and its residue field. -/
namespace H2GoodReduction

open IsLocalRing
open WeierstrassCurve.Affine

noncomputable section

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem reducePoint_equivariant (W : WeierstrassCurve R) [(Modelk W).IsElliptic]
    (σR : R ≃+* R) (σK : K ≃+* K) (σk : k R ≃+* k R)
    (hK : ∀ a, algebraMap R K (σR a) = σK (algebraMap R K a))
    (hk : ∀ a, residue R (σR a) = σk (residue R a))
    (actK : (ModelK (K := K) W).Point → (ModelK (K := K) W).Point)
    (actk : (Modelk W).Point → (Modelk W).Point)
    (hK₀ : actK 0 = 0) (hk₀ : actk 0 = 0)
    (hKp : ∀ x y (h : (ModelK (K := K) W).Nonsingular x y),
      ∃ ht : (ModelK (K := K) W).Nonsingular (σK x) (σK y),
        actK (Point.some x y h) = Point.some (σK x) (σK y) ht)
    (hkp : ∀ x y (h : (Modelk W).Nonsingular x y),
      ∃ ht : (Modelk W).Nonsingular (σk x) (σk y),
        actk (Point.some x y h) = Point.some (σk x) (σk y) ht)
    (P : (ModelK (K := K) W).Point) :
    reducePoint W (actK P) = actk (reducePoint W P) := by
  classical
  cases P with
  | zero =>
    change reducePoint W (actK 0) = actk 0
    rw [hK₀, hk₀]
    rfl
  | some x y h =>
    obtain ⟨ht, ht'⟩ := hKp x y h
    rw [ht']
    by_cases hxy : ∃ a b : R, algebraMap R K a = x ∧ algebraMap R K b = y
    · obtain ⟨a, b, ha, hb⟩ := hxy
      subst x
      subst y
      have ha' := hK a
      have hb' := hK b
      have htab : (ModelK (K := K) W).Nonsingular
          (algebraMap R K (σR a)) (algebraMap R K (σR b)) := by
        rwa [ha', hb']
      have hpoint : Point.some _ _ ht = Point.some _ _ htab :=
        (Point.some.injEq ..).mpr ⟨ha'.symm, hb'.symm⟩
      rw [hpoint, reducePoint_integral W, reducePoint_integral W]
      have he : W.toAffine.Equation a b :=
        (W.toAffine.map_equation (f := algebraMap R K) (IsFractionRing.injective R K) a b).mp h.1
      have hres : (Modelk W).Nonsingular (residue R a) (residue R b) :=
        equation_iff_nonsingular.mp (WeierstrassCurve.Affine.Equation.map (residue R) he)
      obtain ⟨_, hh⟩ := hkp (residue R a) (residue R b) hres
      rw [hh]
      exact (Point.some.injEq ..).mpr ⟨hk a, hk b⟩
    · have hnot : ¬ ∃ a b : R, algebraMap R K a = σK x ∧ algebraMap R K b = σK y := by
        rintro ⟨a, b, ha, hb⟩
        obtain ⟨a', rfl⟩ := σR.surjective a
        obtain ⟨b', rfl⟩ := σR.surjective b
        rw [hK] at ha hb
        exact hxy ⟨a', b', σK.injective ha, σK.injective hb⟩
      simp only [reducePoint, dif_neg hxy, dif_neg hnot]
      exact hk₀.symm

#print axioms reducePoint_equivariant

end

end H2GoodReduction
