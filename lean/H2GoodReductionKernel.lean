import H2GoodReductionHalf

/-! Doubling on the subgroup of points reducing to the identity. -/
namespace H2GoodReduction

open IsLocalRing
open WeierstrassCurve.Affine H2OddDivision

noncomputable section

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {K : Type*} [Field K] [Algebra R K] [NeZero (2 : K)]

abbrev ModelK (W : WeierstrassCurve R) := (W.baseChange K).toAffine

/-- The projective point reduces to infinity when its affine abscissa has
inverse in the maximal ideal. -/
def NearIdentity (W : WeierstrassCurve R) : (ModelK (K := K) W).Point → Prop
  | .zero => True
  | .some x _ _ => x ≠ 0 ∧ ∃ s : R, algebraMap R K s = x⁻¹ ∧ residue R s = 0

omit [NeZero (2 : K)] in
private theorem nearIdentity_neg (W : WeierstrassCurve R)
    {P : (ModelK (K := K) W).Point} (h : NearIdentity W P) : NearIdentity W (-P) := by
  cases P <;> exact h

variable [DecidableEq K]

theorem half_near_identity (W : WeierstrassCurve R) [(ModelK (K := K) W).IsElliptic]
    (h2 : (2 : k R) ≠ 0) {P : (ModelK (K := K) W).Point} (hP : NearIdentity W P) :
    ∃ Q : (ModelK (K := K) W).Point, NearIdentity W Q ∧ (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, trivial, nsmul_zero 2⟩
  | some u v hv =>
    obtain ⟨hu, s, hs, hs0⟩ := hP
    obtain ⟨t, z, ht, hz, hx, hsq⟩ := exists_halving_root W hu hs hs0 h2 hv.1
    let x := algebraMap R K t * u
    obtain ⟨y, v', hQ, hv', hdouble⟩ :=
      exists_double_x_of_root (ModelK W) u x z hx hsq hz
    let Q := Point.some x y hQ
    have hQN : NearIdentity W Q := by
      have ht0 := (ht.map (algebraMap R K)).ne_zero
      obtain ⟨a, ha⟩ := ht
      change x ≠ 0 ∧ ∃ s' : R, algebraMap R K s' = x⁻¹ ∧ residue R s' = 0
      refine ⟨mul_ne_zero ht0 hu, s * (↑a⁻¹ : R), ?_, ?_⟩
      · change algebraMap R K (s * (↑a⁻¹ : R)) = (algebraMap R K t * u)⁻¹
        rw [← ha, map_mul]
        change algebraMap R K s * (↑((Units.map (algebraMap R K).toMonoidHom) a)⁻¹ : K) = _
        rw [Units.val_inv_eq_inv_val, mul_inv_rev, hs]
        rfl
      · rw [map_mul, hs0, zero_mul]
    rcases (Point.X_eq_iff (h₁ := hv') (h₂ := hv)).mp rfl with he | he
    · exact ⟨Q, hQN, (two_nsmul Q).trans (hdouble.trans he)⟩
    · refine ⟨-Q, nearIdentity_neg W hQN, ?_⟩
      rw [two_nsmul, ← neg_add]
      change -(Point.some x y hQ + Point.some x y hQ) = _
      rw [hdouble, he, neg_neg]

private theorem two_torsion_near_identity (W : WeierstrassCurve R)
    (h2 : (2 : k R) ≠ 0) {P : (ModelK (K := K) W).Point}
    (hP : NearIdentity W P) (h : (2 : ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hy =>
    obtain ⟨hx, s, hs, hs0⟩ := hP
    have hself : Point.some x y hy = -Point.some x y hy :=
      eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using h)
    have hny : y = (ModelK (K := K) W).negY x y :=
      (Point.some.inj (hself.trans (Point.neg_some hy))).2
    let D : R := 4 + W.b₂*s + 2*W.b₄*s^2 + W.b₆*s^3
    have hD : IsUnit D := (residue_ne_zero_iff_isUnit D).mp (by
      have h4 : (4 : k R) ≠ 0 := by
        rw [show (4 : k R) = 2^2 by ring]
        exact pow_ne_zero _ h2
      simpa [D, hs0, map_ofNat] using h4)
    have hden : den (ModelK (K := K) W) x = algebraMap R K D * x^3 := by
      simp only [den, ModelK, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, D, map_add, map_mul, map_pow,
        map_ofNat, hs]
      field_simp [hx]
    have hNZ : den (ModelK (K := K) W) x ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (hD.map (algebraMap R K)).ne_zero (pow_ne_zero _ hx)
    have hy' : 2*y + (ModelK (K := K) W).a₁*x + (ModelK (K := K) W).a₃ = 0 := by
      unfold negY at hny
      linear_combination hny
    have hd := (eq_iff_square (ModelK (K := K) W) x y).mp hy.1
    rw [hy', zero_pow (by decide : 2 ≠ 0)] at hd
    exact (hNZ hd.symm).elim

/-- When the reduction kernel is identified by its coordinate criterion,
its doubling map is bijective. -/
theorem doubling_bijective_of_near_identity (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] (h2 : (2 : k R) ≠ 0)
    (S : Submodule ℤ (ModelK (K := K) W).Point)
    (hS : ∀ P, P ∈ S ↔ NearIdentity W P) :
    Function.Bijective (fun P : S => (2 : ℕ) • P) := by
  constructor
  · intro P Q h
    change (2 : ℕ) • P = (2 : ℕ) • Q at h
    have hv : (2 : ℕ) • (P - Q) = 0 := by rw [nsmul_sub, h, sub_self]
    have hu := two_torsion_near_identity W h2 ((hS _).mp (P-Q).property)
      (congrArg (fun q : S => q.val) hv)
    exact sub_eq_zero.mp (Subtype.ext hu)
  · intro P
    obtain ⟨Q, hQ, he⟩ := half_near_identity W h2 ((hS _).mp P.property)
    exact ⟨⟨Q, (hS _).mpr hQ⟩, Subtype.ext he⟩

#print axioms half_near_identity
#print axioms doubling_bijective_of_near_identity

end

end H2GoodReduction
