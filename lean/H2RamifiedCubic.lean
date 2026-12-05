import H2EllipticResidueNorm
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Two-torsion and the discriminant of a cubic over a finite field. -/
namespace H2RamifiedNorm

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Torsion

variable {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)]

omit [NeZero (2 : F)] in
private theorem two_torsion_y {W : WeierstrassCurve.Affine F} {x y : F}
    (h : W.Nonsingular x y) (hz : (2 : ℕ) • Point.some x y h = 0) :
    2*y + W.a₁*x + W.a₃ = 0 := by
  have hh : Point.some x y h = -Point.some x y h :=
    eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using hz)
  have he := (Point.some.inj (hh.trans (Point.neg_some h))).2
  unfold WeierstrassCurve.Affine.negY at he
  linear_combination he

private def twoTorsionRoot (W : WeierstrassCurve.Affine F) :
    {P : W.Point // (2 : ℕ) • P = 0} → Option {x : F // H2OddDivision.den W x = 0}
  | ⟨.zero, _⟩ => none
  | ⟨.some x y h, hz⟩ => some ⟨x, by
    have hh := (H2OddDivision.eq_iff_square W x y).mp h.1
    rw [two_torsion_y h hz, zero_pow (by decide : 2 ≠ 0)] at hh
    exact hh.symm⟩

/-- Two-torsion consists of infinity and the roots of the two-division cubic. -/
def twoTorsionEquivRoots (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    {P : W.Point // (2 : ℕ) • P = 0} ≃ Option {x : F // H2OddDivision.den W x = 0} := by
  apply Equiv.ofBijective (twoTorsionRoot W)
  constructor
  · rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
    apply Subtype.ext
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y hQ' => contradiction
    | some x y hP' =>
      cases Q with
      | zero => contradiction
      | some u v hQ' =>
        have hx : x = u := congrArg Subtype.val (Option.some.inj h)
        subst u
        have hy : y = v := by
          apply (mul_left_inj' (NeZero.ne (2 : F))).mp
          linear_combination two_torsion_y hP' hP - two_torsion_y hQ' hQ
        exact (Point.some.injEq ..).mpr ⟨rfl, hy⟩
  · rintro (_ | ⟨x, hx⟩)
    · exact ⟨⟨0, nsmul_zero 2⟩, rfl⟩
    · obtain ⟨y, hy⟩ : ∃ y : F, 2*y + W.a₁*x + W.a₃ = 0 := by
        refine ⟨-(W.a₁*x+W.a₃)/2, ?_⟩
        rw [mul_comm (2 : F), div_mul_cancel₀ _ (NeZero.ne (2 : F))]
        ring
      have hh : W.Nonsingular x y := equation_iff_nonsingular.mp
        ((H2OddDivision.eq_iff_square W x y).mpr (by rw [hy, hx]; norm_num))
      have hY : y = W.negY x y := by
        unfold WeierstrassCurve.Affine.negY
        linear_combination hy
      exact ⟨⟨Point.some x y hh, by rw [two_nsmul, Point.add_self_of_Y_eq hY]⟩, rfl⟩

end Torsion

section Cubic

variable {F : Type*} [Field F]

def monicCubic (a b c : F) : F[X] :=
  X^3 + C a * X^2 + C b * X + C c

def cubicDisc (a b c : F) : F :=
  a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c

theorem monic_monicCubic (a b c : F) : (monicCubic a b c).Monic := by
  unfold monicCubic
  monicity!

theorem natDegree_monicCubic (a b c : F) : (monicCubic a b c).natDegree = 3 := by
  unfold monicCubic
  compute_degree!

private theorem monicCubic_prod (u v w : F) :
    (X-C u)*(X-C v)*(X-C w) =
      monicCubic (-(u+v+w)) (u*v+u*w+v*w) (-(u*v*w)) := by
  simp only [monicCubic, map_neg, map_add, map_mul]
  ring

theorem cubic_discriminant_of_factorization {a b c u v w : F}
    (h : monicCubic a b c = (X-C u)*(X-C v)*(X-C w)) :
    cubicDisc a b c = ((u-v)*(u-w)*(v-w))^2 := by
  rw [monicCubic_prod] at h
  have ha := congrArg (fun p : F[X] => p.coeff 2) h
  have hb := congrArg (fun p : F[X] => p.coeff 1) h
  have hc := congrArg (fun p : F[X] => p.coeff 0) h
  have h2 (x y z : F) : (monicCubic x y z).coeff 2 = x := by
    simp only [monicCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have h1 (x y z : F) : (monicCubic x y z).coeff 1 = y := by
    simp only [monicCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have h0 (x y z : F) : (monicCubic x y z).coeff 0 = z := by
    simp only [monicCubic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  simp only [h2] at ha
  simp only [h1] at hb
  simp only [h0] at hc
  rw [ha, hb, hc]
  unfold cubicDisc
  ring

theorem cubic_factorization [IsAlgClosed F] (a b c : F) :
    ∃ u v w : F, monicCubic a b c = (X-C u)*(X-C v)*(X-C w) := by
  classical
  let p := monicCubic a b c
  have hs : p.Splits := IsAlgClosed.splits _
  have hm := monic_monicCubic a b c
  have hc : p.roots.card = 3 := hs.natDegree_eq_card_roots.symm.trans (natDegree_monicCubic a b c)
  obtain ⟨u, t, ht, htu⟩ := Multiset.card_eq_succ_iff.mp hc
  obtain ⟨v, t', ht', htv⟩ := Multiset.card_eq_succ_iff.mp htu
  obtain ⟨w, s, hs', hsw⟩ := Multiset.card_eq_succ_iff.mp htv
  have hnil := Multiset.card_eq_zero.mp hsw
  refine ⟨u,v,w, ?_⟩
  change p = _
  rw [hs.eq_prod_roots_of_monic hm, ← ht, ← ht', ← hs', hnil]
  simp [mul_assoc]

end Cubic

#print axioms twoTorsionEquivRoots
#print axioms cubic_discriminant_of_factorization
#print axioms cubic_factorization

end

end H2RamifiedNorm
