import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.ComputeDegree

/-! Hensel lifting for the affine charts of a good integral Weierstrass model. -/
namespace H2GoodReduction

open Polynomial IsLocalRing
open WeierstrassCurve.Affine

noncomputable section

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

abbrev k (R : Type*) [CommRing R] [IsLocalRing R] := ResidueField R

theorem lift_simple_root (p : R[X]) (hp : p.Monic) (z : k R)
    (hz : p.eval₂ (residue R) z = 0)
    (hd : p.derivative.eval₂ (residue R) z ≠ 0) :
    ∃ a : R, p.eval a = 0 ∧ residue R a = z := by
  have h := (HenselianLocalRing.TFAE R).out 0 1
  have hR : HenselianLocalRing R := inferInstance
  exact h.mp hR p hp z hz hd

/-- A nonsingular affine point on the special fibre lifts to an integral solution.
One coordinate is held fixed and the other is lifted by Hensel's lemma. -/
theorem lift_affine (W : WeierstrassCurve.Affine R) {x y : k R}
    (h : (W.map (residue R)).Nonsingular x y) :
    ∃ a b : R, W.Equation a b ∧ residue R a = x ∧ residue R b = y := by
  obtain ⟨he, hder⟩ := (nonsingular_iff' x y).mp h
  have he' := (equation_iff x y).mp he
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at he' hder
  rcases hder with hx | hy
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y
    change residue R b = y at hb
    let p : R[X] := X ^ 3 + C W.a₂ * X ^ 2 + C (W.a₄ - W.a₁ * b) * X +
      C (W.a₆ - b ^ 2 - W.a₃ * b)
    have hm : p.Monic := by dsimp [p]; monicity!
    have hroot : p.eval₂ (residue R) x = 0 := by
      simp only [p, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        map_sub, map_pow, map_mul, map_add, hb]
      linear_combination -he'
    have hder : p.derivative.eval₂ (residue R) x ≠ 0 := by
      simp [p, derivative_pow, hb, map_ofNat]
      intro hzero
      apply hx
      linear_combination -hzero
    obtain ⟨a, ha, ha'⟩ := lift_simple_root p hm x hroot hder
    refine ⟨a, b, (equation_iff (W := W) a b).mpr ?_, ha', hb⟩
    simp [p] at ha
    linear_combination -ha
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
    change residue R a = x at ha
    let p : R[X] := X ^ 2 + C (W.a₁ * a + W.a₃) * X -
      C (a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆)
    have hm : p.Monic := by dsimp [p]; monicity!
    have hroot : p.eval₂ (residue R) y = 0 := by
      simp only [p, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        map_sub, map_pow, map_mul, map_add, ha]
      linear_combination he'
    have hder : p.derivative.eval₂ (residue R) y ≠ 0 := by
      simpa [p, derivative_pow, ha, add_assoc, map_ofNat] using hy
    obtain ⟨b, hb, hb'⟩ := lift_simple_root p hm y hroot hder
    refine ⟨a, b, (equation_iff (W := W) a b).mpr ?_, ha, hb'⟩
    simp [p] at hb
    linear_combination hb

#print axioms lift_affine

end

end H2GoodReduction
