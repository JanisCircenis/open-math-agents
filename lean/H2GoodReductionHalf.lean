import H2GoodReductionHensel
import H2OddDivision

/-! Division by two near the point at infinity at odd residue characteristic. -/
namespace H2GoodReduction

open Polynomial IsLocalRing
open WeierstrassCurve WeierstrassCurve.Affine H2OddDivision

noncomputable section

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {K : Type*} [Field K] [Algebra R K] [NeZero (2 : K)]

private def scaledDen (W : WeierstrassCurve R) (s t : R) : R :=
  4*t^3 + W.b₂*s*t^2 + 2*W.b₄*s^2*t + W.b₆*s^3

private theorem residue_scaledDen (W : WeierstrassCurve R) {s : R}
    (hs : residue R s = 0) (t : R) :
    residue R (scaledDen W s t) = 4*(residue R t)^3 := by
  simp [scaledDen, hs, map_ofNat]

omit [HenselianLocalRing R] [NeZero (2 : K)] in
private theorem den_scaling (W : WeierstrassCurve R) {s : R} {u : K}
    (hu : u ≠ 0) (hs : algebraMap R K s = u⁻¹) (t : R) :
    den (W.baseChange K) (algebraMap R K t * u) =
      algebraMap R K (scaledDen W s t) * u^3 := by
  simp only [den, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, scaledDen,
    map_add, map_mul, map_pow, map_ofNat, hs]
  field_simp [hu]

private theorem quartic_root (W : WeierstrassCurve R) {s : R}
    (hs : residue R s = 0) (h2 : (2 : k R) ≠ 0) :
    ∃ t : R, residue R t = 4 ∧
      t^4 - 4*t^3 - (W.b₄*s^2 + W.b₂*s)*t^2 -
      (2*W.b₆*s^3 + 2*W.b₄*s^2)*t - (W.b₈*s^4 + W.b₆*s^3) = 0 := by
  let p : R[X] := X^4 - C 4 * X^3 - C (W.b₄*s^2 + W.b₂*s) * X^2 -
    C (2*W.b₆*s^3 + 2*W.b₄*s^2) * X - C (W.b₈*s^4 + W.b₆*s^3)
  have hm : p.Monic := by dsimp [p]; monicity!
  have hr : p.eval₂ (residue R) 4 = 0 := by simp [p, hs, map_ofNat] <;> ring
  have hd : p.derivative.eval₂ (residue R) 4 ≠ 0 := by
    have h64 : (64 : k R) ≠ 0 := by
      rw [show (64 : k R) = 2^6 by ring]
      exact pow_ne_zero _ h2
    simp [p, derivative_pow, hs, map_ofNat]
    convert h64 using 1 <;> ring
  obtain ⟨t, ht, htr⟩ := lift_simple_root p hm 4 hr hd
  exact ⟨t, htr, by simpa [p] using ht⟩

/-- The nonintegral abscissa of a point can be halved using a
duplication root whose ratio to the original abscissa is a unit. -/
theorem exists_halving_root (W : WeierstrassCurve R) {s : R} {u v : K}
    (hu : u ≠ 0) (hs : algebraMap R K s = u⁻¹) (hs0 : residue R s = 0)
    (h2 : (2 : k R) ≠ 0) (hP : (W.baseChange K).toAffine.Equation u v) :
    ∃ (t : R) (z : K), IsUnit t ∧ z ≠ 0 ∧
      num (W.baseChange K) (algebraMap R K t * u) =
        u * den (W.baseChange K) (algebraMap R K t * u) ∧
      z^2 = den (W.baseChange K) (algebraMap R K t * u) := by
  obtain ⟨t, ht, hpoly⟩ := quartic_root W hs0 h2
  have h4 : (4 : k R) ≠ 0 := by
    rw [show (4 : k R) = 2^2 by ring]
    exact pow_ne_zero _ h2
  have htU : IsUnit t := (residue_ne_zero_iff_isUnit t).mp (ht.symm ▸ h4)
  have hD₁ : IsUnit (scaledDen W s 1) :=
    (residue_ne_zero_iff_isUnit _).mp (by simpa [residue_scaledDen W hs0] using h4)
  obtain ⟨d, hd⟩ := hD₁
  let c : R := scaledDen W s t * (↑d⁻¹ : R)
  have hc : c * scaledDen W s 1 = scaledDen W s t := by
    rw [← hd]
    simp [c, mul_assoc]
  have hcr : residue R c = 64 := by
    have h := congrArg (residue R) hc
    rw [map_mul, residue_scaledDen W hs0, residue_scaledDen W hs0, ht, map_one, one_pow, mul_one] at h
    apply (mul_right_inj' h4).mp
    linear_combination h
  let p : R[X] := X^2 - C c
  have hp : p.Monic := by dsimp [p]; monicity!
  have hp0 : p.eval₂ (residue R) 8 = 0 := by simp [p, hcr, map_ofNat] <;> ring
  have hp' : p.derivative.eval₂ (residue R) 8 ≠ 0 := by
    have h16 : (16 : k R) ≠ 0 := by
      rw [show (16 : k R) = 2^4 by ring]
      exact pow_ne_zero _ h2
    have h8 : (8 : k R) ≠ 0 := by
      rw [show (8 : k R) = 2^3 by ring]
      exact pow_ne_zero _ h2
    simp [p, derivative_pow, map_ofNat, h2, h8]
  obtain ⟨r, hr, _⟩ := lift_simple_root p hp 8 hp0 hp'
  have hrsq : r^2 = c := by simpa [p, sub_eq_zero] using hr
  let V := (W.baseChange K).toAffine
  let z₀ := 2*v + V.a₁*u + V.a₃
  have hz₀ : z₀^2 = den V u := (eq_iff_square V u v).mp hP
  have hscale₁ : den V u = algebraMap R K (scaledDen W s 1) * u^3 := by
    simpa [V] using den_scaling W hu hs 1
  have hck : algebraMap R K c * den V u = den V (algebraMap R K t * u) := by
    rw [hscale₁, den_scaling W hu hs, ← mul_assoc, ← map_mul, hc]
  have hzt : (algebraMap R K r * z₀)^2 = den V (algebraMap R K t * u) := by
    rw [mul_pow, ← map_pow, hrsq, hz₀, hck]
  have hdKt : den V (algebraMap R K t * u) ≠ 0 := by
    rw [den_scaling W hu hs]
    have hU : IsUnit (scaledDen W s t) := (residue_ne_zero_iff_isUnit _).mp
      (by rw [residue_scaledDen W hs0, ht]; exact mul_ne_zero h4 (pow_ne_zero _ h4))
    exact mul_ne_zero ((hU.map (algebraMap R K)).ne_zero) (pow_ne_zero _ hu)
  have hx : num V (algebraMap R K t * u) = u * den V (algebraMap R K t * u) := by
    have h := congrArg (algebraMap R K) hpoly
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hs] at h
    apply sub_eq_zero.mp
    calc
      _ = u^4 * (algebraMap R K t ^4 - 4 * algebraMap R K t ^3 -
        (algebraMap R K W.b₄ * (u⁻¹)^2 + algebraMap R K W.b₂ * u⁻¹) *
          algebraMap R K t ^2 -
        (2 * algebraMap R K W.b₆ * (u⁻¹)^3 + 2 * algebraMap R K W.b₄ * (u⁻¹)^2) *
          algebraMap R K t - (algebraMap R K W.b₈ * (u⁻¹)^4 + algebraMap R K W.b₆ * (u⁻¹)^3)) := by
          simp only [V, num, den, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
          field_simp [hu]
          <;> ring
      _ = 0 := by rw [h, mul_zero]
  exact ⟨t, algebraMap R K r * z₀, htU,
    (fun h => hdKt (by rw [← hzt, h, zero_pow (by decide : 2 ≠ 0)])), hx, hzt⟩

#print axioms exists_halving_root

end

end H2GoodReduction
