import H2GoodReductionTorsionNorm
import H2OddDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree

/-! Quadratic residue norms on good elliptic special fibres. -/
namespace H2GoodReduction

open WeierstrassCurve WeierstrassCurve.Affine Polynomial H2QuadraticNorm H2GoodReductionNorm

noncomputable section

section FiniteCoordinates

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two-torsion embeds in the roots of the two-division polynomial, with the
point at infinity providing the extra case. -/
theorem finite_two_torsion (W : WeierstrassCurve.Affine F) [NeZero (2 : F)] :
    Finite {P : W.Point // (2 : ℕ) • P = 0} := by
  let p : F[X] := C 4 * X^3 + C W.b₂ * X^2 + C (2*W.b₄) * X + C W.b₆
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have hc : p.coeff 3 = 4 := by
    simp [p, coeff_C_mul, coeff_X_pow]
  have hp : p ≠ 0 := fun h => h4 (by simpa [h] using hc.symm)
  let : Finite {x : F // p.IsRoot x} := (finite_setOfPred_isRoot hp).to_subtype
  have two_y {x y : F} (h : W.Nonsingular x y)
      (hz : (2 : ℕ) • Point.some x y h = 0) : 2*y + W.a₁*x + W.a₃ = 0 := by
    have hh : Point.some x y h = -Point.some x y h :=
      eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using hz)
    have hny := (Point.some.inj (hh.trans (Point.neg_some h))).2
    unfold WeierstrassCurve.Affine.negY at hny
    linear_combination hny
  let enc : {P : W.Point // (2 : ℕ) • P = 0} → Option {x : F // p.IsRoot x}
    | ⟨.zero, _⟩ => none
    | ⟨.some x y h, hz⟩ => some ⟨x, by
      have hd := (H2OddDivision.eq_iff_square W x y).mp h.1
      rw [two_y h hz, zero_pow (by decide : 2 ≠ 0)] at hd
      simpa [p, H2OddDivision.den, Polynomial.IsRoot] using hd.symm⟩
  apply Finite.of_injective enc
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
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
        linear_combination two_y hP' hP - two_y hQ' hQ
      exact (Point.some.injEq ..).mpr ⟨rfl, hy⟩

end FiniteCoordinates

section Frobenius

variable {k₀ Ω : Type*} [Field k₀] [Fintype k₀] [Field Ω] [DecidableEq Ω]
variable [Algebra k₀ Ω]

abbrev Geo (W : WeierstrassCurve.Affine k₀) := W.baseChange Ω

def frobeniusPoints (W : WeierstrassCurve.Affine k₀) :
    (Geo (Ω := Ω) W).Point →ₗ[ℤ] (Geo (Ω := Ω) W).Point :=
  (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)).toIntLinearMap

theorem finite_squared_frobenius_points (W : WeierstrassCurve.Affine k₀) :
    Finite (Fixed ((frobeniusPoints (Ω := Ω) W).comp (frobeniusPoints (Ω := Ω) W))) := by
  let q := Fintype.card k₀
  let p : Ω[X] := X ^ (q^2) - X
  have hq : 1 < q := Fintype.one_lt_card
  have hqq : 1 < q^2 := by nlinarith
  have hc : p.coeff (q^2) = 1 := by
    simp [p, coeff_X_pow, coeff_X, hqq.ne]
  have hp : p ≠ 0 := fun h => (one_ne_zero : (1 : Ω) ≠ 0) (by simpa [h] using hc.symm)
  let : Finite {x : Ω // p.IsRoot x} := (finite_setOfPred_isRoot hp).to_subtype
  let F := frobeniusPoints (Ω := Ω) W
  let enc : Fixed (F.comp F) → Option ({x : Ω // p.IsRoot x} × {x : Ω // p.IsRoot x})
    | ⟨.zero, _⟩ => none
    | ⟨.some x y h, hz⟩ => by
      have hh : F (F (Point.some x y h)) = Point.some x y h := sub_eq_zero.mp hz
      change Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)
        (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω) (Point.some x y h)) = _ at hh
      simp only [Point.map_some, Point.some.injEq, FiniteField.frobeniusAlgHom_apply] at hh
      have hr (z : Ω) (hz : (z ^ q) ^ q = z) : p.IsRoot z := by
        simp [p, Polynomial.IsRoot, pow_two, pow_mul, hz]
      exact some (⟨x, hr x hh.1⟩, ⟨y, hr y hh.2⟩)
  apply Finite.of_injective enc
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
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
      have he := Option.some.inj h
      exact (Point.some.injEq ..).mpr
        ⟨congrArg (fun z => z.1.val) he, congrArg (fun z => z.2.val) he⟩

/-- On an elliptic special fibre in odd characteristic, the norm from the
quadratic residue extension onto the residue-field points is surjective,
expressed by the Frobenius fixed subgroups. -/
theorem elliptic_residue_norm_surjective (W : WeierstrassCurve.Affine k₀)
    [IsAlgClosed Ω] [NeZero (2 : Ω)] [(Geo (Ω := Ω) W).IsElliptic] :
    Function.Surjective (normToFixed (residueDeck (frobeniusPoints (Ω := Ω) W))
      (residueDeck_squared (frobeniusPoints (Ω := Ω) W))) := by
  have := finite_squared_frobenius_points (Ω := Ω) W
  exact residue_norm_of_geometric_halving (frobeniusPoints (Ω := Ω) W)
    (H2OddDivision.geometric_two_surjective _) (finite_two_torsion _)

#print axioms elliptic_residue_norm_surjective

end Frobenius
end
end H2GoodReduction
