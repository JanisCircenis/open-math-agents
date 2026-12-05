import H2RamifiedCubicCharacter
import H2RamifiedNorm
import Mathlib.Data.Complex.Basic

/-! Discriminant parity of the residue point group modulo doubling. -/
namespace H2RamifiedNorm

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)]

omit [Fintype F] [DecidableEq F] in
private theorem four_ne_zero : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2^2 by ring]
  exact pow_ne_zero _ (NeZero.ne _)

abbrev cubicA (W : WeierstrassCurve.Affine F) := W.b₂ / 4
abbrev cubicB (W : WeierstrassCurve.Affine F) := W.b₄ / 2
abbrev cubicC (W : WeierstrassCurve.Affine F) := W.b₆ / 4

theorem two_division_discriminant (W : WeierstrassCurve.Affine F) :
    16 * cubicDisc (cubicA W) (cubicB W) (cubicC W) = W.Δ := by
  unfold cubicA cubicB cubicC cubicDisc
  field_simp [four_ne_zero (F := F), NeZero.ne (2 : F)]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem two_division_root_iff (W : WeierstrassCurve.Affine F) (x : F) :
    H2OddDivision.den W x = 0 ↔
      (monicCubic (cubicA W) (cubicB W) (cubicC W)).IsRoot x := by
  have h : H2OddDivision.den W x =
      4 * (monicCubic (cubicA W) (cubicB W) (cubicC W)).eval x := by
    simp [H2OddDivision.den, monicCubic, cubicA, cubicB, cubicC]
    field_simp [four_ne_zero (F := F), NeZero.ne (2 : F)]
    ring
  rw [h, mul_eq_zero]
  exact or_iff_right (four_ne_zero (F := F))

/-- The good special fibre contributes the discriminant character to the
sign of the quotient by doubling. -/
theorem specialFibre_norm_sign (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra F Ω] [IsAlgClosed Ω]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    (-1 : ℂ) ^ Module.finrank (ZMod 2) (ModTwo W.Point) =
      (quadraticChar F W.Δ : ℂ) := by
  let : Finite (WithZero {xy : F × F // W.Nonsingular xy.1 xy.2}) := by
    change Finite (Option {xy : F × F // W.Nonsingular xy.1 xy.2})
    infer_instance
  let : Finite W.Point := Finite.of_injective _ (nonsingularPointEquiv (W' := W)).injective
  let p := monicCubic (cubicA W) (cubicB W) (cubicC W)
  let d := cubicDisc (cubicA W) (cubicB W) (cubicC W)
  have hd : d ≠ 0 := by
    intro hh
    exact W.isUnit_Δ.ne_zero ((two_division_discriminant W).symm.trans (by rw [show
      cubicDisc (cubicA W) (cubicB W) (cubicC W) = 0 from hh, mul_zero]))
  have hΔchar : quadraticChar F W.Δ = quadraticChar F d := by
    rw [← two_division_discriminant W, map_mul]
    have hn : quadraticChar F (16 : F) = 1 := by
      rw [show (16 : F) = 4^2 by ring]
      exact quadraticChar_sq_one' (four_ne_zero (F := F))
    rw [hn, one_mul]
  let e := (twoTorsionEquivRoots W).trans
    (Equiv.optionCongr (Equiv.subtypeEquiv (Equiv.refl F) (two_division_root_iff W)))
  have count : 2 ^ Module.finrank (ZMod 2) (ModTwo W.Point) =
      Nat.card {x : F // p.IsRoot x} + 1 := by
    rw [pow_finrank_modTwo_eq]
    change Nat.card {P : W.Point // (2 : ℕ) • P = 0} = _
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
    rfl
  have hcases := cubic_discriminant_character (Ω := Ω) hd (NeZero.ne (2 : F))
  dsimp only at hcases
  change (Nat.card {x : F // p.IsRoot x}, quadraticChar F d) = (0, 1) ∨
    (Nat.card {x : F // p.IsRoot x}, quadraticChar F d) = (1, -1) ∨
    (Nat.card {x : F // p.IsRoot x}, quadraticChar F d) = (3, 1) at hcases
  rw [hΔchar]
  rcases hcases with h | h | h
  · have hn := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    dsimp only at hn hc
    have he : Module.finrank (ZMod 2) (ModTwo W.Point) = 0 :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (by
        change (2 : ℕ) ^ Module.finrank (ZMod 2) (ModTwo W.Point) = 2 ^ 0
        rw [count, hn] <;> decide)
    rw [he, hc] <;> norm_num
  · have hn := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    dsimp only at hn hc
    have he : Module.finrank (ZMod 2) (ModTwo W.Point) = 1 :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (by
        change (2 : ℕ) ^ Module.finrank (ZMod 2) (ModTwo W.Point) = 2 ^ 1
        rw [count, hn] <;> decide)
    rw [he, hc] <;> norm_num
  · have hn := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    dsimp only at hn hc
    have he : Module.finrank (ZMod 2) (ModTwo W.Point) = 2 :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (by
        change (2 : ℕ) ^ Module.finrank (ZMod 2) (ModTwo W.Point) = 2 ^ 2
        rw [count, hn] <;> decide)
    rw [he, hc] <;> norm_num

#print axioms specialFibre_norm_sign

end

end H2RamifiedNorm
