import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The finite Gauss-sum factor in the root number of a ramified quadratic
twist of an unramified two-dimensional representation. -/
namespace H2RamifiedNorm

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The normalized rank-two factor is the square of the quadratic Gauss sum
divided by the residue-field cardinality. -/
def ramifiedGoodTwistSign (ψ : AddChar F ℂ) : ℂ :=
  gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 /
    (Fintype.card F : ℂ)

theorem ramifiedGoodTwistSign_eq (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ramifiedGoodTwistSign ψ = (quadraticChar F (-1) : ℂ) := by
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hn : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective : Function.Injective ((↑) : ℤ → ℂ))).mpr
    (quadraticChar_ne_one hF)
  have hq : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hcard : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change gaussSum χ ψ ^ 2 / (Fintype.card F : ℂ) = _
  rw [gaussSum_sq hn hq hψ, mul_div_cancel_right₀ _ hcard]
  rfl

#print axioms ramifiedGoodTwistSign_eq

end

end H2RamifiedNorm
