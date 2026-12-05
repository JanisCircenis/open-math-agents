import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import H2TauCetiFrickeMellin

/-! Connect Tau Ceti's normalized Fricke operator to the rational H2 proof. -/
namespace H2TauCetiFrickePort

open Filter CongruenceSubgroup UpperHalfPlane
open scoped Topology MatrixGroups CongruenceSubgroup ModularForm

/-- On a weight-two curve form, Tau Ceti's normalized Fricke eigenvalue
gives reflection of the completed Hasse–Weil continuation with sign `-w`. -/
theorem signed_reflection_of_normalized_fricke_eigen
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (F : CuspForm (Gamma1 N) 2)
    (hF : (⇑f : ℍ → ℂ) = (⇑F : ℍ → ℂ)) {w : ℂ}
    (hEigen : TauCeti.normalizedFrickeOperatorCusp (N := N) 2 F = w • F)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ c : ℝ,
      let Z := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      Z =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * Z (2 - s) := by
  have he := congrArg (fun h : CuspForm (Gamma1 N) 2 => (⇑h : ℍ → ℂ)) hEigen
  rw [TauCeti.coe_normalizedFrickeOperatorCusp] at he
  change _ = w • (⇑F : ℍ → ℂ) at he
  rw [← hF] at he
  exact H2TauCetiFrickeMellin.signed_reflection_of_tauceti_matrix_eigen E f he hCoeff hL

/-- Re-read a trivial-character form on `Γ₁(N)` as a form on `Γ₀(N)`
without changing its width-one coefficients. -/
theorem signed_reflection_of_trivial_nebentypus_eigen
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (F : CuspForm (Gamma1 N) 2)
    (hChar : F ∈ cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))
    {w : ℂ} (hEigen : TauCeti.normalizedFrickeOperatorCusp (N := N) 2 F = w • F)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 F).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ c : ℝ,
      let Z := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      Z =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * Z (2 - s) := by
  let G : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) := ⟨F, hChar⟩
  let f := TauCeti.cuspFormCharSpaceOneEquiv N 2 G
  have hf : (⇑f : ℍ → ℂ) = (⇑F : ℍ → ℂ) :=
    TauCeti.coe_cuspFormCharSpaceOneEquiv_apply G
  refine signed_reflection_of_normalized_fricke_eigen E f F hf hEigen ?_ hL
  intro n hn
  change (qExpansion 1 (⇑f : ℍ → ℂ)).coeff n = _
  rw [hf]
  exact hCoeff n hn

#print axioms signed_reflection_of_normalized_fricke_eigen
#print axioms signed_reflection_of_trivial_nebentypus_eigen

end H2TauCetiFrickePort
