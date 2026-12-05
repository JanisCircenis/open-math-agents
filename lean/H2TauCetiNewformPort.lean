import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import H2TauCetiFrickePort

/-! The upstream trivial-character newform theorem supplies the Fricke
eigenrelation for the rational H2 Mellin bridge. -/
namespace H2TauCetiNewformPort

open Filter CongruenceSubgroup UpperHalfPlane
open scoped Topology MatrixGroups CongruenceSubgroup ModularForm

/-- A trivial-character Tau Ceti newform has the correctly signed
reflection once its width-one coefficients agree with the curve. -/
theorem signed_reflection_of_tauceti_newform
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ (w : ℂ), (w = 1 ∨ w = -1) ∧ ∃ c : ℝ,
      let Z := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      Z =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * Z (2 - s) := by
  have hChar : F.toCuspForm ∈
      cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
    simpa only [hχ] using F.mem_charSpace
  obtain ⟨w, hw, hEigen⟩ := F.exists_normalizedFrickeOperatorCusp_eq_smul hχ
  exact ⟨w, hw, H2TauCetiFrickePort.signed_reflection_of_trivial_nebentypus_eigen E
    F.toCuspForm hChar hEigen hCoeff hL⟩

#print axioms HeckeRing.GL2.Newform.exists_normalizedFrickeOperatorCusp_eq_smul
#print axioms signed_reflection_of_tauceti_newform

end H2TauCetiNewformPort
