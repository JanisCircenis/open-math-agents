import H2TauCetiNewformPort
import H2RationalParity

/-! The arithmetic sign comparison remaining for H2 over ℚ given a matching newform. -/
namespace H2TauCetiRankParity

open Filter UpperHalfPlane
open scoped Topology

theorem rank_parity_iff_fricke_sign
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {N : ℕ} [NeZero N]
    (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2 ↔
      -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  have hChar : F.toCuspForm ∈
      cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
    simpa only [hχ] using F.mem_charSpace
  obtain ⟨c, hFE⟩ := H2TauCetiFrickePort.signed_reflection_of_trivial_nebentypus_eigen
    E F.toCuspForm hChar (F.normalizedFrickeOperatorCusp_eq_frickeSign_smul hχ) hCoeff hL
  obtain ⟨r, hr⟩ : ∃ r : ℤ, -F.frickeSign hχ = (-1 : ℂ) ^ r := by
    rcases F.frickeSign_eq_one_or_neg_one hχ with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  rw [hr] at hFE
  have hp := H2RationalParity.parity_of_signed_reflection E hL hm c hFE
  rw [hp, hr]
  let d : ℤ := Module.finrank ℤ E.Point
  change r % 2 = d % 2 ↔ (-1 : ℂ) ^ r = (-1 : ℂ) ^ d
  by_cases er : Even r <;> by_cases ed : Even d
  · simp [Int.even_iff.mp er, Int.even_iff.mp ed, neg_one_zpow_eq_ite, er, ed]
  · norm_num [Int.even_iff.mp er, Int.not_even_iff.mp ed, neg_one_zpow_eq_ite, er, ed, Complex.ext_iff]
  · norm_num [Int.not_even_iff.mp er, Int.even_iff.mp ed, neg_one_zpow_eq_ite, er, ed, Complex.ext_iff]
  · simp [Int.not_even_iff.mp er, Int.not_even_iff.mp ed, neg_one_zpow_eq_ite, er, ed]

#print axioms rank_parity_iff_fricke_sign

end H2TauCetiRankParity
