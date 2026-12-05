import H2RealNormIndex

/-! Identify the real quotient with the fixed-points norm quotient. -/
namespace H2RealNorm

open WeierstrassCurve.Affine H2QuadraticNorm

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (a b : ℝ)

abbrev conjugationLinear := (conjugation a b).toIntLinearMap

theorem conjugation_squared (P : (WC a b).Point) :
    conjugationLinear a b (conjugationLinear a b P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change conjugation a b (conjugation a b (Point.some x y h)) = Point.some x y h
    simp only [conjugation, Point.map_some, Point.some.injEq]
    exact ⟨Complex.conj_conj x, Complex.conj_conj y⟩

private def embedFixed : (WR a b).Point →ₗ[ℤ] Fixed (conjugationLinear a b) :=
  (embed a b).toIntLinearMap.codRestrict _ (fun P => sub_eq_zero.mpr (conjugation_embed a b P))

/-- The fixed points of conjugation are exactly the real points. -/
def realPointFixed : (WR a b).Point ≃ₗ[ℤ] Fixed (conjugationLinear a b) :=
  LinearEquiv.ofBijective (embedFixed a b) ⟨by
    intro P Q h
    exact Point.map_injective _ (congrArg Subtype.val h), by
    rintro ⟨P, hP⟩
    have hh : conjugation a b P = P := sub_eq_zero.mp hP
    cases P with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y h =>
      simp only [conjugation, Point.map_some, Point.some.injEq] at hh
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hh.1
      obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.mp hh.2
      have hC : (WC a b).Nonsingular (r : ℂ) (s : ℂ) := by
        rwa [← hr, ← hs]
      have hR : (WR a b).Nonsingular r s :=
        ((W a b).baseChange_nonsingular (Algebra.ofId ℝ ℂ).injective r s).mp hC
      refine ⟨Point.some r s hR, Subtype.ext ?_⟩
      change embed a b (Point.some r s hR) = Point.some x y h
      rw [embed, Point.map_some]
      exact Point.some.injEq .. |>.mpr ⟨hr.symm, hs.symm⟩⟩

private theorem map_normSubgroup :
    (normSubgroup a b).map (realPointFixed a b).toLinearMap =
      LinearMap.range (normToFixed (conjugationLinear a b) (conjugation_squared a b)) := by
  ext x
  constructor
  · rintro ⟨P, ⟨Q, hQ⟩, rfl⟩
    exact ⟨Q, Subtype.ext hQ.symm⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨P, hP⟩ := (realPointFixed a b).surjective
      (normToFixed (conjugationLinear a b) (conjugation_squared a b) Q)
    exact ⟨P, ⟨Q, congrArg Subtype.val hP⟩, hP⟩

/-- Identify the real local index with the general quadratic norm index. -/
def normQuotientEquiv :
    letI := normQuotientModule (conjugationLinear a b) (conjugation_squared a b)
    RealQuotient a b ≃ₗ[ZMod 2]
      NormQuotient (conjugationLinear a b) (conjugation_squared a b) := by
  letI := normQuotientModule (conjugationLinear a b) (conjugation_squared a b)
  let e := Submodule.Quotient.equiv _ _ (realPointFixed a b) (map_normSubgroup a b)
  exact LinearEquiv.ofBijective (e.toAddEquiv.toAddMonoidHom.toZModLinearMap 2) e.bijective

/-- The real-place identity stated using the same fixed-points norm quotient
as the split and finite-place norm constructions. -/
theorem real_local_identity [(model a b).IsElliptic]
    (hb : 0 < b) (hΔ : a ^ 2 ≠ 4 * b) (hpos : ∀ t : ℝ, 0 < t → 0 < cubic a b t) :
    letI := normQuotientModule (conjugationLinear a b) (conjugation_squared a b)
    (-1 : ℂ) * (-1) * realHilbert (-(model a b).Δ) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2)
        (NormQuotient (conjugationLinear a b) (conjugation_squared a b)) := by
  let := normQuotientModule (conjugationLinear a b) (conjugation_squared a b)
  let e := normQuotientEquiv a b
  rw [← e.finrank_eq]
  exact real_kramer_tunnell a b hb hΔ hpos

#print axioms normQuotientEquiv
#print axioms real_local_identity

end

end H2RealNorm

