import H2RamifiedCompletionNorm
import H2RamifiedSpecialFibreSign
import H2RamifiedTwistGauss

/-! The odd ramified good-reduction case of the local norm sign formula. -/
namespace H2RamifiedNorm

open H2GoodReduction H2QuadraticNorm IsLocalRing

noncomputable section

private theorem quadraticChar_algebraMap_of_surjective {F K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    (hs : Function.Surjective (algebraMap F K)) (a : F) :
    quadraticChar K (algebraMap F K a) = quadraticChar F a := by
  let f := algebraMap F K
  by_cases ha : a = 0
  · simp [ha]
  · have hfa : f a ≠ 0 := (map_ne_zero_iff f f.injective).mpr ha
    have hsq : IsSquare (f a) ↔ IsSquare a := by
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨y, rfl⟩ := hs z
        exact ⟨y, f.injective (hz.trans (map_mul f _ _).symm)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨f z, map_mul f _ _⟩
    by_cases h : IsSquare a
    · exact ((quadraticChar_one_iff_isSquare hfa).mpr (hsq.mpr h)).trans
        ((quadraticChar_one_iff_isSquare ha).mpr h).symm
    · exact (quadraticChar_neg_one_iff_not_isSquare.mpr (fun hh => h (hsq.mp hh))).trans
        (quadraticChar_neg_one_iff_not_isSquare.mpr h).symm

variable {R S L : Type*} [CommRing R] [HenselianLocalRing R] [CommRing S] [IsDomain S]
variable [HenselianLocalRing S] [ValuationRing S] [IsIntegrallyClosed S] [Field L] [DecidableEq L]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
variable [Fintype (k R)] [DecidableEq (k R)] [Fintype (k S)] [DecidableEq (k S)]
variable [NeZero (2 : L)] [Algebra.IsIntegral R S]

/-- At odd good reduction the normalized ramified quadratic Gauss factor
times the scalar norm character of the negative discriminant equals the
sign of the arithmetic point norm index. The base curve has local sign one. -/
theorem ramifiedGoodReduction_local_sign (Ω : Type*) [Field Ω] [DecidableEq Ω]
    [Algebra (k S) Ω] [IsAlgClosed Ω] (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ : ∀ a, σ (σ a) = a)
    (hdeg : Module.finrank (k R) (k S) = 1) (h2 : (2 : k R) ≠ 0)
    (hchar : ringChar (k R) ≠ 2) {ψ : AddChar (k R) ℂ} (hψ : ψ.IsPrimitive) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)
    ramifiedGoodTwistSign ψ * scalarNormSign σ (algebraMap R L (-W.Δ)) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient
        (completionPointDeck (S := S) W σ) (completionPointDeck_involutive (S := S) W σ hσ)) := by
  let := normQuotientModule (completionPointDeck (S := S) W σ)
    (completionPointDeck_involutive (S := S) W σ hσ)
  let : W.IsElliptic := ⟨hΔ⟩
  let : (ReducedModel (S := S) W).IsElliptic := by
    change ((W.map (algebraMap R S)).map (residue S)).IsElliptic
    infer_instance
  have h2S : (2 : k S) ≠ 0 := by
    have hh := (map_ne_zero_iff (algebraMap (k R) (k S))
      (algebraMap (k R) (k S)).injective).mpr h2
    simpa only [map_ofNat] using hh
  let : NeZero (2 : k S) := ⟨h2S⟩
  let e := ramifiedCompletionNormQuotient (S := S) W hΔ σ hσ h2S hdeg
  obtain ⟨σS, _, hcomp⟩ := exists_integral_deck (S := S) σ hσ
  have hscalar := scalar_norm_sign_unit σ σS hcomp hdeg h2 hΔ.neg
  have hD : (ReducedModel (S := S) W).Δ = algebraMap (k R) (k S) (residue R W.Δ) := by
    change ((W.map (algebraMap R S)).map (residue S)).Δ = _
    rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, ResidueField.algebraMap_residue]
  rw [ramifiedGoodTwistSign_eq hchar hψ, hscalar, e.finrank_eq, specialFibre_norm_sign Ω,
    hD, quadraticChar_algebraMap_of_surjective (residue_algebraMap_surjective hdeg)]
  rw [← Int.cast_mul, ← map_mul]
  simp

/-- Interface for the local root numbers of the base curve and its ramified
quadratic twist, given their good-reduction values. -/
theorem ramifiedGoodReduction_local_sign_from_rootValues
    (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra (k S) Ω] [IsAlgClosed Ω]
    (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ : ∀ a, σ (σ a) = a)
    (hdeg : Module.finrank (k R) (k S) = 1) (h2 : (2 : k R) ≠ 0)
    (hchar : ringChar (k R) ≠ 2) {ψ : AddChar (k R) ℂ} (hψ : ψ.IsPrimitive)
    (w wt : ℂ) (hw : w = 1) (hwt : wt = (quadraticChar (k R) (-1) : ℂ)) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)
    w * wt * scalarNormSign σ (algebraMap R L (-W.Δ)) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient
        (completionPointDeck (S := S) W σ) (completionPointDeck_involutive (S := S) W σ hσ)) := by
  simpa only [hw, hwt, one_mul, ramifiedGoodTwistSign_eq hchar hψ] using
    (ramifiedGoodReduction_local_sign (S := S) Ω W hΔ σ hσ hdeg h2 hchar hψ)

#print axioms ramifiedGoodReduction_local_sign
#print axioms ramifiedGoodReduction_local_sign_from_rootValues

end

end H2RamifiedNorm
