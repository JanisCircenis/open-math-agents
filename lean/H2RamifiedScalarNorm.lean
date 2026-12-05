import H2GoodUnramifiedCompletionSign
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The scalar norm character on units at an odd totally ramified place. -/
namespace H2RamifiedNorm

open IsLocalRing Polynomial H2GoodReduction

noncomputable section

variable {R S L : Type*} [CommRing R] [HenselianLocalRing R] [CommRing S] [IsDomain S]
variable [IsLocalRing S] [ValuationRing S] [Field L] [Algebra R S]
variable [IsLocalHom (algebraMap R S)] [Algebra S L] [IsFractionRing S L]
variable [Algebra R L] [IsScalarTower R S L]
variable [Fintype (k R)] [Fintype (k S)]

/-- Residue degree one makes the map of residue fields an isomorphism. -/
theorem residue_algebraMap_surjective (hdeg : Module.finrank (k R) (k S) = 1) :
    Function.Surjective (algebraMap (k R) (k S)) := by
  apply ((algebraMap (k R) (k S)).injective.bijective_of_nat_card_le ?_).surjective
  simp only [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k R) (V := k S),
    hdeg, pow_one, le_refl]

/-- Every base-linear integral deck automorphism acts trivially on the
residue field of a totally ramified extension. -/
theorem residue_deck_trivial (hdeg : Module.finrank (k R) (k S) = 1)
    (σS : S ≃ₐ[R] S) (a : S) : residue S (σS a) = residue S a := by
  obtain ⟨b, hb⟩ := residue_algebraMap_surjective (R := R) (S := S) hdeg (residue S a)
  change ResidueField.mapAlgEquiv' σS (residue S a) = _
  rw [← hb, AlgEquiv.commutes]

/-- At odd residue characteristic, a base unit is a scalar norm from a
totally ramified quadratic extension exactly when its residue is a square. -/
theorem scalar_norm_iff_square_residue (σ : L ≃ₐ[R] L) (σS : S ≃ₐ[R] S)
    (hcomp : ∀ a, algebraMap S L (σS a) = σ (algebraMap S L a))
    (hdeg : Module.finrank (k R) (k S) = 1) (h2 : (2 : k R) ≠ 0)
    {a : R} (ha : IsUnit a) :
    (∃ b : L, b * σ b = algebraMap R L a) ↔ IsSquare (residue R a) := by
  let i := algebraMap S L
  let aS := algebraMap R S a
  constructor
  · rintro ⟨b, hb⟩
    have hb' : b * σ b = i aS := by
      change _ = algebraMap S L (algebraMap R S a)
      simpa only [← IsScalarTower.algebraMap_apply] using hb
    have hbu : b ≠ 0 := by
      intro h
      rw [h, zero_mul] at hb
      exact (ha.map (algebraMap R L)).ne_zero hb.symm
    have hbi : ∃ c : S, i c = b := by
      obtain ⟨d, hd | hd⟩ := (ValuationRing.isFractionRing_iff (𝒪 := S) (K := L)).mp
        inferInstance |>.1 b
      · exact ⟨d, hd.symm⟩
      · have hd' : d * (σS d * aS) = 1 := by
          apply (IsFractionRing.injective S L)
          change i (d * (σS d * aS)) = i 1
          rw [map_mul, map_mul, hcomp, ← hd, map_inv₀, ← hb', map_one]
          field_simp [hbu, (map_ne_zero_iff σ σ.injective).mpr hbu]
        obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hd'
        refine ⟨↑u⁻¹, ?_⟩
        change (↑((Units.map i.toMonoidHom) u)⁻¹ : L) = b
        rw [Units.val_inv_eq_inv_val]
        change (i (↑u : S))⁻¹ = b
        rw [hu, ← hd, inv_inv]
    obtain ⟨c, hc⟩ := hbi
    have hm : c * σS c = aS := by
      apply (IsFractionRing.injective S L)
      change i (c * σS c) = i aS
      rw [map_mul, hcomp, hc, hb']
    have hr := congrArg (residue S) hm
    rw [map_mul, residue_deck_trivial hdeg, ← ResidueField.algebraMap_residue] at hr
    obtain ⟨d, hd⟩ := residue_algebraMap_surjective hdeg (residue S c)
    rw [← hd, ← map_mul] at hr
    exact ⟨d, (algebraMap (k R) (k S)).injective hr.symm⟩
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, mul_zero] at hz
      exact ((residue_ne_zero_iff_isUnit a).mpr ha) hz
    let p : R[X] := X^2 - C a
    have hp : p.Monic := by dsimp [p]; monicity!
    obtain ⟨c, hc, _⟩ := lift_simple_root p hp z
      (by simp [p, hz, pow_two]) (by simp [p, derivative_pow, map_ofNat, h2, hz0])
    have hc' : c*c = a := by simpa [p, pow_two, sub_eq_zero] using hc
    exact ⟨algebraMap R L c, by rw [σ.commutes, ← map_mul, hc']⟩

/-- The ramified scalar Hilbert sign on a unit is its residue quadratic character. -/
theorem scalar_norm_sign_unit [DecidableEq (k R)] (σ : L ≃ₐ[R] L) (σS : S ≃ₐ[R] S)
    (hcomp : ∀ a, algebraMap S L (σS a) = σ (algebraMap S L a))
    (hdeg : Module.finrank (k R) (k S) = 1) (h2 : (2 : k R) ≠ 0)
    {a : R} (ha : IsUnit a) :
    scalarNormSign σ (algebraMap R L a) = (quadraticChar (k R) (residue R a) : ℂ) := by
  classical
  rw [scalarNormSign, scalar_norm_iff_square_residue σ σS hcomp hdeg h2 ha]
  by_cases h : IsSquare (residue R a)
  · rw [if_pos h, (quadraticChar_one_iff_isSquare ((residue_ne_zero_iff_isUnit a).mpr ha)).mpr h]
    norm_num
  · rw [if_neg h, quadraticChar_neg_one_iff_not_isSquare.mpr h]
    norm_num

#print axioms scalar_norm_iff_square_residue
#print axioms scalar_norm_sign_unit

end

end H2RamifiedNorm
