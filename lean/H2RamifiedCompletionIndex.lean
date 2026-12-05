import H2RamifiedCompletionNorm

/-! The ramified norm quotient for the checked arithmetic reduction map. -/
namespace H2RamifiedNorm

open H2GoodReduction H2QuadraticNorm IsLocalRing
open WeierstrassCurve.Affine

noncomputable section

variable {R S L : Type*} [CommRing R] [HenselianLocalRing R] [CommRing S] [IsDomain S]
variable [HenselianLocalRing S] [ValuationRing S] [IsIntegrallyClosed S] [Field L] [DecidableEq L]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
variable [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)] [NeZero (2 : L)]

/-- The arithmetic norm index is one plus the number of roots of the
two-division polynomial over the residue field. -/
theorem ramifiedCompletionNormIndex_eq_rootCount (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ : ∀ a, σ (σ a) = a) [Algebra.IsIntegral R S]
    (h2 : (2 : k S) ≠ 0) (hdeg : Module.finrank (k R) (k S) = 1) :
    Nat.card (NormQuotient (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)) =
      Nat.card {x : k S // H2OddDivision.den (ReducedModel (S := S) W) x = 0} + 1 := by
  let V := ReducedModel (S := S) W
  let e := ramifiedCompletionNormQuotient (S := S) W hΔ σ hσ h2 hdeg
  let : W.IsElliptic := ⟨hΔ⟩
  let : V.IsElliptic := by
    change ((W.map (algebraMap R S)).map (residue S)).IsElliptic
    infer_instance
  let : NeZero (2 : k S) := ⟨h2⟩
  let : Finite (WithZero {xy : (k S) × (k S) // V.Nonsingular xy.1 xy.2}) := by
    change Finite (Option {xy : (k S) × (k S) // V.Nonsingular xy.1 xy.2})
    infer_instance
  let : Finite V.Point :=
    Finite.of_injective _ (nonsingularPointEquiv (W' := V)).injective
  rw [Nat.card_congr e.toEquiv, card_modTwo_eq]
  change Nat.card {P : V.Point // (2 : ℕ) • P = 0} = _
  rw [Nat.card_congr (twoTorsionEquivRoots V)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  rfl

#print axioms ramifiedCompletionNormIndex_eq_rootCount

end

end H2RamifiedNorm

