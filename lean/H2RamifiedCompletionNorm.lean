import H2RamifiedNorm
import H2RamifiedScalarNorm
import H2RamifiedCubic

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

abbrev ReducedModel (W : WeierstrassCurve R) := Modelk (W.baseChange S)

/-- The checked good-reduction map realizes the ramified norm quotient as
the residue point group modulo doubling. -/
def ramifiedCompletionNormQuotient (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ : ∀ a, σ (σ a) = a) [Algebra.IsIntegral R S]
    (h2 : (2 : k S) ≠ 0) (hdeg : Module.finrank (k R) (k S) = 1) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)
    NormQuotient (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ) ≃ₗ[ZMod 2]
      ModTwo (ReducedModel (S := S) W).Point := by
  letI : W.IsElliptic := ⟨hΔ⟩
  letI : (ModelK (K := L) (W.baseChange S)).IsElliptic := by
    change ((W.map (algebraMap R S)).map (algebraMap S L)).IsElliptic
    infer_instance
  letI : (Modelk (W.baseChange S)).IsElliptic := by
    change ((W.map (algebraMap R S)).map (residue S)).IsElliptic
    infer_instance
  let hs := exists_integral_deck (S := S) σ hσ
  let σS := hs.choose
  have hcomp := hs.choose_spec.2
  let r := reductionLinear (K := L) (W.baseChange S)
  let deck := completionPointDeck (S := S) W σ
  have he (P : (ModelK (K := L) (W.baseChange S)).Point) : r (deck P) = r P := by
    change reducePoint (W.baseChange S) (deck P) = id (reducePoint (W.baseChange S) P)
    apply reducePoint_equivariant (W.baseChange S) σS.toRingEquiv σ.toRingEquiv
      (RingEquiv.refl _) hcomp (residue_deck_trivial hdeg σS)
      deck id deck.map_zero rfl (completionPointDeck_some (S := S) W σ)
      (fun x y h => ⟨h, rfl⟩)
  have hg := geometric_reduction_hypotheses (W.baseChange S) h2 r (fun _ => rfl)
  exact normQuotientEquivModTwo deck (completionPointDeck_involutive (S := S) W σ hσ) r he hg.2 hg.1

/-- The order of the ramified norm quotient is the order of rational
two-torsion on the good special fibre. -/
theorem ramifiedCompletionNormIndex (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ : ∀ a, σ (σ a) = a) [Algebra.IsIntegral R S]
    (h2 : (2 : k S) ≠ 0) (hdeg : Module.finrank (k R) (k S) = 1) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)
    2 ^ Module.finrank (ZMod 2) (NormQuotient (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)) =
      Nat.card {P : (ReducedModel (S := S) W).Point // (2 : ℕ) • P = 0} := by
  let := normQuotientModule (completionPointDeck (S := S) W σ)
    (completionPointDeck_involutive (S := S) W σ hσ)
  let e := ramifiedCompletionNormQuotient (S := S) W hΔ σ hσ h2 hdeg
  let B := (ReducedModel (S := S) W).Point
  let : Finite (WithZero {xy : (k S) × (k S) //
      (ReducedModel (S := S) W).Nonsingular xy.1 xy.2}) := by
    change Finite (Option {xy : (k S) × (k S) //
      (ReducedModel (S := S) W).Nonsingular xy.1 xy.2})
    infer_instance
  let : Finite B := Finite.of_injective _ (nonsingularPointEquiv
    (W' := ReducedModel (S := S) W)).injective
  rw [e.finrank_eq, pow_finrank_modTwo_eq]
  rfl

#print axioms ramifiedCompletionNormQuotient
#print axioms ramifiedCompletionNormIndex

end

end H2RamifiedNorm
