import H2GoodReductionAdditivity
import H2GoodReductionSignApplication
import H2GoodReductionEquivariance
import H2CompletionIntegralDeck

/-! The local norm and sign formula at an odd unramified quadratic place. -/
namespace H2GoodReduction

open IsLocalRing WeierstrassCurve.Affine H2QuadraticNorm H2GoodReductionNorm

noncomputable section

private def actionOnModel {B F : Type*} [CommRing B] [Field F] [Algebra B F]
    [DecidableEq F] (W : WeierstrassCurve.Affine B) (V : WeierstrassCurve.Affine F)
    (h : W.baseChange F = V) (σ : F ≃ₐ[B] F) : V.Point →+ V.Point :=
  h ▸ Point.map (W' := W) σ.toAlgHom

private theorem actionOnModel_some {B F : Type*} [CommRing B] [Field F] [Algebra B F]
    [DecidableEq F] (W : WeierstrassCurve.Affine B) (V : WeierstrassCurve.Affine F)
    (h : W.baseChange F = V) (σ : F ≃ₐ[B] F)
    (x y : F) (hp : V.Nonsingular x y) :
    ∃ hp' : V.Nonsingular (σ x) (σ y),
      actionOnModel W V h σ (Point.some x y hp) = Point.some (σ x) (σ y) hp' := by
  subst V
  exact ⟨_, rfl⟩

private def pointModelEquiv {F : Type*} [Field F] [DecidableEq F]
    {V V' : WeierstrassCurve.Affine F} (h : V = V') : V.Point ≃+ V'.Point :=
  h ▸ AddEquiv.refl V.Point

private theorem actionOnModel_conj {B F : Type*} [CommRing B] [Field F] [Algebra B F]
    [DecidableEq F] (W : WeierstrassCurve.Affine B) (V : WeierstrassCurve.Affine F)
    (h : W.baseChange F = V) (σ : F ≃ₐ[B] F) (P : V.Point) :
    (pointModelEquiv h.symm) (actionOnModel W V h σ P) =
      Point.map (W' := W) σ.toAlgHom (pointModelEquiv h.symm P) := by
  subst V
  rfl

variable {R S L : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsDomain S]
variable [HenselianLocalRing S] [ValuationRing S] [IsIntegrallyClosed S] [Field L] [DecidableEq L]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]
variable [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
variable [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)]

omit [IsLocalRing R] [IsDomain S] [HenselianLocalRing S] [ValuationRing S]
  [IsIntegrallyClosed S] [DecidableEq L] [IsLocalHom (algebraMap R S)]
  [IsFractionRing S L] [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)] in
private theorem generic_model_eq (W : WeierstrassCurve R) :
    W.toAffine.baseChange L = ModelK (K := L) (W.baseChange S) := by
  change W.map (algebraMap R L) = (W.map (algebraMap R S)).map (algebraMap S L)
  rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq R S L]

omit [IsDomain S] [ValuationRing S] [IsIntegrallyClosed S]
  [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)] in
private theorem residue_model_eq (W : WeierstrassCurve R) :
    ((W.map (residue R)).toAffine.baseChange (k S)) = Modelk (W.baseChange S) := by
  change (W.map (residue R)).map (algebraMap (k R) (k S)) =
    (W.map (algebraMap R S)).map (residue S)
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1

/-- The nontrivial completion automorphism acting on the points of the
integral base-changed model. -/
def completionPointDeck (W : WeierstrassCurve R) (σ : L ≃ₐ[R] L) :
    (ModelK (K := L) (W.baseChange S)).Point →ₗ[ℤ]
      (ModelK (K := L) (W.baseChange S)).Point :=
  (actionOnModel W.toAffine _ (generic_model_eq (S := S) (L := L) W) σ).toIntLinearMap

omit [IsLocalRing R] [IsDomain S] [HenselianLocalRing S] [ValuationRing S]
  [IsIntegrallyClosed S] [IsLocalHom (algebraMap R S)] [IsFractionRing S L]
  [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)] in
theorem completionPointDeck_some (W : WeierstrassCurve R) (σ : L ≃ₐ[R] L)
    (x y : L) (hp : (ModelK (K := L) (W.baseChange S)).Nonsingular x y) :
    ∃ hp' : (ModelK (K := L) (W.baseChange S)).Nonsingular (σ x) (σ y),
      completionPointDeck (S := S) W σ (Point.some x y hp) = Point.some (σ x) (σ y) hp' :=
  actionOnModel_some W.toAffine _ (generic_model_eq (S := S) (L := L) W) σ x y hp

omit [IsLocalRing R] [IsDomain S] [HenselianLocalRing S] [ValuationRing S]
  [IsIntegrallyClosed S] [IsLocalHom (algebraMap R S)] [IsFractionRing S L]
  [Fintype (k R)] [Fintype (k S)] [DecidableEq (k S)] in
theorem completionPointDeck_involutive (W : WeierstrassCurve R) (σ : L ≃ₐ[R] L)
    (hσ : ∀ a, σ (σ a) = a) (P : (ModelK (K := L) (W.baseChange S)).Point) :
    completionPointDeck (S := S) W σ (completionPointDeck (S := S) W σ P) = P := by
  let A := actionOnModel W.toAffine (ModelK (K := L) (W.baseChange S)) (generic_model_eq (S := S) (L := L) W) σ
  change A (A P) = P
  cases P with
  | zero =>
    change A (A 0) = 0
    rw [A.map_zero, A.map_zero]
  | some x y h =>
    obtain ⟨h₁, hh₁⟩ := actionOnModel_some W.toAffine _ (generic_model_eq (S := S) (L := L) W) σ x y h
    obtain ⟨h₂, hh₂⟩ := actionOnModel_some W.toAffine _ (generic_model_eq (S := S) (L := L) W) σ (σ x) (σ y) h₁
    change A (Point.some x y h) = _ at hh₁
    change A (Point.some (σ x) (σ y) h₁) = _ at hh₂
    rw [hh₁, hh₂]
    exact (Point.some.injEq ..).mpr ⟨hσ x, hσ y⟩

/-- A scalar norm sign for a quadratic extension presented by its deck action. -/
def scalarNormSign (σ : L ≃ₐ[R] L) (a : L) : ℂ := by
  classical
  exact if ∃ b : L, b * σ b = a then 1 else -1

variable [NeZero (2 : L)]
/-- At an odd unramified quadratic place with good reduction, the point
norm has zero index. The displayed good-reduction local signs and the
quadratic norm character of the negative discriminant satisfy the local identity. -/
theorem good_unramified_local_sign_from_completion
    (Ω : Type*) [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] [NeZero (2 : Ω)]
    [Algebra (k R) Ω] [Algebra (k S) Ω] [IsScalarTower (k R) (k S) Ω]
    [IsHausdorff (maximalIdeal S) S] (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (σS : S ≃ₐ[R] S)
    (hσ₀ : σ ≠ 1) (hσ : ∀ a, σ (σ a) = a)
    (hS : ∀ a, σS (σS a) = a)
    (hcomp : ∀ a, algebraMap S L (σS a) = σ (algebraMap S L a))
    {π : R} (hπ : maximalIdeal S = Ideal.span {algebraMap R S π})
    (h2 : (2 : k S) ≠ 0) (hdeg : Module.finrank (k R) (k S) = 2)
    (w wt : ℂ) (hw : w = 1) (hwt : wt = 1) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ) (completionPointDeck_involutive (S := S) W σ hσ)
    Module.finrank (ZMod 2)
        (NormQuotient (completionPointDeck (S := S) W σ)
          (completionPointDeck_involutive (S := S) W σ hσ)) = 0 ∧
    w * wt * scalarNormSign σ (algebraMap R L (-W.Δ)) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2)
        (NormQuotient (completionPointDeck (S := S) W σ) (completionPointDeck_involutive (S := S) W σ hσ)) := by
  let : W.IsElliptic := ⟨hΔ⟩
  let : (ModelK (K := L) (W.baseChange S)).IsElliptic := by
    change ((W.map (algebraMap R S)).map (algebraMap S L)).IsElliptic
    infer_instance
  let : (Modelk (W.baseChange S)).IsElliptic := by
    change ((W.map (algebraMap R S)).map (residue S)).IsElliptic
    infer_instance
  let W₀ := (W.map (residue R)).toAffine
  let : (Geo (Ω := Ω) W₀).IsElliptic := by
    change ((W.map (residue R)).map (algebraMap (k R) Ω)).IsElliptic
    infer_instance
  let τ := ResidueField.mapAlgEquiv' σS
  have hσr : σS ≠ 1 := by
    intro he
    apply restrict_deck_ne_one σ.toRingEquiv (fun he' => hσ₀ (AlgEquiv.ext fun a =>
      congrArg (fun e : L ≃+* L => e a) he')) σS.toRingEquiv hcomp
    exact RingEquiv.ext (fun a => congrArg (fun e : S ≃ₐ[R] S => e a) he)
  have hτ : τ = FiniteField.frobeniusAlgEquivOfAlgebraic (k R) (k S) :=
    unramified_completion_deck_frobenius σS hσr hS hπ h2 hdeg
  have hfne : τ ≠ 1 := by
    intro he
    have hh := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (k R) (k S)
    rw [← hτ, he, orderOf_one, hdeg] at hh
    omega
  let A := actionOnModel W.toAffine _ (generic_model_eq (S := S) (L := L) W) σ
  let B := actionOnModel W₀ _ (residue_model_eq (S := S) W) τ
  let r := reductionLinear (K := L) (W.baseChange S)
  let e₀ := pointModelEquiv (residue_model_eq (S := S) W).symm
  let e := (e₀.toIntLinearEquiv
    (modM := AddCommGroup.toIntModule (Modelk (W.baseChange S)).Point)).trans
      (quadraticResiduePointEquiv (Ω := Ω) W₀ hdeg)
  have hred (P : (ModelK (K := L) (W.baseChange S)).Point) :
      r (A P) = B (r P) :=
    reducePoint_equivariant (W.baseChange S) σS.toRingEquiv σ.toRingEquiv τ.toRingEquiv
      hcomp (fun a => (ResidueField.mapAlgEquiv'_residue σS a).symm)
      A B A.map_zero B.map_zero (actionOnModel_some _ _ (generic_model_eq (S := S) (L := L) W) σ)
      (actionOnModel_some _ _ (residue_model_eq (S := S) W) τ) P
  have hdeck (P : (ModelK (K := L) (W.baseChange S)).Point) :
      e (r (completionPointDeck (S := S) W σ P)) =
        residueDeck (frobeniusPoints (Ω := Ω) W₀) (e (r P)) := by
    change e (r (A P)) = _
    rw [hred]
    change quadraticResiduePointEquiv (Ω := Ω) W₀ hdeg (e₀ (B (r P))) = _
    rw [actionOnModel_conj W₀ _ (residue_model_eq (S := S) W) τ]
    exact quadraticResiduePointEquiv_deck (Ω := Ω) W₀ hdeg τ hfne (e₀ (r P))
  have hχ : scalarNormSign σ (algebraMap R L (-W.Δ)) = 1 := by
    have hunit := (hΔ.neg.map (algebraMap R S))
    have hfix := σS.commutes (-W.Δ)
    obtain ⟨b, hb⟩ := finite_quadratic_scalar_norm hdeg (residue R (-W.Δ))
    have hres : ∃ c : k S, c * τ c = residue S (algebraMap R S (-W.Δ)) := by
      exact ⟨b, by rw [hτ, hb, ResidueField.algebraMap_residue]⟩
    obtain ⟨c, hc⟩ := scalar_norm_of_residue σS.toRingEquiv τ.toRingEquiv hS
      (fun a => (ResidueField.mapAlgEquiv'_residue σS a).symm) h2 hunit hfix hres
    unfold scalarNormSign
    apply if_pos
    refine ⟨algebraMap S L c, ?_⟩
    change c * σS c = algebraMap R S (-W.Δ) at hc
    rw [← hcomp, ← map_mul, hc, ← IsScalarTower.algebraMap_apply]
  let F := frobeniusPoints (Ω := Ω) W₀
  let r' := e.toLinearMap.comp r
  have hr : Function.Surjective r := reducePoint_surjective (K := L) (W.baseChange S)
  have hk : Function.Bijective (fun P : LinearMap.ker r' => (2 : ℕ) • P) := by
    apply doubling_bijective_of_near_identity (W.baseChange S) h2
    intro P
    rw [LinearMap.mem_ker]
    change e (reducePoint (W.baseChange S) P) = 0 ↔ _
    rw [e.map_eq_zero_iff, reducePoint_eq_zero_iff]
  have hnorm := norm_surjective_of_reduction (completionPointDeck (S := S) W σ)
    (residueDeck F) r' (completionPointDeck_involutive (S := S) W σ hσ) (residueDeck_squared F)
    hdeck (e.surjective.comp hr) (elliptic_residue_norm_surjective (Ω := Ω) W₀) hk
  exact ⟨norm_index_zero_of_surjective _ _ hnorm,
    good_unramified_local_identity _ _ hnorm w wt _ hw hwt hχ⟩

/-- The good-reduction case with its two local root numbers specialized to
one. The upper integral action is constructed from the field involution. -/
theorem good_unramified_completion_sign
    (Ω : Type*) [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] [NeZero (2 : Ω)]
    [Algebra (k R) Ω] [Algebra (k S) Ω] [IsScalarTower (k R) (k S) Ω]
    [IsHausdorff (maximalIdeal S) S] [Algebra.IsIntegral R S]
    (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (σ : L ≃ₐ[R] L) (hσ₀ : σ ≠ 1) (hσ : ∀ a, σ (σ a) = a)
    {π : R} (hπ : maximalIdeal S = Ideal.span {algebraMap R S π})
    (h2 : (2 : k S) ≠ 0) (hdeg : Module.finrank (k R) (k S) = 2) :
    letI := normQuotientModule (completionPointDeck (S := S) W σ)
      (completionPointDeck_involutive (S := S) W σ hσ)
    Module.finrank (ZMod 2)
        (NormQuotient (completionPointDeck (S := S) W σ)
          (completionPointDeck_involutive (S := S) W σ hσ)) = 0 ∧
    scalarNormSign σ (algebraMap R L (-W.Δ)) =
      (-1 : ℂ) ^ Module.finrank (ZMod 2)
        (NormQuotient (completionPointDeck (S := S) W σ) (completionPointDeck_involutive (S := S) W σ hσ)) := by
  obtain ⟨σS, hS, hcomp⟩ := exists_integral_deck (S := S) σ hσ
  simpa only [one_mul] using
    (good_unramified_local_sign_from_completion Ω W hΔ σ σS hσ₀ hσ hS hcomp hπ h2 hdeg 1 1 rfl rfl)

#print axioms good_unramified_local_sign_from_completion
#print axioms good_unramified_completion_sign

end

end H2GoodReduction
