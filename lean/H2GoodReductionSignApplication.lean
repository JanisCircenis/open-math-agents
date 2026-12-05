import H2GoodReductionPointMap
import H2EllipticResidueNorm
import H2GoodReductionScalarSign

/-! Good-reduction signs and the remaining compatibility with the local point group. -/
namespace H2GoodReduction

open IsLocalRing H2QuadraticNorm H2GoodReductionNorm

noncomputable section

variable {R : Type*} [CommRing R]

/-- The Hensel lifting hypotheses hold for a ring complete in its maximal-ideal topology. -/
theorem henselianLocalRing_of_complete [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] : HenselianLocalRing R where
  is_henselian p hp x hx hu :=
    HenselianRing.is_henselian p hp x hx (hu.map (IsLocalRing.residue R))

/-- Twist a completed-square model by an integral unit. -/
def twistIntegral (W : WeierstrassCurve R) (d : R) : WeierstrassCurve R :=
  ⟨0, d * W.a₂, 0, d^2 * W.a₄, d^3 * W.a₆⟩

theorem twistIntegral_discriminant (W : WeierstrassCurve R)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (d : R) :
    (twistIntegral W d).Δ = d^6 * W.Δ := by
  simp only [twistIntegral, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, h₁, h₃]
  ring

/-- An unramified quadratic twist represented by a unit preserves the
unit-discriminant condition on a completed-square integral model. -/
theorem twistIntegral_unit_discriminant (W : WeierstrassCurve R)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (d : R) (hd : IsUnit d) (hD : IsUnit W.Δ) :
    IsUnit (twistIntegral W d).Δ := by
  rw [twistIntegral_discriminant W h₁ h₃]
  exact (hd.pow 6).mul hD

/-- The good-reduction norm identity from a compatible reduction homomorphism
into the squared Frobenius fixed subgroup. -/
theorem good_unramified_local_identity_of_reduction
    {A : Type*} [AddCommGroup A]
    {k₀ Ω : Type*} [Field k₀] [Fintype k₀] [Field Ω] [DecidableEq Ω] [Algebra k₀ Ω]
    [IsAlgClosed Ω] [NeZero (2 : Ω)]
    (W : WeierstrassCurve.Affine k₀) [(Geo (Ω := Ω) W).IsElliptic]
    (σ : A →ₗ[ℤ] A) (hσ : ∀ a, σ (σ a) = a)
    (r : A →ₗ[ℤ] Fixed ((frobeniusPoints (Ω := Ω) W).comp (frobeniusPoints (Ω := Ω) W)))
    (hr : Function.Surjective r)
    (he : ∀ a, r (σ a) = residueDeck (frobeniusPoints (Ω := Ω) W) (r a))
    (hDouble : Function.Bijective (fun x : LinearMap.ker r => (2 : ℕ) • x))
    (w wt χ : ℂ) (hw : w = 1) (hwt : wt = 1) (hχ : χ = 1) :
    letI := normQuotientModule σ hσ
    w * wt * χ = (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient σ hσ) := by
  let F := frobeniusPoints (Ω := Ω) W
  exact good_unramified_local_identity σ hσ
    (norm_surjective_of_reduction σ (residueDeck F) r hσ (residueDeck_squared F)
      he hr (elliptic_residue_norm_surjective (Ω := Ω) W) hDouble)
    w wt χ hw hwt hχ

/-- Apply the local sign identity to the coordinate reduction of a good model.
The remaining map data are additivity, the residue-field identification,
and compatibility with the deck action. -/
theorem good_unramified_local_identity_of_coordinate_map
    [IsDomain R] [HenselianLocalRing R] [ValuationRing R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K] [NeZero (2 : K)]
    [DecidableEq (k R)]
    {k₀ Ω : Type*} [Field k₀] [Fintype k₀] [Field Ω] [DecidableEq Ω] [Algebra k₀ Ω]
    [IsAlgClosed Ω] [NeZero (2 : Ω)]
    (W : WeierstrassCurve R) [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    (W₀ : WeierstrassCurve.Affine k₀) [(Geo (Ω := Ω) W₀).IsElliptic]
    (h2 : (2 : k R) ≠ 0)
    (σ : (ModelK (K := K) W).Point →ₗ[ℤ] (ModelK (K := K) W).Point)
    (hσ : ∀ a, σ (σ a) = a)
    (r : (ModelK (K := K) W).Point →ₗ[ℤ] (Modelk W).Point)
    (hr : ∀ P, r P = reducePoint W P)
    (e : (Modelk W).Point ≃ₗ[ℤ]
      Fixed ((frobeniusPoints (Ω := Ω) W₀).comp (frobeniusPoints (Ω := Ω) W₀)))
    (he : ∀ a, e (r (σ a)) = residueDeck (frobeniusPoints (Ω := Ω) W₀) (e (r a)))
    (w wt χ : ℂ) (hw : w = 1) (hwt : wt = 1) (hχ : χ = 1) :
    letI := normQuotientModule σ hσ
    w * wt * χ = (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient σ hσ) := by
  have h := geometric_reduction_hypotheses W h2 r hr
  let r' := e.toLinearMap.comp r
  have hr' : Function.Surjective r' := e.surjective.comp h.1
  have hDouble : Function.Bijective (fun P : LinearMap.ker r' => (2 : ℕ) • P) := by
    apply doubling_bijective_of_near_identity W h2
    intro P
    rw [LinearMap.mem_ker]
    change e (r P) = 0 ↔ _
    rw [e.map_eq_zero_iff, hr, reducePoint_eq_zero_iff]
  exact good_unramified_local_identity_of_reduction W₀ σ hσ r' hr' he hDouble
    w wt χ hw hwt hχ

#print axioms twistIntegral_unit_discriminant
#print axioms good_unramified_local_identity_of_coordinate_map

end

end H2GoodReduction
