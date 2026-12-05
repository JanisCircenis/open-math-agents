import H2KummerFricke
import H2QuadraticNorm
import H2QuadraticParity

/-! The 2-primary specialization of Dokchitser–Dokchitser, Theorem 4.19,
and the quadratic norm comparison needed to apply it to H2. -/
namespace H2MonskyParity

open UpperHalfPlane H2DualKummerAlgebra
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable abbrev SelmerDual (E : WeierstrassCurve.Affine ℚ) :=
  H2KummerFricke.Selmer E →ₗ[ℤ] Coeff 2

/-- The arithmetic 2-primary parity theorem over the rationals, expressed
using the checked Selmer group and a finite central meromorphic order.
Dokchitser–Dokchitser credit the 2-primary case to Monsky. -/
def TwoPrimaryParityOverQ : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {L : ℂ → ℂ},
    HasseWeil.HasMeromorphicContinuation E L → ∀ {m : ℤ},
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m % 2 = (Module.finrank ℤ_[2] (SelmerDual E) : ℤ) % 2

/-- Apply the stated 2-primary theorem to the concrete Selmer group in the
checked Fricke sign proof. -/
theorem fricke_sign_of_twoPrimaryParity (hParity : TwoPrimaryParityOverQ)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) :=
  H2KummerFricke.fricke_sign_eq_mordellWeil_of_selmer_parity
    E F hχ hCoeff hL hm (hParity E hL hm)

/-- Discharge the individual Selmer parity input from the quadratic
comparison identities and a twist of known parity. The hypotheses are
the quadratic comparison maps, Kramer's norm-index parity, the
Kramer–Tunnell local signs, reciprocity, and the two analytic sign products. -/
theorem fricke_sign_of_quadratic_norm_comparison
    (E E_tw : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    [Module.Finite ℤ_[2] (SelmerDual E)] [Module.Finite ℤ_[2] (SelmerDual E_tw)]
    {QuadraticDual : Type} [AddCommGroup QuadraticDual] [Module ℤ_[2] QuadraticDual]
    [Module.Finite ℤ_[2] QuadraticDual]
    (f : SelmerDual E × SelmerDual E_tw →ₗ[ℤ_[2]] QuadraticDual)
    (g : QuadraticDual →ₗ[ℤ_[2]] SelmerDual E × SelmerDual E_tw)
    (hf : ∀ a, g (f a) = (2 : ℤ_[2]) • a) (hg : ∀ x, f (g x) = (2 : ℤ_[2]) • x)
    {ι : Type} (s : Finset ι) (w wTw hilbert : ι → ℂ) (index : ι → ℕ)
    (hKramer : Module.finrank ℤ_[2] QuadraticDual % 2 = (∑ v ∈ s, index v) % 2)
    (hLocal : ∀ v ∈ s, w v * wTw v * hilbert v = (-1 : ℂ) ^ index v)
    (hHilbert : ∏ v ∈ s, hilbert v = 1)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m mTw : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hRoot : (∏ v ∈ s, w v) = (-1 : ℂ) ^ m)
    (hRootTw : (∏ v ∈ s, wTw v) = (-1 : ℂ) ^ mTw)
    (hTw : mTw % 2 = (Module.finrank ℤ_[2] (SelmerDual E_tw) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  have hRank := H2QuadraticNorm.finrank_quadratic_of_comp_two f g hf hg
  rw [hRank] at hKramer
  have hProduct := H2QuadraticParity.root_product_from_local_norms s w wTw hilbert index hLocal hHilbert
  rw [hRoot, hRootTw] at hProduct
  exact H2KummerFricke.fricke_sign_eq_mordellWeil_of_selmer_parity E F hχ hCoeff hL hm
    (H2QuadraticParity.parity_from_twist hTw hKramer hProduct)

#print axioms fricke_sign_of_twoPrimaryParity
#print axioms fricke_sign_of_quadratic_norm_comparison

end H2MonskyParity

