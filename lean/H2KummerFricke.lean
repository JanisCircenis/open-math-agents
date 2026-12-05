import H2KummerTensor
import H2DualKummer

/-! The rational Fricke sign argument with the constructed global Kummer maps. -/
namespace H2KummerFricke

open UpperHalfPlane H2DualKummerAlgebra

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- View the cohomology maps as maps of abelian groups with their canonical
integer scalar action, as used by the Selmer rank theorem. -/
private noncomputable abbrev projection (E : WeierstrassCurve.Affine ℚ) :=
  (H2GlobalKummer.globalProjection E).toAddMonoidHom.toIntLinearMap

private noncomputable abbrev boundary (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :=
  (H2KummerTensor.kummerBoundary E).toAddMonoidHom.toIntLinearMap

private theorem exactness_values (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (x : continuousCohomology 1 (H2KummerRepresentation.rationalTwoTorsion E)) :
    (∃ y, H2KummerTensor.kummerBoundary E y = x) ↔ H2GlobalKummer.globalProjection E x = 0 := by
  change x ∈ LinearMap.range (H2KummerTensor.kummerBoundary E) ↔
    x ∈ LinearMap.ker (H2GlobalKummer.globalProjection E)
  rw [H2KummerTensor.range_kummerBoundary_eq_ker]

private theorem exactness_int {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : ∀ b, (∃ a, f a = b) ↔ g b = 0) :
    LinearMap.range f.toIntLinearMap = LinearMap.ker g.toIntLinearMap :=
  SetLike.ext h

/-- The arithmetic 2-primary Selmer group given by the global projection and
the local obstruction defining primary Sha. -/
noncomputable abbrev Selmer (E : WeierstrassCurve.Affine ℚ) :=
  H2DualKummer.RationalSelmer E (projection E)

/-- Under 2-Selmer parity and finite 2-primary Sha, the functional-equation
sign of the matching newform is the Mordell–Weil rank sign. -/
theorem fricke_sign_eq_mordellWeil_of_selmer_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hSelmer : m % 2 = (Module.finrank ℤ_[2]
      (Selmer E →ₗ[ℤ] Coeff 2) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) :=
  H2DualKummer.fricke_sign_of_rational_kummer_and_selmer_parity E
    (boundary E) (projection E)
    (H2KummerTensor.kummerBoundary_injective E)
    (H2GlobalKummer.globalProjection_surjective E)
    (exactness_int (H2KummerTensor.kummerBoundary E).toAddMonoidHom
      (H2GlobalKummer.globalProjection E).toAddMonoidHom (exactness_values E)) F hχ hCoeff hL hm hSelmer

#print axioms fricke_sign_eq_mordellWeil_of_selmer_parity

end H2KummerFricke

