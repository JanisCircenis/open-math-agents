import H2SelmerAlgebra
import H2TauCetiRankParity
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Conditional rational H2 through the dual of the p-primary Kummer sequence. -/
namespace H2SelmerParity

open UpperHalfPlane

/-- The coefficient group for the p-primary character dual. -/
noncomputable abbrev PadicModIntegers (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

/-- The p-primary subgroup of the existing Tate–Shafarevich group. -/
abbrev PrimarySha (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :=
  ↥(AddCommGroup.primaryComponent (↥E.tateShafarevich) p)

/-- With finite primary Sha, the maps from the dual Kummer sequence identify
the Selmer dual's rank with Mordell–Weil rank. -/
theorem selmer_rank_eq_mordellWeil_rank
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (p : ℕ) [Fact p.Prime] [Finite (PrimarySha E p)]
    {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]
    (toPoints : X →ₗ[ℤ_[p]] (E.Point →ₗ[ℤ] ℤ_[p]))
    (honto : Function.Surjective toPoints)
    (toSha : LinearMap.ker toPoints →+ (PrimarySha E p →+ PadicModIntegers p))
    (hfaithful : Function.Injective toSha) :
    Module.finrank ℤ_[p] X = Module.finrank ℤ E.Point :=
  (H2SelmerAlgebra.finrank_eq_of_finite_dual_kernel toPoints honto toSha hfaithful).trans
    H2SelmerAlgebra.finrank_integral_dual

/-- Dokchitser–Dokchitser's analytic/Selmer parity comparison, supplied as
`hSelmerParity`, yields H2 and the canonical Fricke sign under finite
primary Sha and the dual Kummer maps. -/
theorem fricke_sign_eq_mordellWeil_of_selmer_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    (p : ℕ) [Fact p.Prime] [Finite (PrimarySha E p)]
    {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]
    (toPoints : X →ₗ[ℤ_[p]] (E.Point →ₗ[ℤ] ℤ_[p]))
    (honto : Function.Surjective toPoints)
    (toSha : LinearMap.ker toPoints →+ (PrimarySha E p →+ PadicModIntegers p))
    (hfaithful : Function.Injective toSha)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hSelmerParity : m % 2 = (Module.finrank ℤ_[p] X : ℤ) % 2) :
    m % 2 = (Module.finrank ℤ E.Point : ℤ) % 2 ∧
      -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  have hr := selmer_rank_eq_mordellWeil_rank E p toPoints honto toSha hfaithful
  rw [hr] at hSelmerParity
  exact ⟨hSelmerParity,
    (H2TauCetiRankParity.rank_parity_iff_fricke_sign E F hχ hCoeff hL hm).mp hSelmerParity⟩

#print axioms selmer_rank_eq_mordellWeil_rank
#print axioms fricke_sign_eq_mordellWeil_of_selmer_parity

end H2SelmerParity
