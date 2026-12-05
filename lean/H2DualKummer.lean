import H2KummerLocalConditions
import H2KummerCoeff
import H2KummerSha
import H2SelmerParity

/-! The dual of the 2-primary Kummer sequence over the rationals. -/
namespace H2DualKummer

open UpperHalfPlane H2DualKummerAlgebra
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Identify the dual of the Mordell–Weil tensor term using the scalar
description of endomorphisms of the coefficient group. -/
noncomputable def pointsDualEquiv (M : Type) [AddCommGroup M] :
    ((M ⊗[ℤ] Coeff 2) →ₗ[ℤ] Coeff 2) ≃ₗ[ℤ_[2]] (M →ₗ[ℤ] ℤ_[2]) := by
  let e := H2KummerCoeff.coefficientEndEquiv 2
  let c : (M →ₗ[ℤ] (Coeff 2 →ₗ[ℤ] Coeff 2)) ≃ₗ[ℤ_[2]] (M →ₗ[ℤ] ℤ_[2]) :=
    { toFun := fun g => (e.restrictScalars ℤ).toLinearMap.comp g
      invFun := fun g => (e.symm.restrictScalars ℤ).toLinearMap.comp g
      left_inv := by intro g; apply LinearMap.ext; intro x; exact e.symm_apply_apply (g x)
      right_inv := by intro g; apply LinearMap.ext; intro x; exact e.apply_symm_apply (g x)
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro x
        exact e.map_add (a x) (b x)
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro x
        exact e.map_smul a (b x) }
  exact tensorDualEquiv.trans c

/-- For a primal short exact Kummer sequence, finite 2-primary Sha
identifies the rank of the character dual with Mordell–Weil rank. -/
theorem selmer_dual_rank_of_kummer
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {S : Type} [AddCommGroup S]
    (i : (E.Point ⊗[ℤ] Coeff 2) →ₗ[ℤ] S)
    (q : S →ₗ[ℤ] H2SelmerParity.PrimarySha E 2)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q) :
    Module.finrank ℤ_[2] (S →ₗ[ℤ] Coeff 2) = Module.finrank ℤ E.Point := by
  let f := pullback (R := ℤ_[2]) (T := Coeff 2) i
  let k := kerPullbackEquiv (R := ℤ_[2]) (T := Coeff 2) i q hq hex
  let j : LinearMap.ker f →+ (H2SelmerParity.PrimarySha E 2 →+ Coeff 2) :=
    { toFun := fun x => (k x).toAddMonoidHom
      map_zero' := by change (k 0).toAddMonoidHom = 0; rw [map_zero]; rfl
      map_add' := by
        intro x y
        change (k (x + y)).toAddMonoidHom = _
        rw [map_add]
        rfl }
  have hj : Function.Injective j := by
    intro x y h
    apply k.injective
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun h z
  exact (H2SelmerAlgebra.finrank_eq_of_finite_dual_kernel f (pullback_surjective i hi) j hj).trans
    ((pointsDualEquiv E.Point).finrank_eq.trans H2SelmerAlgebra.finrank_integral_dual)

/-- In the rational H2 proof, the dual Kummer maps and their properties
follow from primal Kummer exactness. -/
theorem fricke_sign_of_kummer_and_selmer_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {S : Type} [AddCommGroup S]
    (i : (E.Point ⊗[ℤ] Coeff 2) →ₗ[ℤ] S)
    (q : S →ₗ[ℤ] H2SelmerParity.PrimarySha E 2)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hSelmer : m % 2 = (Module.finrank ℤ_[2] (S →ₗ[ℤ] Coeff 2) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  rw [selmer_dual_rank_of_kummer E i q hi hq hex] at hSelmer
  exact (H2TauCetiRankParity.rank_parity_iff_fricke_sign E F hχ hCoeff hL hm).mp hSelmer

/-- Form the Selmer group by imposing the local conditions on global Kummer
cohomology, then apply the rational H2 sign argument. -/
theorem fricke_sign_of_global_kummer_and_selmer_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {B C D : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (i : (E.Point ⊗[ℤ] Coeff 2) →ₗ[ℤ] B)
    (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    (sha : LinearMap.ker loc ≃ₗ[ℤ] H2SelmerParity.PrimarySha E 2)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hSelmer : m % 2 = (Module.finrank ℤ_[2] (H2KummerLocalConditions.Selmer q loc →ₗ[ℤ] Coeff 2) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  let j := H2KummerLocalConditions.inclusion i q loc hex
  let r := H2KummerLocalConditions.projection q loc
  have he : LinearMap.range j = LinearMap.ker (sha.toLinearMap.comp r) := by
    change LinearMap.range (H2KummerLocalConditions.inclusion i q loc hex) =
      LinearMap.ker (sha.toLinearMap.comp (H2KummerLocalConditions.projection q loc))
    rw [H2KummerLocalConditions.range_inclusion_eq_ker_projection i q loc hex]
    ext x
    change (r x = 0) ↔ sha (r x) = 0
    exact ⟨fun h => by rw [h, map_zero], fun h => sha.injective (h.trans sha.map_zero.symm)⟩
  exact fricke_sign_of_kummer_and_selmer_parity E j (sha.toLinearMap.comp r)
    (H2KummerLocalConditions.inclusion_injective i q loc hex hi)
    (sha.surjective.comp (H2KummerLocalConditions.projection_surjective q loc hq))
    he F hχ hCoeff hL hm hSelmer

/-- The inverse image of primary Sha under the global Kummer projection. -/
noncomputable abbrev RationalSelmer (E : WeierstrassCurve.Affine ℚ)
    {B : Type} [AddCommGroup B] (q : B →ₗ[ℤ] H2KummerSha.GlobalPrimary E 2) :=
  H2KummerLocalConditions.Selmer q (H2KummerSha.localObstruction E 2)

/-- Rational H2 follows from the global 2-primary Kummer sequence and Selmer
parity when 2-primary Sha is finite and the newform matches the curve. -/
theorem fricke_sign_of_rational_kummer_and_selmer_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    {B : Type} [AddCommGroup B]
    (i : (E.Point ⊗[ℤ] Coeff 2) →ₗ[ℤ] B)
    (q : B →ₗ[ℤ] H2KummerSha.GlobalPrimary E 2)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hSelmer : m % 2 = (Module.finrank ℤ_[2] (RationalSelmer E q →ₗ[ℤ] Coeff 2) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  exact fricke_sign_of_global_kummer_and_selmer_parity E i q
    (H2KummerSha.localObstruction E 2) hi hq hex (H2KummerSha.shaKernelEquiv E 2)
    F hχ hCoeff hL hm hSelmer

#print axioms fricke_sign_of_rational_kummer_and_selmer_parity
#print axioms fricke_sign_of_global_kummer_and_selmer_parity
#print axioms pointsDualEquiv
#print axioms selmer_dual_rank_of_kummer
#print axioms fricke_sign_of_kummer_and_selmer_parity

end H2DualKummer
