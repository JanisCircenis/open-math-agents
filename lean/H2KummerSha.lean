import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Isomorphisms

/-! The local condition on the primary part of the existing global cohomology. -/
namespace H2KummerSha

open ContinuousCohomology

abbrev GlobalPrimary (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :=
  ↥(AddCommGroup.primaryComponent (continuousCohomology 1 E.galoisRepresentation) p)

abbrev PrimarySha (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :=
  ↥(AddCommGroup.primaryComponent (↥E.tateShafarevich) p)

/-- Include primary Sha in the primary component of global cohomology. -/
noncomputable def includeSha (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :
    PrimarySha E p →ₗ[ℤ] GlobalPrimary E p :=
  (show PrimarySha E p →+ GlobalPrimary E p from
    { toFun := fun x => ⟨x.val.val, by
        obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
        exact ⟨n, congrArg (fun y : ↥E.tateShafarevich => y.val) hn⟩⟩
      map_zero' := rfl
      map_add' _ _ := rfl }).toIntLinearMap

theorem includeSha_injective (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :
    Function.Injective (includeSha E p) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : GlobalPrimary E p => x.val) h))

/-- Quotienting by primary Sha encodes vanishing at all places, as in the
existing definition of the Tate–Shafarevich group. -/
noncomputable abbrev localObstruction (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :=
  (LinearMap.range (includeSha E p)).mkQ

noncomputable def shaKernelEquiv (E : WeierstrassCurve.Affine ℚ) (p : ℕ) :
    LinearMap.ker (localObstruction E p) ≃ₗ[ℤ] PrimarySha E p :=
  ((LinearEquiv.ofInjective (includeSha E p) (includeSha_injective E p)).trans
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _).symm)).symm

#print axioms includeSha
#print axioms shaKernelEquiv

end H2KummerSha

