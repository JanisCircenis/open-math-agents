import H2KummerSha
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.LocallyConstant.Basic

/-! The 2-primary torsion subrepresentation of the geometric points. -/
namespace H2KummerRepresentation

open CategoryTheory ContinuousCohomology ContRepresentation

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : TopRep ℤ G) [DiscreteTopology X]

abbrev Torsion (p : ℕ) := ↥(AddCommGroup.primaryComponent X p)

private def action (p : ℕ) (g : G) : Torsion X p →L[ℤ] Torsion X p where
  toLinearMap :=
    { toFun := fun x => ⟨X.ρ g x.val, by
        obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
        exact ⟨n, by change p ^ n • X.ρ g x.val = 0; rw [← map_nsmul, hn, map_zero]⟩⟩
      map_add' := fun a b => Subtype.ext (map_add (X.ρ g) a.val b.val)
      map_smul' := fun n a => Subtype.ext (map_zsmul (X.ρ g) n a.val) }
  cont := continuous_of_discreteTopology

noncomputable def torsionRep (p : ℕ) : TopRep ℤ G :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := action X p
      map_one' := by
        ext x
        exact DFunLike.congr_fun (map_one X.ρ) x.val
      map_mul' := fun g h => by
        ext x
        exact DFunLike.congr_fun (map_mul X.ρ g h) x.val })

noncomputable def torsionInclusion (p : ℕ) : torsionRep X p ⟶ X := by
  letI : Module ℤ X := X.hV2
  exact TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap :=
            { toFun := Subtype.val
              map_add' := fun _ _ => rfl
              map_smul' := fun n a => by
                change ((n • a : Torsion X p) : X) = X.hV2.smul n a.val
                rw [int_smul_eq_zsmul]
                exact map_zsmul (AddCommGroup.primaryComponent X p).subtype n a }
          cont := continuous_subtype_val }
      isIntertwining' := fun _ => rfl }

/-- The cohomology map induced by inclusion of the primary torsion points. -/
noncomputable def toGlobal (p : ℕ) :
    continuousCohomology 1 (torsionRep X p) →ₗ[ℤ] continuousCohomology 1 X :=
  (ContinuousCohomology.map (ContinuousMonoidHom.id G) (torsionInclusion X p) 1).hom.toLinearMap

end

abbrev GQ := Field.absoluteGaloisGroup ℚ

private instance (E : WeierstrassCurve.Affine ℚ) : DiscreteTopology E.galoisRepresentation :=
  ⟨rfl⟩

noncomputable abbrev rationalTwoTorsion (E : WeierstrassCurve.Affine ℚ) : TopRep ℤ GQ :=
  torsionRep E.galoisRepresentation 2

noncomputable def rationalGlobalMap (E : WeierstrassCurve.Affine ℚ) :
    continuousCohomology 1 (rationalTwoTorsion E) →ₗ[ℤ]
      continuousCohomology 1 E.galoisRepresentation :=
  toGlobal E.galoisRepresentation 2

private theorem locallyConstant_algOrbit (x : AlgebraicClosure ℚ) :
    IsLocallyConstant (fun g : GQ => g.toAlgHom x) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro g
  let S : Set GQ :=
    (MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).carrier
  haveI : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic ℚ)
  have hS : IsOpen S := stabilizer_isOpen_of_isIntegral x
  refine ⟨(fun h : GQ => g⁻¹ * h) ⁻¹' S,
    hS.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · change (g⁻¹ * g : GQ).toAlgHom x = x
    simp
  · intro h hh
    change (g⁻¹ * h : GQ).toAlgHom x = x at hh
    calc
      h.toAlgHom x = (g * (g⁻¹ * h) : GQ).toAlgHom x := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = g.toAlgHom x := by rw [Field.absoluteGaloisGroup.mul_toAlgHom]; exact congrArg g.toAlgHom hh

/-- Each geometric point has a continuous orbit map for the Krull topology. -/
theorem continuous_point_orbit (E : WeierstrassCurve.Affine ℚ)
    (P : E.galoisRepresentation) :
    Continuous (fun g : GQ => E.galoisRepresentation.ρ g P) := by
  classical
  apply IsLocallyConstant.continuous
  cases P with
  | zero =>
    exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro g
    filter_upwards [(locallyConstant_algOrbit x).eventually_eq g,
      (locallyConstant_algOrbit y).eventually_eq g] with k hx hy
    change WeierstrassCurve.Affine.Point.map (W' := E) k.toAlgHom (.some x y h) =
      WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom (.some x y h)
    change WeierstrassCurve.Affine.Point.some (k.toAlgHom x) (k.toAlgHom y) _ =
      WeierstrassCurve.Affine.Point.some (g.toAlgHom x) (g.toAlgHom y) _
    simpa only [WeierstrassCurve.Affine.Point.some.injEq] using And.intro hx hy

#print axioms continuous_point_orbit

#print axioms rationalGlobalMap

end H2KummerRepresentation

