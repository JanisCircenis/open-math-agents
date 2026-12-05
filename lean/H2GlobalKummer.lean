import H2KummerComparison
import H2KummerDivision
import H2RationalKummer

/-! The global Kummer sequence for the two-primary geometric points over the rationals. -/
namespace H2GlobalKummer

open H2KummerRepresentation H2KummerCocycle H2KummerExact
open H2RationalKummer H2KummerComparison

variable (E : WeierstrassCurve.Affine ℚ)

private theorem maps_primary {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {a : A} (ha : a ∈ AddCommGroup.primaryComponent A 2) :
    e a ∈ AddCommGroup.primaryComponent B 2 := by
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp ha
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

private def primaryEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) :
    ↥(AddCommGroup.primaryComponent A 2) ≃ₗ[ℤ] ↥(AddCommGroup.primaryComponent B 2) where
  toFun a := ⟨e a.val, maps_primary e a.property⟩
  invFun b := ⟨e.symm b.val, maps_primary e.symm b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv a := Subtype.ext (e.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (e.map_add a.val b.val)
  map_smul' n a := Subtype.ext (map_zsmul e n a.val)

noncomputable abbrev torsionComparison : continuousCohomology 1 (rationalTwoTorsion E) ≃ₗ[ℤ] TorsionH1 E :=
  cohomologyEquiv (rationalTwoTorsion E) (torsion_orbits E)

noncomputable abbrev pointComparison : continuousCohomology 1 E.galoisRepresentation ≃ₗ[ℤ] GeometricH1 E :=
  cohomologyEquiv E.galoisRepresentation (point_orbits E)

private noncomputable abbrev primaryComparison : H2KummerSha.GlobalPrimary E 2 ≃ₗ[ℤ] PrimaryH1 E :=
  primaryEquiv (pointComparison E).toAddEquiv

/-- The coefficient inclusion on Mathlib cohomology with codomain restricted
to the primary component. -/
noncomputable def globalProjection :
    continuousCohomology 1 (rationalTwoTorsion E) →ₗ[ℤ] H2KummerSha.GlobalPrimary E 2 :=
  (primaryComparison E).symm.toLinearMap.comp ((projection E).comp (torsionComparison E).toLinearMap)

theorem globalProjection_val (x : continuousCohomology 1 (rationalTwoTorsion E)) :
    (globalProjection E x).val = rationalGlobalMap E x := by
  apply (pointComparison E).injective
  change (pointComparison E) ((globalProjection E x).val) =
    (pointComparison E) (rationalGlobalMap E x)
  have he := congrArg Subtype.val
    ((primaryComparison E).apply_symm_apply (projection E (torsionComparison E x)))
  change (pointComparison E) ((globalProjection E x).val) =
    mapH1 (inclusion E) (torsion_orbits E) (point_orbits E) (torsionComparison E x) at he
  exact he.trans
    (cohomologyEquiv_natural (inclusion E) (torsion_orbits E) (point_orbits E) x).symm

private theorem geometric_powers_surjective [E.IsElliptic] (n : ℕ) :
    Function.Surjective fun a : E.galoisRepresentation => (2 : ℕ) ^ n • a := by
  classical
  have ha : IsAlgClosed (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgClosed ℚ
  have hb : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic :=
    show (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic from inferInstance
  have htwo : Function.Surjective fun a : E.galoisRepresentation => (2 : ℕ) • a := by
    exact H2KummerDivision.geometric_two_surjective (E.baseChange (AlgebraicClosure ℚ))
  induction n with
  | zero => intro a; exact ⟨a, by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨b, hb⟩ := ih a
    obtain ⟨c, hc⟩ := htwo b
    change (2 : ℕ) ^ n • b = a at hb
    change (2 : ℕ) • c = b at hc
    exact ⟨c, by change (2 : ℕ) ^ (n + 1) • c = a; rw [pow_succ, mul_smul, hc, hb]⟩

theorem globalProjection_surjective [E.IsElliptic] : Function.Surjective (globalProjection E) :=
  (primaryComparison E).symm.surjective.comp
    ((projection_surjective E (geometric_powers_surjective E)).comp (torsionComparison E).surjective)

/-- Geometric points fixed modulo primary torsion, modulo the sum of primary
torsion and the Galois-fixed geometric points. -/
noncomputable abbrev Source := Preimage (inclusion E) (point_orbits E) ⧸ LinearMap.ker (boundary E)

/-- The connecting map in Mathlib cohomology from the quotient of geometric points. -/
noncomputable def globalBoundary :
    Source E →ₗ[ℤ] continuousCohomology 1 (rationalTwoTorsion E) :=
  (torsionComparison E).symm.toLinearMap.comp (injectiveConnecting (inclusion E)
    (torsion_orbits E) (point_orbits E) (inclusion_embedding E).injective)

theorem globalBoundary_injective : Function.Injective (globalBoundary E) :=
  (torsionComparison E).symm.injective.comp (injectiveConnecting_injective (inclusion E)
    (torsion_orbits E) (point_orbits E) (inclusion_embedding E).injective)

theorem range_globalBoundary_eq_ker :
    LinearMap.range (globalBoundary E) = LinearMap.ker (globalProjection E) := by
  let f := injectiveConnecting (inclusion E) (torsion_orbits E) (point_orbits E)
    (inclusion_embedding E).injective
  have hf : LinearMap.range f = LinearMap.ker (projection E) := by
    rw [← range_boundary_eq_ker_projection]
    exact (range_injectiveConnecting (inclusion E) (torsion_orbits E) (point_orbits E)
      (inclusion_embedding E).injective).trans
      (range_connecting_eq_ker (inclusion E) (torsion_orbits E) (point_orbits E)
        (inclusion_embedding E).injective).symm
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx
    change (primaryComparison E).symm (projection E ((torsionComparison E)
      ((torsionComparison E).symm (f a)))) = 0
    rw [LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp (hf ▸ LinearMap.mem_range_self f a), map_zero]
  · intro hx
    have hz : projection E (torsionComparison E x) = 0 := by
      apply (primaryComparison E).symm.injective
      exact (LinearMap.mem_ker.mp hx).trans (map_zero (primaryComparison E).symm).symm
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (hf.symm ▸ LinearMap.mem_ker.mpr hz)
    exact ⟨a, (congrArg (torsionComparison E).symm ha).trans ((torsionComparison E).symm_apply_apply x)⟩

#print axioms globalProjection_val
#print axioms globalProjection_surjective
#print axioms globalBoundary_injective
#print axioms range_globalBoundary_eq_ker

end H2GlobalKummer

