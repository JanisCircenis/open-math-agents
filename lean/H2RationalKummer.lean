import H2KummerExact
import H2KummerRepresentation

/-! The global Kummer maps over the rationals in the continuous cocycle model. -/
namespace H2RationalKummer

open CategoryTheory H2KummerRepresentation H2KummerCocycle H2KummerExact

local instance : CompactSpace GQ := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  exact (InfiniteGalois.continuousMulEquivToLimit ℚ (AlgebraicClosure ℚ)).symm.compactSpace

local instance (E : WeierstrassCurve.Affine ℚ) : DiscreteTopology E.galoisRepresentation :=
  ⟨rfl⟩

local instance (E : WeierstrassCurve.Affine ℚ) : DiscreteTopology (rationalTwoTorsion E) := by
  change DiscreteTopology (Torsion E.galoisRepresentation 2)
  infer_instance

variable (E : WeierstrassCurve.Affine ℚ)

noncomputable abbrev inclusion := torsionInclusion E.galoisRepresentation 2

theorem inclusion_embedding : Topology.IsEmbedding (inclusion E).hom := by
  change Topology.IsEmbedding (Subtype.val :
    Torsion E.galoisRepresentation 2 → E.galoisRepresentation)
  exact Topology.IsEmbedding.subtypeVal

theorem torsion_orbits : ContinuousOrbits (rationalTwoTorsion E) := by
  intro a
  apply (inclusion_embedding E).continuous_iff.mpr
  exact continuous_point_orbit E a.val

theorem point_orbits : ContinuousOrbits E.galoisRepresentation := continuous_point_orbit E

abbrev TorsionH1 := H1 (rationalTwoTorsion E) (torsion_orbits E)
abbrev GeometricH1 := H1 E.galoisRepresentation (point_orbits E)

abbrev PrimaryH1 := ↥(AddCommGroup.primaryComponent (GeometricH1 E) 2)

private theorem inclusion_range (a : E.galoisRepresentation) :
    a ∈ Set.range (inclusion E).hom ↔ a ∈ AddCommGroup.primaryComponent E.galoisRepresentation 2 := by
  change (∃ x : Torsion E.galoisRepresentation 2, x.val = a) ↔ _
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

/-- Inclusion of torsion coefficients followed by restriction of the codomain
to the primary component. -/
noncomputable def projection : TorsionH1 E →ₗ[ℤ] PrimaryH1 E :=
  (mapH1 (inclusion E) (torsion_orbits E) (point_orbits E)).codRestrict
    (AddCommGroup.primaryComponent (GeometricH1 E) 2).toIntSubmodule
    (fun c => range_mapH1_le_primary (inclusion E) (torsion_orbits E) (point_orbits E) 2
      (fun a => by
        obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp a.property
        exact ⟨n, Subtype.ext hn⟩)
      (LinearMap.mem_range_self _ c))

/-- The arithmetic input for surjectivity is geometric division by powers of two. -/
theorem projection_surjective
    (hdiv : ∀ n : ℕ, Function.Surjective fun a : E.galoisRepresentation => (2 : ℕ) ^ n • a) :
    Function.Surjective (projection E) := by
  intro x
  obtain ⟨c, hc⟩ := primary_le_range_mapH1 (inclusion E) (torsion_orbits E) (point_orbits E)
    (inclusion_embedding E) 2 (inclusion_range E) hdiv x.property
  exact ⟨c, Subtype.ext hc⟩

/-- The connecting map sends a point fixed modulo torsion to the class of its
torsion-valued coboundary. -/
noncomputable def boundary : Preimage (inclusion E) (point_orbits E) →ₗ[ℤ] TorsionH1 E :=
  connecting (inclusion E) (torsion_orbits E) (point_orbits E) (inclusion_embedding E).injective

theorem range_boundary_eq_ker_projection :
    LinearMap.range (boundary E) = LinearMap.ker (projection E) := by
  rw [boundary, range_connecting_eq_ker]
  ext c
  constructor
  · intro hc
    exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hc))
  · intro hc
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hc))

#print axioms projection
#print axioms projection_surjective
#print axioms range_boundary_eq_ker_projection

end H2RationalKummer

