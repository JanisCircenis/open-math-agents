import H2KummerFixedPoints
import H2RationalKummer

/-! The geometric source of the connecting map is the 2-power saturation of
the rational points, modulo rational points and primary torsion. -/
namespace H2KummerSaturation

open H2KummerRepresentation H2KummerCocycle H2KummerExact
open H2RationalKummer H2KummerFixedPoints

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

/-- A point fixed modulo primary torsion has a rational power-of-two multiple. -/
theorem mem_preimage_iff (a : E.galoisRepresentation) :
    a ∈ Preimage (inclusion E) (point_orbits E) ↔
      ∃ (n : ℕ) (P : E.Point), (2 : ℕ) ^ n • a = rationalInclusion E P := by
  change coboundary _ (point_orbits E) a ∈ LinearMap.range (mapCocycles (inclusion E)) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    have hT (t : rationalTwoTorsion E) : ∃ n : ℕ, (2 : ℕ) ^ n • t.val = 0 := t.property
    choose exponent hExp using hT
    have hs := (isCompact_range b.val.continuous).finite_of_discrete
    obtain ⟨n, hn⟩ := (hs.image exponent).bddAbove
    have hg (g : GQ) : (2 : ℕ) ^ n • (E.galoisRepresentation.ρ g a - a) = 0 := by
      have hh := congrArg (fun c : Cocycles E.galoisRepresentation => c.val g) hb
      change (b.val g).val = E.galoisRepresentation.ρ g a - a at hh
      rw [← hh]
      have hle : exponent (b.val g) ≤ n := hn ⟨_, ⟨g, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk, pow_add, mul_comm, mul_smul, hExp, nsmul_zero]
    have hfix (g : GQ) : E.galoisRepresentation.ρ g ((2 : ℕ) ^ n • a) = (2 : ℕ) ^ n • a := by
      rw [map_nsmul, ← sub_eq_zero, ← nsmul_sub]
      exact hg g
    obtain ⟨P, hP⟩ := (fixed_iff_rational E _).1 hfix
    exact ⟨n, P, hP.symm⟩
  · rintro ⟨n, P, hP⟩
    apply (mem_range_mapCocycles _ (inclusion_embedding E) _).2
    intro g
    have hh := rationalInclusion_fixed E P g
    rw [← hP, map_nsmul, ← sub_eq_zero, ← nsmul_sub] at hh
    exact ⟨⟨_, ⟨n, hh⟩⟩, rfl⟩

/-- The kernel of the connecting map is the sum of the rational subgroup and
the geometric primary torsion subgroup. -/
theorem boundary_eq_zero_iff (a : Preimage (inclusion E) (point_orbits E)) :
    boundary E a = 0 ↔
      ∃ (t : rationalTwoTorsion E) (P : E.Point),
        a.val = t.val + rationalInclusion E P := by
  rw [boundary, connecting_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨P, hP⟩ := (fixed_iff_rational E _).1 ht
    change rationalInclusion E P = a.val - t.val at hP
    exact ⟨t, P, by rw [hP]; abel⟩
  · rintro ⟨t, P, ht⟩
    refine ⟨t, fun g => ?_⟩
    change E.galoisRepresentation.ρ g (a.val - t.val) = a.val - t.val
    have hh : a.val - t.val = rationalInclusion E P := by rw [ht]; abel
    rw [hh]
    exact rationalInclusion_fixed E P g

#print axioms mem_preimage_iff
#print axioms boundary_eq_zero_iff

end H2KummerSaturation

