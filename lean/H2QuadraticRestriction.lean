import H2KummerCocycle
import Mathlib.GroupTheory.IndexNormal

/-! Quadratic restriction in the continuous cocycle model for first cohomology. -/
namespace H2QuadraticRestriction

open H2KummerCocycle

variable {G : Type*} [Group G] [TopologicalSpace G]
  (H : Subgroup G) (X : TopRep ℤ G)

abbrev restrictedOrbits (hX : ContinuousOrbits X) :
    ContinuousOrbits (TopRep.res H.subtype X) :=
  fun a => (hX a).comp continuous_subtype_val

private def restrictCocycles :
    Cocycles X →ₗ[ℤ] Cocycles (TopRep.res H.subtype X) where
  toFun c := ⟨⟨fun h => c.val h.val, c.val.continuous.comp continuous_subtype_val⟩,
    fun g h => c.property g.val h.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction on continuous first cohomology. -/
def restrictH1 (hX : ContinuousOrbits X) :
    H1 X hX →ₗ[ℤ] H1 (TopRep.res H.subtype X) (restrictedOrbits H X hX) :=
  (LinearMap.range (coboundary X hX)).liftQ
    ((classOf _ (restrictedOrbits H X hX)).comp (restrictCocycles H X)) (by
      rintro _ ⟨a, rfl⟩
      change classOf _ (restrictedOrbits H X hX)
        (restrictCocycles H X (coboundary X hX a)) = 0
      exact (classOf_eq_zero _ (restrictedOrbits H X hX) _).2 ⟨a, rfl⟩)

private theorem two_nsmul_cocycle_of_vanish (hH : H.index = 2)
    (hX : ContinuousOrbits X) (c : Cocycles X) (hc : ∀ g ∈ H, c.val g = 0) :
    ∃ a : X, coboundary X hX a = (2 : ℕ) • c := by
  obtain ⟨t, ht, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp hH
  let a := c.val t
  have hfixed (h : G) (hh : h ∈ H) : X.ρ h a = a := by
    have hconj : t⁻¹ * h * t ∈ H := by
      simpa only [inv_inv] using (H.normal_of_index_eq_two hH).conj_mem h hh t⁻¹
    have he := c.property t (t⁻¹ * h * t)
    rw [show t * (t⁻¹ * h * t) = h * t by simp [← mul_assoc], hc _ hconj,
      map_zero, add_zero] at he
    simpa only [c.property h t, hc h hh, zero_add] using he
  refine ⟨-a, Subtype.ext (ContinuousMap.ext fun g => ?_)⟩
  change X.ρ g (-a) - (-a) = (2 : ℕ) • c.val g
  by_cases hg : g ∈ H
  · rw [map_neg, hfixed g hg, sub_self, hc g hg, nsmul_zero]
  · have hgt : g * t ∈ H := (H.mul_mem_iff_of_index_two hH).2 (iff_of_false hg ht)
    have hgi : g * t⁻¹ ∈ H :=
      (H.mul_mem_iff_of_index_two hH).2 (iff_of_false hg (mt H.inv_mem_iff.mp ht))
    have hgval : c.val g = a := by
      have he := c.property (g * t⁻¹) t
      rw [inv_mul_cancel_right, hc _ hgi, zero_add] at he
      exact he.trans (hfixed _ hgi)
    have he := c.property g t
    rw [hc _ hgt, hgval, eq_comm, add_eq_zero_iff_eq_neg] at he
    have hneg : X.ρ g a = -a := by
      simpa only [neg_neg] using congrArg (fun z : X => -z) he.symm
    rw [map_neg, hgval, two_nsmul, hneg]
    simp [sub_neg_eq_add]

/-- The kernel of restriction to an index-two subgroup is killed by two. -/
theorem two_nsmul_eq_zero_of_restrict_eq_zero (hH : H.index = 2)
    (hX : ContinuousOrbits X) (x : H1 X hX) (hx : restrictH1 H X hX x = 0) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨c, rfl⟩ := (LinearMap.range (coboundary X hX)).mkQ_surjective x
  change classOf _ (restrictedOrbits H X hX) (restrictCocycles H X c) = 0 at hx
  obtain ⟨a, ha⟩ := (classOf_eq_zero _ (restrictedOrbits H X hX) _).1 hx
  let d := c - coboundary X hX a
  have hd (g : G) (hg : g ∈ H) : d.val g = 0 := by
    have he := congrArg (fun z : Cocycles (TopRep.res H.subtype X) => z.val ⟨g, hg⟩) ha
    change X.ρ g a - a = c.val g at he
    change c.val g - (X.ρ g a - a) = 0
    exact sub_eq_zero.mpr he.symm
  obtain ⟨b, hb⟩ := two_nsmul_cocycle_of_vanish H X hH hX d hd
  have he : classOf X hX d = classOf X hX c := by
    change classOf X hX (c - coboundary X hX a) = _
    rw [map_sub, (classOf_eq_zero X hX _).2 ⟨a, rfl⟩, sub_zero]
  change (2 : ℕ) • classOf X hX c = 0
  rw [← he, ← map_nsmul, ← hb]
  exact (classOf_eq_zero X hX _).2 ⟨b, rfl⟩

#print axioms two_nsmul_eq_zero_of_restrict_eq_zero

end H2QuadraticRestriction

