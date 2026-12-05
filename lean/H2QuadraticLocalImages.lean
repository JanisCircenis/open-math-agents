import H2QuadraticLocal

/-! A comparison of the local tests using the images of the local Galois maps. -/
namespace H2QuadraticLocal

open H2KummerCocycle

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D]
  (X : TopRep ℤ G) (H : Subgroup G) (φ : D →* G)

/-- The subgroup elements that lie in the indicated conjugate of the lower
local image, viewed as a subset of the quadratic subgroup. -/
def conjugateImage (k : G) : Set H :=
  {h | ∃ d : D, h.val = k⁻¹ * φ d * k}

theorem localAbove_iff_witness_on_images (c : Cocycles (TopRep.res H.subtype X)) :
    LocalAbove X H φ c ↔
      ∀ k : G, ∃ a : X, ∀ h ∈ conjugateImage H φ k, c.val h = X.ρ h.val a - a := by
  constructor
  · intro hc k
    obtain ⟨a, ha⟩ := hc k
    refine ⟨a, fun h ⟨d, hd⟩ => ?_⟩
    have hm : k⁻¹ * φ d * k ∈ H := hd ▸ h.property
    have he : (⟨k⁻¹ * φ d * k, hm⟩ : H) = h := Subtype.ext hd.symm
    exact he ▸ ha d hm
  · intro hc k
    obtain ⟨a, ha⟩ := hc k
    exact ⟨a, fun d hd => ha ⟨_, hd⟩ ⟨d, rfl⟩⟩

/-- The pullback tests are the completion tests once the images of the
completion maps and the conjugate pullback images cover the same family. -/
theorem localAbove_iff_places_of_images
    {W : Type*} {D' : W → Type*} [∀ w, Group (D' w)] (ψ : ∀ w, D' w →* H)
    (toPlace : ∀ k : G, ∃ w : W, Set.range (ψ w) = conjugateImage H φ k)
    (fromPlace : ∀ w : W, ∃ k : G, Set.range (ψ w) = conjugateImage H φ k)
    (c : Cocycles (TopRep.res H.subtype X)) :
    LocalAbove X H φ c ↔ ∀ w : W, Local (TopRep.res H.subtype X) (ψ w) c := by
  rw [localAbove_iff_witness_on_images]
  constructor
  · intro hc w
    obtain ⟨k, hk⟩ := fromPlace w
    obtain ⟨a, ha⟩ := hc k
    exact ⟨a, fun d => ha (ψ w d) (hk ▸ Set.mem_range_self d)⟩
  · intro hc k
    obtain ⟨w, hw⟩ := toPlace k
    obtain ⟨a, ha⟩ := hc w
    refine ⟨a, fun h hh => ?_⟩
    obtain ⟨d, rfl⟩ : h ∈ Set.range (ψ w) := hw.symm ▸ hh
    exact ha d

#print axioms localAbove_iff_places_of_images

end H2QuadraticLocal
