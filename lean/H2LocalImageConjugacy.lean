import H2QuadraticLocalImages

/-! Local coboundary tests depend only on the conjugacy classes of the images. -/
namespace H2QuadraticLocal

open H2KummerCocycle

variable {G : Type*} [Group G] [TopologicalSpace G]
  (X : TopRep ℤ G)

omit [TopologicalSpace G] in
private theorem rho_mul_apply (g h : G) (a : X) :
    X.ρ (g * h) a = X.ρ g (X.ρ h a) :=
  DFunLike.congr_fun (map_mul X.ρ g h) a

/-- A witness on a local image transports to every inner conjugate. -/
theorem witness_on_conjugate (c : Cocycles X) (u : G) (S : Set G)
    (hS : ∃ a : X, ∀ g ∈ S, c.val g = X.ρ g a - a) :
    ∃ b : X, ∀ j : G, u * j * u⁻¹ ∈ S → c.val j = X.ρ j b - b := by
  obtain ⟨a, ha⟩ := hS
  refine ⟨X.ρ u⁻¹ (a + c.val u), fun j hj => ?_⟩
  let g := u * j * u⁻¹
  have he : u * j = g * u := by simp [g]
  have h := c.property u j
  rw [he, c.property g u, ha g hj] at h
  have hh := congrArg (fun x : X => X.ρ u⁻¹ x) h
  have hone (b : X) : X.ρ (1 : G) b = b := DFunLike.congr_fun (map_one X.ρ) b
  simp only [map_add, map_sub, ← rho_mul_apply, inv_mul_cancel, hone] at hh
  have hmul : j * u⁻¹ = u⁻¹ * g := by simp [g, ← mul_assoc]
  rw [← rho_mul_apply, hmul, map_add, map_add]
  apply eq_sub_of_add_eq
  calc
    c.val j + (X.ρ u⁻¹ a + X.ρ u⁻¹ (c.val u)) =
        (X.ρ u⁻¹ (c.val u) + c.val j) + X.ρ u⁻¹ a := by abel
    _ = _ := by rw [← hh]; abel

theorem witness_on_conjugate_iff (c : Cocycles X) (u : G) (S : Set G) :
    (∃ b : X, ∀ j : G, u * j * u⁻¹ ∈ S → c.val j = X.ρ j b - b) ↔
      ∃ a : X, ∀ g ∈ S, c.val g = X.ρ g a - a := by
  refine ⟨fun h => ?_, witness_on_conjugate X c u S⟩
  obtain ⟨a, ha⟩ := witness_on_conjugate X c u⁻¹ {j | u * j * u⁻¹ ∈ S} h
  exact ⟨a, fun g hg => ha g (by simpa [mul_assoc] using hg)⟩

#print axioms witness_on_conjugate_iff

section Places

variable {D W : Type*} [Group D] {D' : W → Type*} [∀ w, Group (D' w)]
  (H : Subgroup G) (φ : D →* G) (ψ : ∀ w, D' w →* H)

private theorem local_iff_witness_range (w : W) (c : Cocycles (TopRep.res H.subtype X)) :
    Local (TopRep.res H.subtype X) (ψ w) c ↔
      ∃ a : X, ∀ h ∈ Set.range (ψ w), c.val h = X.ρ h.val a - a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun h hh => ?_⟩
    obtain ⟨d, hd⟩ := hh
    exact hd ▸ ha d
  · rintro ⟨a, ha⟩
    exact ⟨a, fun d => ha _ (Set.mem_range_self d)⟩

/-- It suffices that the two families of local images agree up to
conjugation inside the upper global Galois group. -/
theorem localAbove_iff_places_of_conjugate_images
    (toPlace : ∀ k : G, ∃ (w : W) (u : H), Set.range (ψ w) =
      {j : H | u * j * u⁻¹ ∈ conjugateImage H φ k})
    (fromPlace : ∀ w : W, ∃ (k : G) (u : H), Set.range (ψ w) =
      {j : H | u * j * u⁻¹ ∈ conjugateImage H φ k})
    (c : Cocycles (TopRep.res H.subtype X)) :
    LocalAbove X H φ c ↔ ∀ w : W, Local (TopRep.res H.subtype X) (ψ w) c := by
  rw [localAbove_iff_witness_on_images]
  have hw (k : G) (w : W) (u : H)
      (hu : Set.range (ψ w) = {j : H | u * j * u⁻¹ ∈ conjugateImage H φ k}) :
      Local (TopRep.res H.subtype X) (ψ w) c ↔
        ∃ a : X, ∀ h ∈ conjugateImage H φ k, c.val h = X.ρ h.val a - a := by
    rw [local_iff_witness_range, hu]
    exact witness_on_conjugate_iff (TopRep.res H.subtype X) c u (conjugateImage H φ k)
  exact ⟨fun h w => by
    obtain ⟨k, u, hu⟩ := fromPlace w
    exact (hw k w u hu).2 (h k), fun h k => by
    obtain ⟨w, u, hu⟩ := toPlace k
    exact (hw k w u hu).1 (h w)⟩

#print axioms localAbove_iff_places_of_conjugate_images

end Places

end H2QuadraticLocal
