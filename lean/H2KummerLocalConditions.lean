import H2DualKummerAlgebra

/-! Taking the inverse image of the local conditions in a global Kummer sequence. -/
namespace H2KummerLocalConditions

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

abbrev Selmer (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D) :=
  LinearMap.ker (loc.comp q)

/-- The global Kummer map lands in the inverse image of the local conditions. -/
def inclusion (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D)
    (hex : LinearMap.range i = LinearMap.ker q) : A →ₗ[ℤ] Selmer q loc :=
  i.codRestrict _ (fun a => by
    have ha : i a ∈ LinearMap.ker q := hex ▸ LinearMap.mem_range_self i a
    change loc (q (i a)) = 0
    rw [LinearMap.mem_ker.mp ha, map_zero])

/-- The restriction of the global cohomology map to Selmer classes. -/
def projection (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D) :
    Selmer q loc →ₗ[ℤ] LinearMap.ker loc :=
  (q.comp (Selmer q loc).subtype).codRestrict _ (fun b => b.property)

theorem inclusion_injective (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D)
    (hex : LinearMap.range i = LinearMap.ker q) (hi : Function.Injective i) :
    Function.Injective (inclusion i q loc hex) :=
  fun _ _ h => hi (congrArg Subtype.val h)

theorem projection_surjective (q : B →ₗ[ℤ] C) (loc : C →ₗ[ℤ] D)
    (hq : Function.Surjective q) : Function.Surjective (projection q loc) := by
  intro c
  obtain ⟨b, hb⟩ := hq c
  have hloc : loc (q b) = 0 := hb ▸ (LinearMap.mem_ker.mp c.property)
  exact ⟨⟨b, LinearMap.mem_ker.mpr hloc⟩, Subtype.ext hb⟩

theorem range_inclusion_eq_ker_projection (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C)
    (loc : C →ₗ[ℤ] D) (hex : LinearMap.range i = LinearMap.ker q) :
    LinearMap.range (inclusion i q loc hex) = LinearMap.ker (projection q loc) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    have ha : i a ∈ LinearMap.ker q := hex ▸ LinearMap.mem_range_self i a
    exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp ha))
  · intro hb
    have hq : (b : B) ∈ LinearMap.ker q :=
      LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hb))
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (hex.symm ▸ hq)
    exact LinearMap.mem_range.mpr ⟨a, Subtype.ext ha⟩

#print axioms inclusion_injective
#print axioms projection_surjective
#print axioms range_inclusion_eq_ker_projection

end H2KummerLocalConditions

