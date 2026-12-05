import H2QuadraticLocal

/-! Quadratic maps on Selmer subgroups defined by local coboundary tests. -/
namespace H2QuadraticSelmer

open CategoryTheory H2KummerCocycle H2QuadraticRestriction H2QuadraticCorestriction H2QuadraticLocal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : TopRep ℤ G} (f : X ⟶ Y)
  {V : Type*} {D : V → Type*} [∀ v, Group (D v)] (φ : ∀ v, D v →* G)
  (H : Subgroup G)

private def localTest {J : Type*} {G' : Type*} [Group G'] [TopologicalSpace G']
    (Z : TopRep ℤ G') (ψ : J → G') : Submodule ℤ (Cocycles Z) :=
  let ev : Cocycles Z →ₗ[ℤ] (J → Z) :=
    { toFun := fun c j => c.val (ψ j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let δ : Z →ₗ[ℤ] (J → Z) :=
    { toFun := fun a j => Z.ρ (ψ j) a - a
      map_add' a b := by ext j; simp only [map_add, Pi.add_apply]; abel
      map_smul' n a := by ext j; simp only [map_zsmul, smul_sub, Pi.smul_apply, RingHom.id_apply] }
  (LinearMap.range δ).comap ev

private theorem mem_localTest {J : Type*} {G' : Type*} [Group G'] [TopologicalSpace G']
    (Z : TopRep ℤ G') (ψ : J → G') (c : Cocycles Z) :
    c ∈ localTest Z ψ ↔ ∃ a : Z, ∀ j, c.val (ψ j) = Z.ρ (ψ j) a - a := by
  change (∃ a : Z, (fun j => Z.ρ (ψ j) a - a) = fun j => c.val (ψ j)) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun j => (congrFun h j).symm⟩, fun ⟨a, h⟩ => ⟨a, funext fun j => (h j).symm⟩⟩

private abbrev restrictedMap :=
  (TopRep.resFunctor H.subtype).map f

private def lowerCocycles : Submodule ℤ (Cocycles X) :=
  ⨅ v : V, (localTest Y (φ v)).comap (mapCocycles f)

private def upperCocycles : Submodule ℤ (Cocycles (TopRep.res H.subtype X)) :=
  ⨅ v : V, ⨅ k : G,
    (localTest (TopRep.res H.subtype Y)
      (fun d : {d : D v // k⁻¹ * φ v d * k ∈ H} =>
        (⟨k⁻¹ * φ v d.val * k, d.property⟩ : H))).comap (mapCocycles (restrictedMap f H))

omit [IsTopologicalGroup G] in
theorem mem_lowerCocycles (c : Cocycles X) :
    c ∈ lowerCocycles f φ ↔ ∀ v, Local Y (φ v) (mapCocycles f c) := by
  simp only [lowerCocycles, Submodule.mem_iInf, Submodule.mem_comap, mem_localTest, Local]

omit [IsTopologicalGroup G] in
theorem mem_upperCocycles (c : Cocycles (TopRep.res H.subtype X)) :
    c ∈ upperCocycles f φ H ↔ ∀ v, LocalAbove Y H (φ v) (mapCocycles (restrictedMap f H) c) := by
  simp only [upperCocycles, Submodule.mem_iInf, Submodule.mem_comap, mem_localTest, LocalAbove]
  apply forall_congr' fun v => forall_congr' fun k => exists_congr fun a => ?_
  constructor
  · intro h d hd
    exact h ⟨d, hd⟩
  · intro h d
    exact h d.val d.property

/-- Global continuous classes satisfying the supplied lower local tests. -/
def BaseSelmer (hX : ContinuousOrbits X) : Submodule ℤ (H1 X hX) :=
  (lowerCocycles f φ).map (classOf X hX)

/-- Global continuous classes satisfying the pullback local tests above the
quadratic subgroup. -/
def ExtensionSelmer (hX : ContinuousOrbits X) :
    Submodule ℤ (H1 (TopRep.res H.subtype X) (restrictedOrbits H X hX)) :=
  (upperCocycles f φ H).map (classOf _ (restrictedOrbits H X hX))

private def restrictCocycle (c : Cocycles X) : Cocycles (TopRep.res H.subtype X) :=
  ⟨⟨fun h => c.val h.val, c.val.continuous.comp continuous_subtype_val⟩,
    fun g k => c.property g.val k.val⟩

private theorem restrict_mem_extension (hX : ContinuousOrbits X) (x : BaseSelmer f φ hX) :
    restrictH1 H X hX x.val ∈ ExtensionSelmer f φ H hX := by
  obtain ⟨c, hc, he⟩ := x.property
  refine ⟨restrictCocycle H c, (mem_upperCocycles f φ H _).2 ?_, ?_⟩
  · intro v
    exact localAbove_restrict Y H (φ v) (mapCocycles f c) _ (fun _ => rfl)
      ((mem_lowerCocycles f φ c).1 hc v)
  · change restrictH1 H X hX (classOf X hX c) = restrictH1 H X hX x.val
    exact congrArg (restrictH1 H X hX) he

/-- Quadratic restriction preserves the Selmer local conditions. -/
def restrictSelmer (hX : ContinuousOrbits X) :
    BaseSelmer f φ hX →ₗ[ℤ] ExtensionSelmer f φ H hX :=
  ((restrictH1 H X hX).domRestrict _).codRestrict _ (restrict_mem_extension f φ H hX)

private theorem map_corestrictCocycles (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (c : Cocycles (TopRep.res H.subtype X)) :
    mapCocycles f (corestrictCocycles H hH t ht X hOpen c) =
      corestrictCocycles H hH t ht Y hOpen (mapCocycles (restrictedMap f H) c) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  change f.hom ((corestrictCocycles H hH t ht X hOpen c).val g) =
    (corestrictCocycles H hH t ht Y hOpen (mapCocycles (restrictedMap f H) c)).val g
  by_cases hg : g ∈ H
  · have hx := corestrict_apply_mem H hH t ht X hOpen c ⟨g, hg⟩
    have hy := corestrict_apply_mem H hH t ht Y hOpen (mapCocycles (restrictedMap f H) c) ⟨g, hg⟩
    dsimp only at hx hy
    rw [hx, hy, map_add]
    exact congrArg (f.hom (c.val ⟨g, hg⟩) + ·) (TopRep.hom_comm_apply f t _)
  · have hl : t⁻¹ * g ∈ H := (H.mul_mem_iff_of_index_two hH).2
      (iff_of_false (mt H.inv_mem_iff.mp ht) hg)
    have hr : g * t ∈ H := (H.mul_mem_iff_of_index_two hH).2 (iff_of_false hg ht)
    rw [corestrict_apply_notMem H hH t ht X hOpen c g hg hl hr,
      corestrict_apply_notMem H hH t ht Y hOpen _ g hg hl hr, map_add]
    exact congrArg (· + f.hom (c.val _)) (TopRep.hom_comm_apply f t _)

private theorem corestrict_mem_base (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)
    (x : ExtensionSelmer f φ H hX) :
    corestrictH1 H hH t ht X hOpen hX x.val ∈ BaseSelmer f φ hX := by
  obtain ⟨c, hc, he⟩ := x.property
  refine ⟨corestrictCocycles H hH t ht X hOpen c, (mem_lowerCocycles f φ _).2 ?_, ?_⟩
  · intro v
    rw [map_corestrictCocycles f H hH t ht hOpen]
    exact local_corestrict Y H (φ v) hH t ht hOpen hY _
      ((mem_upperCocycles f φ H c).1 hc v)
  · change corestrictH1 H hH t ht X hOpen hX (classOf _ _ c) =
      corestrictH1 H hH t ht X hOpen hX x.val
    exact congrArg (corestrictH1 H hH t ht X hOpen hX) he

/-- Corestriction also preserves the Selmer local conditions. -/
noncomputable def corestrictSelmer (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) :
    ExtensionSelmer f φ H hX →ₗ[ℤ] BaseSelmer f φ hX :=
  ((corestrictH1 H hH t ht X hOpen hX).domRestrict _).codRestrict _
    (corestrict_mem_base f φ H hH t ht hOpen hX hY)

/-- The Selmer-level composite is multiplication by two. -/
theorem corestrict_restrict_selmer (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)
    (x : BaseSelmer f φ hX) :
    corestrictSelmer f φ H hH t ht hOpen hX hY (restrictSelmer f φ H hX x) = (2 : ℕ) • x :=
  Subtype.ext (corestrict_restrict H hH t ht X hOpen hX x.val)

#print axioms corestrict_restrict_selmer

end H2QuadraticSelmer

