import H2QuadraticSelmer
import H2LocalImageConjugacy
import H2KummerComparison

/-! Compare the quadratic pullback Selmer group with the kernel of all
upper completion restrictions. -/
namespace H2UpperSelmer

open CategoryTheory ContinuousCohomology H2KummerCocycle H2KummerComparison
open H2QuadraticRestriction H2QuadraticLocal H2QuadraticSelmer

set_option maxHeartbeats 4000000

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : TopRep ℤ G} {W : Type*} (H : Subgroup G)

section Cocycle

variable {T : W → Type*} [∀ w, Group (T w)] (ψ : ∀ w, T w →* H)

/-- Local tests at upper places, with each place assigned to its lower place. -/
theorem local_tests_iff
    {V₀ : Type*} {D₀ : V₀ → Type*} [∀ v, Group (D₀ v)]
    (φ₀ : ∀ v, D₀ v →* G) (below : W → V₀)
    (toPlace : ∀ v k, ∃ (w : {w : W // below w = v}) (u : H),
      Set.range (ψ w.val) = {j : H | u * j * u⁻¹ ∈ conjugateImage H (φ₀ v) k})
    (fromPlace : ∀ w : W, ∃ (k : G) (u : H),
      Set.range (ψ w) = {j : H | u * j * u⁻¹ ∈ conjugateImage H (φ₀ (below w)) k})
    (c : Cocycles (TopRep.res H.subtype Y)) :
    (∀ v, LocalAbove Y H (φ₀ v) c) ↔
      ∀ w, Local (TopRep.res H.subtype Y) (ψ w) c := by
  have he (v : V₀) := localAbove_iff_places_of_conjugate_images Y H (φ₀ v)
    (fun w : {w : W // below w = v} => ψ w.val) (toPlace v)
    (fun w => by
      obtain ⟨k, u, hu⟩ := fromPlace w.val
      refine ⟨k, u, ?_⟩
      exact hu.trans (congrArg (fun v => {j : H | u * j * u⁻¹ ∈ conjugateImage H (φ₀ v) k}) w.property)) c
  exact ⟨fun h w => (he (below w)).1 (h (below w)) ⟨w, rfl⟩,
    fun h v => (he v).2 fun w => h w.val⟩

end Cocycle

section Cohomology

universe u

variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  {X₁ Y₁ : TopRep ℤ G₁} (f₁ : X₁ ⟶ Y₁)
  {V₁ W₁ : Type*} {D₁ : V₁ → Type*} [∀ v, Group (D₁ v)]
  (φ₁ : ∀ v, D₁ v →* G₁) (H₁ : Subgroup G₁)
  {T₁ : W₁ → Type u} [∀ w, Group (T₁ w)] [∀ w, TopologicalSpace (T₁ w)]
  [∀ w, IsTopologicalGroup (T₁ w)] (ψ₁ : ∀ w, T₁ w →ₜ* H₁)

private abbrev Xr := TopRep.res H₁.subtype X₁
private abbrev Yr := TopRep.res H₁.subtype Y₁
private abbrev fr := (TopRep.resFunctor H₁.subtype).map f₁

/-- Kernel of the cohomology map induced by coefficient inclusion, followed
by restriction at every upper completion. -/
def CompletionSelmer : Submodule ℤ (continuousCohomology 1 (Xr (X₁ := X₁) H₁)) :=
  ⨅ w, LinearMap.ker
    (((ContinuousCohomology.map (ψ₁ w) (𝟙 _) 1).hom.toLinearMap).comp
      ((ContinuousCohomology.map (ContinuousMonoidHom.id H₁) (fr f₁ H₁) 1).hom.toLinearMap))

/-- The cocycle model for the extension Selmer group is linearly equivalent
to the kernel defined by actual upper cohomology restriction maps. -/
def completionSelmerEquiv (hX : ContinuousOrbits X₁) (hY : ContinuousOrbits Y₁)
    (hloc : ∀ c : Cocycles (Yr (Y₁ := Y₁) H₁),
      (∀ v, LocalAbove Y₁ H₁ (φ₁ v) c) ↔
        ∀ w, Local (Yr (Y₁ := Y₁) H₁) (ψ₁ w : T₁ w →* H₁) c) :
    CompletionSelmer f₁ H₁ ψ₁ ≃ₗ[ℤ] ExtensionSelmer f₁ φ₁ H₁ hX := by
  let R := Xr (X₁ := X₁) H₁
  let S := Yr (Y₁ := Y₁) H₁
  let hx := restrictedOrbits H₁ X₁ hX
  let hy := restrictedOrbits H₁ Y₁ hY
  let e := cohomologyEquiv R hx
  have hmem (x : continuousCohomology 1 R) :
      e x ∈ ExtensionSelmer f₁ φ₁ H₁ hX ↔ x ∈ CompletionSelmer f₁ H₁ ψ₁ := by
    obtain ⟨c, hc⟩ := (LinearMap.range (coboundary R hx)).mkQ_surjective (e x)
    have htest (b : Cocycles R) (hb : classOf R hx b = e x) :
        (∀ v, LocalAbove Y₁ H₁ (φ₁ v) (mapCocycles (fr f₁ H₁) b)) ↔
          x ∈ CompletionSelmer f₁ H₁ ψ₁ := by
      have hproj :
          (ContinuousCohomology.map (ContinuousMonoidHom.id H₁) (fr f₁ H₁) 1).hom x =
            (cohomologyEquiv S hy).symm (classOf S hy (mapCocycles (fr f₁ H₁) b)) := by
        apply (cohomologyEquiv S hy).injective
        rw [LinearEquiv.apply_symm_apply, ← mapH1_classOf (fr f₁ H₁), hb]
        exact cohomologyEquiv_natural (fr f₁ H₁) hx hy x
      simp only [CompletionSelmer, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
      change _ ↔ ∀ w, (ContinuousCohomology.map (ψ₁ w) (𝟙 _) 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id H₁) (fr f₁ H₁) 1).hom x) = 0
      rw [hproj, hloc]
      constructor
      · intro hh w
        exact (restrict_eq_zero_iff_coboundary (X := S) (ψ₁ w) hy
          (mapCocycles (fr f₁ H₁) b)).2 (hh w)
      · intro hh w
        exact (restrict_eq_zero_iff_coboundary (X := S) (ψ₁ w) hy
          (mapCocycles (fr f₁ H₁) b)).1 (hh w)
    constructor
    · intro hm
      obtain ⟨b, hb, hb'⟩ := hm
      exact (htest b hb').1 ((mem_upperCocycles f₁ φ₁ H₁ b).1 hb)
    · intro hxmem
      exact ⟨c, (mem_upperCocycles f₁ φ₁ H₁ c).2 ((htest c hc).2 hxmem), hc⟩
  exact
    { toFun := fun x => ⟨e x.val, (hmem x.val).2 x.property⟩
      invFun := fun y => ⟨e.symm y.val,
        (hmem _).1 (by simpa only [e.apply_symm_apply] using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun n x => Subtype.ext (map_zsmul e n x.val) }

#print axioms completionSelmerEquiv

end Cohomology

end

end H2UpperSelmer
