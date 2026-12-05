import H2KummerCocycle
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-! The degree-one homogeneous cocycles are continuous crossed homomorphisms. -/
namespace H2KummerComparison

set_option linter.style.haveILetI false

open CategoryTheory ContRepresentation H2KummerCocycle

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep ℤ G)

abbrev Cochain (n : ℕ) := (TopRep.homogeneousCochains X).X n

abbrev HomogeneousZ :=
  LinearMap.ker ((TopRep.homogeneousCochains X).d 1 2).hom.toLinearMap

private theorem d₀_eval (b : Cochain X 0) (g h : G) :
    (((TopRep.homogeneousCochains X).d 0 1).hom b).val g h = b.val h - b.val g := by
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

private theorem d₁_eval (b : Cochain X 1) (g h k : G) :
    (((TopRep.homogeneousCochains X).d 1 2).hom b).val g h k =
      b.val h k - (b.val g k - b.val g h) := by
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

private theorem cochain₁_equivariant (b : Cochain X 1) (s g h : G) :
    b.val (s * g) (s * h) = X.ρ s (b.val g h) := by
  letI : Module ℤ X := X.hV2
  letI : Module ℤ C(G, X) := ContinuousMap.module
  have hb : ∀ t : G, X.ρ.coind₁.coind₁ t b.val = b.val := b.property
  have he := DFunLike.congr_fun (DFunLike.congr_fun (hb s) (s * g)) (s * h)
  change X.ρ s (b.val (s⁻¹ * (s * g)) (s⁻¹ * (s * h))) = _ at he
  simpa only [inv_mul_cancel_left] using he.symm

private theorem cocycle_triangle (b : HomogeneousZ X) (g h k : G) :
    b.val.val h k = b.val.val g k - b.val.val g h := by
  have hb : ((TopRep.homogeneousCochains X).d 1 2).hom b.val = 0 := b.property
  have he := congrArg (fun c : Cochain X 2 => c.val g h k) hb
  rw [d₁_eval] at he
  exact sub_eq_zero.mp he

/-- Evaluate a homogeneous cocycle with first argument one. -/
def toCross : HomogeneousZ X →ₗ[ℤ] Cocycles X where
  toFun b := ⟨b.val.val 1, fun g h => by
    have hh := cocycle_triangle X b 1 g (g * h)
    have he : b.val.val g (g * h) = X.ρ g (b.val.val 1 h) := by
      simpa only [mul_one] using cochain₁_equivariant X b.val g 1 h
    rw [he] at hh
    change b.val.val 1 (g * h) = b.val.val 1 g + X.ρ g (b.val.val 1 h)
    rw [hh]
    abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fromCrossCochain (c : Cocycles X) : Cochain X 1 :=
  ⟨⟨fun g => c.val - ContinuousMap.const G (c.val g),
    continuous_const.sub (ContinuousMap.continuous_const'.comp c.val.continuous)⟩, by
    letI : Module ℤ X := X.hV2
    letI : Module ℤ C(G, X) := ContinuousMap.module
    change ∀ s : G, X.ρ.coind₁.coind₁ s _ = _
    intro s
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change X.ρ s (c.val (s⁻¹ * h) - c.val (s⁻¹ * g)) = c.val h - c.val g
    rw [map_sub]
    have hg := c.property s (s⁻¹ * g)
    have hh := c.property s (s⁻¹ * h)
    rw [mul_inv_cancel_left] at hg hh
    rw [hg, hh]
    abel⟩

private def fromCross (c : Cocycles X) : HomogeneousZ X :=
  ⟨fromCrossCochain X c, by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    apply ContinuousMap.ext
    intro k
    change (((TopRep.homogeneousCochains X).d 1 2).hom (fromCrossCochain X c)).val g h k = 0
    rw [d₁_eval]
    change c.val k - c.val h - (c.val k - c.val g - (c.val h - c.val g)) = 0
    abel⟩

/-- The cocycle comparison is a linear equivalence. -/
noncomputable def cocycleEquiv : HomogeneousZ X ≃ₗ[ℤ] Cocycles X :=
  LinearEquiv.ofBijective (toCross X) ⟨by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change a.val.val g h = b.val.val g h
    rw [cocycle_triangle X a 1, cocycle_triangle X b 1]
    exact congrArg₂ (· - ·)
      (congrArg (fun c : Cocycles X => c.val h) hab)
      (congrArg (fun c : Cocycles X => c.val g) hab), by
    intro c
    refine ⟨fromCross X c, Subtype.ext (ContinuousMap.ext fun g => ?_)⟩
    change c.val g - c.val 1 = c.val g
    have h := c.property 1 1
    change c.val (1 * 1) = c.val 1 + X.ρ 1 (c.val 1) at h
    have hi : X.ρ (1 : G) (c.val 1) = c.val 1 := DFunLike.congr_fun (map_one X.ρ) _
    rw [one_mul, hi] at h
    have h1 : c.val 1 = 0 := by
      exact add_left_cancel (show c.val 1 + c.val 1 = c.val 1 + 0 by simpa only [add_zero] using h.symm)
    rw [h1, sub_zero]⟩

#print axioms cocycleEquiv

open Limits ContinuousCohomology

set_option maxHeartbeats 1500000

private abbrev K := TopRep.homogeneousCochains X

private def addEquivOfIso {A B : TopModuleCat ℤ} (e : A ≅ B) : A ≃+ B where
  toFun := fun a => e.hom.hom a
  invFun := fun b => e.inv.hom b
  map_add' a b := map_add e.hom.hom a b
  left_inv a := congrArg (fun f : A ⟶ A => f.hom a) e.hom_inv_id
  right_inv b := congrArg (fun f : B ⟶ B => f.hom b) e.inv_hom_id

private noncomputable def kernelIso :
    cocycles X 1 ≅ TopModuleCat.ker ((K X).d 1 2) :=
  KernelFork.mapIsoOfIsLimit ((K X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

private theorem kernelIso_val (z : cocycles X 1) :
    ((kernelIso X).hom.hom z).val = ((K X).iCycles 1).hom z := by
  have he : (kernelIso X).hom ≫ TopModuleCat.kerι ((K X).d 1 2) = (K X).iCycles 1 := by
    have h := KernelFork.mapOfIsLimit_ι (KernelFork.ofι ((K X).iCycles 1) ((K X).iCycles_d 1 2))
      (TopModuleCat.isLimitKer ((K X).d 1 2)) (𝟙 (Arrow.mk ((K X).d 1 2)))
    change (kernelIso X).hom ≫ TopModuleCat.kerι ((K X).d 1 2) =
      (K X).iCycles 1 ≫ 𝟙 _ at h
    exact h.trans (Category.comp_id _)
  exact congrArg (fun f : cocycles X 1 ⟶ Cochain X 1 => f.hom z) he

private noncomputable def cyclesEquiv : cocycles X 1 ≃ₗ[ℤ] Cocycles X :=
  (addEquivOfIso (kernelIso X)).toIntLinearEquiv.trans (cocycleEquiv X)

private theorem cyclesEquiv_eval (z : cocycles X 1) (g : G) :
    (cyclesEquiv X z).val g = (((K X).iCycles 1).hom z).val 1 g := by
  change (((kernelIso X).hom.hom z).val).val 1 g = _
  rw [kernelIso_val]

private theorem cochain₀_orbit (b : Cochain X 0) (g : G) :
    b.val g = X.ρ g (b.val 1) := by
  letI : Module ℤ X := X.hV2
  letI : Module ℤ C(G, X) := ContinuousMap.module
  have hb : ∀ s : G, X.ρ.coind₁ s b.val = b.val := b.property
  have h := DFunLike.congr_fun (hb g) g
  change X.ρ g (b.val (g⁻¹ * g)) = b.val g at h
  simpa only [inv_mul_cancel] using h.symm

private def orbitCochain (hX : ContinuousOrbits X) (a : X) : Cochain X 0 :=
  ⟨⟨fun g => X.ρ g a, hX a⟩, by
    letI : Module ℤ X := X.hV2
    letI : Module ℤ C(G, X) := ContinuousMap.module
    change ∀ s : G, X.ρ.coind₁ s _ = _
    intro s
    apply ContinuousMap.ext
    intro g
    change X.ρ s (X.ρ (s⁻¹ * g) a) = X.ρ g a
    have h := DFunLike.congr_fun (map_mul X.ρ s (s⁻¹ * g)) a
    change X.ρ (s * (s⁻¹ * g)) a = X.ρ s (X.ρ (s⁻¹ * g) a) at h
    simpa only [mul_inv_cancel_left] using h.symm⟩

private noncomputable abbrev toCycles := (K X).toCycles 0 1

private theorem toCycles_eval (hX : ContinuousOrbits X) (b : Cochain X 0) :
    cyclesEquiv X ((toCycles X).hom b) = coboundary X hX (b.val 1) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  rw [cyclesEquiv_eval]
  have h := congrArg (fun f : Cochain X 0 ⟶ Cochain X 1 => f.hom b)
    ((K X).toCycles_i 0 1)
  change ((K X).iCycles 1).hom ((toCycles X).hom b) = ((K X).d 0 1).hom b at h
  rw [h, d₀_eval, cochain₀_orbit X b g]
  rfl

private theorem boundaries (hX : ContinuousOrbits X) :
    (LinearMap.range (toCycles X).hom.toLinearMap).map (cyclesEquiv X).toLinearMap =
      LinearMap.range (coboundary X hX) := by
  ext c
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b.val 1, (toCycles_eval X hX b).symm⟩
  · rintro ⟨a, rfl⟩
    let b := orbitCochain X hX a
    refine ⟨(toCycles X).hom b, ⟨b, rfl⟩, ?_⟩
    exact (toCycles_eval X hX b).trans (congrArg (coboundary X hX) (DFunLike.congr_fun (map_one X.ρ) a))

private noncomputable def homologyIso :
    continuousCohomology 1 X ≅ TopModuleCat.coker (toCycles X) :=
  IsColimit.coconePointUniqueUpToIso
    ((K X).homologyIsCokernel 0 1 (by simp)) (TopModuleCat.isColimitCoker (toCycles X))

/-- The cocycle quotient agrees with Mathlib's first continuous cohomology. -/
noncomputable def cohomologyEquiv (hX : ContinuousOrbits X) :
    continuousCohomology 1 X ≃ₗ[ℤ] H1 X hX := by
  let e : continuousCohomology 1 X ≃+ ((cocycles X 1) ⧸
      LinearMap.range (toCycles X).hom.toLinearMap) :=
    addEquivOfIso (homologyIso X)
  exact e.toIntLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (cyclesEquiv X) (boundaries X hX))

theorem cohomologyEquiv_π (hX : ContinuousOrbits X) (z : cocycles X 1) :
    cohomologyEquiv X hX ((π X 1).hom z) = classOf X hX (cyclesEquiv X z) := by
  have h : π X 1 ≫ (homologyIso X).hom = TopModuleCat.cokerπ (toCycles X) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      ((K X).homologyIsCokernel 0 1 (by simp)) (TopModuleCat.isColimitCoker (toCycles X))
      WalkingParallelPair.one
  have hz := congrArg (fun f : cocycles X 1 ⟶ TopModuleCat.coker (toCycles X) => f.hom z) h
  change (homologyIso X).hom.hom ((π X 1).hom z) =
    (LinearMap.range (toCycles X).hom.toLinearMap).mkQ z at hz
  change Submodule.Quotient.equiv _ _ (cyclesEquiv X) (boundaries X hX)
    ((homologyIso X).hom.hom ((π X 1).hom z)) = _
  rw [hz]
  rfl

theorem π_surjective : Function.Surjective (π X 1).hom := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (toCycles X) ((homologyIso X).hom.hom x)
  refine ⟨z, (addEquivOfIso (homologyIso X)).injective ?_⟩
  have h : π X 1 ≫ (homologyIso X).hom = TopModuleCat.cokerπ (toCycles X) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      ((K X).homologyIsCokernel 0 1 (by simp)) (TopModuleCat.isColimitCoker (toCycles X))
      WalkingParallelPair.one
  exact (congrArg (fun f : cocycles X 1 ⟶ TopModuleCat.coker (toCycles X) => f.hom z) h).trans hz

#print axioms cohomologyEquiv
#print axioms cohomologyEquiv_π

variable {X}
variable {Y : TopRep ℤ G}

private theorem cochainsMap_id_eval (f : X ⟶ Y) (b : Cochain X 1) (g h : G) :
    (((cochainsMap (ContinuousMonoidHom.id G) f).f 1).hom b).val g h =
      f.hom (b.val g h) := rfl

private theorem cyclesEquiv_natural (f : X ⟶ Y) (z : cocycles X 1) :
    cyclesEquiv Y ((cocyclesMap (ContinuousMonoidHom.id G) f 1).hom z) =
      mapCocycles f (cyclesEquiv X z) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  rw [cyclesEquiv_eval]
  have h := HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id G) f) 1
  have he := congrArg (fun u : cocycles X 1 ⟶ Cochain Y 1 => u.hom z) h
  change ((K Y).iCycles 1).hom ((cocyclesMap (ContinuousMonoidHom.id G) f 1).hom z) =
    ((cochainsMap (ContinuousMonoidHom.id G) f).f 1).hom (((K X).iCycles 1).hom z) at he
  rw [he, cochainsMap_id_eval]
  exact congrArg f.hom (cyclesEquiv_eval X z g).symm

/-- The cocycle comparison intertwines the maps induced by coefficient morphisms. -/
theorem cohomologyEquiv_natural (f : X ⟶ Y) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)
    (x : continuousCohomology 1 X) :
    cohomologyEquiv Y hY ((ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1).hom x) =
      mapH1 f hX hY (cohomologyEquiv X hX x) := by
  obtain ⟨z, rfl⟩ := π_surjective X x
  have he := congrArg (fun u : cocycles X 1 ⟶ continuousCohomology 1 Y => u.hom z)
    (ContinuousCohomology.π_map (ContinuousMonoidHom.id G) f 1)
  change (ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1).hom ((π X 1).hom z) =
    (π Y 1).hom ((cocyclesMap (ContinuousMonoidHom.id G) f 1).hom z) at he
  rw [he, cohomologyEquiv_π, cyclesEquiv_natural, cohomologyEquiv_π, mapH1_classOf]

#print axioms cohomologyEquiv_natural


section Restriction

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

abbrev pullbackOrbits (ψ : D →ₜ* G) (hX : ContinuousOrbits X) :
    ContinuousOrbits (TopRep.res (ψ : D →* G) X) :=
  fun a => (hX a).comp ψ.continuous

private def pullbackCocycle (ψ : D →ₜ* G) (c : Cocycles X) :
    Cocycles (TopRep.res (ψ : D →* G) X) :=
  ⟨⟨fun g => c.val (ψ g), c.val.continuous.comp ψ.continuous⟩, fun g h => by
    change c.val (ψ (g * h)) = c.val (ψ g) + X.ρ (ψ g) (c.val (ψ h))
    rw [map_mul, c.property]⟩

private theorem cyclesEquiv_pullback (ψ : D →ₜ* G) (z : cocycles X 1) :
    cyclesEquiv (TopRep.res (ψ : D →* G) X) ((cocyclesMap ψ (𝟙 (TopRep.res (ψ : D →* G) X)) 1).hom z) =
      pullbackCocycle ψ (cyclesEquiv X z) := by
  let Y := TopRep.res (ψ : D →* G) X
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  rw [cyclesEquiv_eval]
  have h := HomologicalComplex.cyclesMap_i (cochainsMap ψ (𝟙 Y)) 1
  have he := congrArg (fun u : cocycles X 1 ⟶ Cochain Y 1 => u.hom z) h
  change ((K Y).iCycles 1).hom ((cocyclesMap ψ (𝟙 Y) 1).hom z) =
    ((cochainsMap ψ (𝟙 Y)).f 1).hom (((K X).iCycles 1).hom z) at he
  rw [he]
  have hEval (b : Cochain X 1) :
      (((cochainsMap ψ (𝟙 Y)).f 1).hom b).val 1 g =
        b.val (ψ 1) (ψ g) := rfl
  rw [hEval, map_one]
  exact (cyclesEquiv_eval X z (ψ g)).symm

/-- A class restricts to zero in Mathlib's first continuous cohomology exactly
when its crossed cocycle becomes a coboundary on the local group. -/
theorem restrict_eq_zero_iff_coboundary (ψ : D →ₜ* G) (hX : ContinuousOrbits X)
    (c : Cocycles X) :
    (ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : D →* G) X)) 1).hom
      ((cohomologyEquiv X hX).symm (classOf X hX c)) = 0 ↔
      ∃ a : X, ∀ d : D, c.val (ψ d) = X.ρ (ψ d) a - a := by
  let Y := TopRep.res (ψ : D →* G) X
  let hY := pullbackOrbits ψ hX
  obtain ⟨z, rfl⟩ := (cyclesEquiv X).surjective c
  rw [← cohomologyEquiv_π, LinearEquiv.symm_apply_apply]
  have he := congrArg (fun u : cocycles X 1 ⟶ continuousCohomology 1 Y => u.hom z)
    (ContinuousCohomology.π_map ψ (𝟙 Y) 1)
  change (ContinuousCohomology.map ψ (𝟙 Y) 1).hom ((π X 1).hom z) =
    (π Y 1).hom ((cocyclesMap ψ (𝟙 Y) 1).hom z) at he
  rw [he, ← (cohomologyEquiv Y hY).map_eq_zero_iff,
    cohomologyEquiv_π, cyclesEquiv_pullback, classOf_eq_zero]
  constructor
  · intro ⟨a, ha⟩
    refine ⟨a, fun d => ?_⟩
    exact (congrArg (fun b : Cocycles Y => b.val d) ha).symm
  · intro ⟨a, ha⟩
    exact ⟨a, Subtype.ext (ContinuousMap.ext fun d => (ha d).symm)⟩

#print axioms restrict_eq_zero_iff_coboundary

end Restriction
end H2KummerComparison



