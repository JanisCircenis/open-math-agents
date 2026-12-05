import H2CocycleTransport
import H2QuadraticLocal

/-! A compatible change of model transports the Selmer kernel defined by
restriction of the pushforward cohomology class. -/
namespace H2CocycleTransport

open CategoryTheory ContinuousCohomology H2KummerComparison H2KummerCocycle

noncomputable section

set_option maxHeartbeats 3500000

universe u

variable {G D : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {X Z : TopRep ℤ G} {Y U : TopRep ℤ D}
  {W : Type*} {T : W → Type u} [∀ w, Group (T w)] [∀ w, TopologicalSpace (T w)]
  [∀ w, IsTopologicalGroup (T w)]

/-- Kernel of all local restrictions after the coefficient map. -/
def localKernel (i : X ⟶ Z) (ψ : ∀ w, T w →ₜ* G) :
    Submodule ℤ (continuousCohomology 1 X) :=
  ⨅ w, LinearMap.ker
    (((ContinuousCohomology.map (ψ w) (𝟙 _) 1).hom.toLinearMap).comp
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) i 1).hom.toLinearMap))

theorem mem_localKernel_class (i : X ⟶ Z) (ψ : ∀ w, T w →ₜ* G)
    (hX : ContinuousOrbits X) (hZ : ContinuousOrbits Z) (c : Cocycles X) :
    (cohomologyEquiv X hX).symm (classOf X hX c) ∈ localKernel i ψ ↔
      ∀ w, H2QuadraticLocal.Local Z (ψ w : T w →* G) (mapCocycles i c) := by
  let x := (cohomologyEquiv X hX).symm (classOf X hX c)
  have he : (ContinuousCohomology.map (ContinuousMonoidHom.id G) i 1).hom x =
      (cohomologyEquiv Z hZ).symm (classOf Z hZ (mapCocycles i c)) := by
    apply (cohomologyEquiv Z hZ).injective
    rw [LinearEquiv.apply_symm_apply, ← mapH1_classOf i hX hZ]
    exact (cohomologyEquiv_natural i hX hZ x).trans
      (congrArg (mapH1 i hX hZ) ((cohomologyEquiv X hX).apply_symm_apply _))
  simp only [localKernel, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  change (∀ w, (ContinuousCohomology.map (ψ w) (𝟙 _) 1).hom
    ((ContinuousCohomology.map (ContinuousMonoidHom.id G) i 1).hom x) = 0) ↔ _
  rw [he]
  constructor
  · intro h w
    exact (restrict_eq_zero_iff_coboundary (ψ w) hZ (mapCocycles i c)).1 (h w)
  · intro h w
    exact (restrict_eq_zero_iff_coboundary (ψ w) hZ (mapCocycles i c)).2 (h w)

theorem h1Equiv_classOf (e : Change X Y)
    (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) (c : Cocycles X) :
    h1Equiv e hX hY (classOf X hX c) = classOf Y hY (cocycleEquiv e c) := rfl

/-- Transport the local kernels through equivariant changes of the
Galois group and coefficient models. -/
def localKernelEquiv (e : Change X Y) (a : Change Z U)
    (i : X ⟶ Z) (j : Y ⟶ U)
    (ψ : ∀ w, T w →ₜ* G) (χ : ∀ w, T w →ₜ* D)
    (hψ : ∀ w t, e.group (ψ w t) = χ w t)
    (hχ : ∀ w t, a.group (ψ w t) = χ w t)
    (hi : ∀ x : X, a.coeff (i.hom x) = j.hom (e.coeff x))
    (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)
    (hZ : ContinuousOrbits Z) (hU : ContinuousOrbits U) :
    localKernel i ψ ≃ₗ[ℤ] localKernel j χ := by
  let p := (cohomologyEquiv X hX).trans
    ((h1Equiv e hX hY).trans (cohomologyEquiv Y hY).symm)
  have hp (x : continuousCohomology 1 X) :
      x ∈ localKernel i ψ ↔ p x ∈ localKernel j χ := by
    obtain ⟨c, hc⟩ := (LinearMap.range (coboundary X hX)).mkQ_surjective
      (cohomologyEquiv X hX x)
    change classOf X hX c = _ at hc
    have hx : (cohomologyEquiv X hX).symm (classOf X hX c) = x := by
      rw [hc, LinearEquiv.symm_apply_apply]
    have hy : p x = (cohomologyEquiv Y hY).symm
        (classOf Y hY (cocycleEquiv e c)) := by
      change (cohomologyEquiv Y hY).symm (h1Equiv e hX hY ((cohomologyEquiv X hX) x)) = _
      rw [← hc, h1Equiv_classOf]
    conv_lhs => rw [← hx, mem_localKernel_class i ψ hX hZ]
    rw [hy, mem_localKernel_class j χ hY hU]
    have eval (w : W) (t : T w) :
        (mapCocycles j (cocycleEquiv e c)).val (χ w t) =
          a.coeff ((mapCocycles i c).val (ψ w t)) := by
      change j.hom (e.coeff (c.val (e.group.symm (χ w t)))) =
        a.coeff (i.hom (c.val (ψ w t)))
      rw [← hψ, e.group.symm_apply_apply, hi]
    constructor
    · intro h w
      obtain ⟨z, hz⟩ := h w
      refine ⟨a.coeff z, fun t => ?_⟩
      change (mapCocycles j (cocycleEquiv e c)).val (χ w t) = U.ρ (χ w t) (a.coeff z) - a.coeff z
      have hz' : (mapCocycles i c).val (ψ w t) = Z.ρ (ψ w t) z - z := hz t
      rw [eval, hz', map_sub, a.commutes, hχ]
    · intro h w
      obtain ⟨z, hz⟩ := h w
      refine ⟨a.coeff.symm z, fun t => a.coeff.injective ?_⟩
      change a.coeff ((mapCocycles i c).val (ψ w t)) =
        a.coeff (Z.ρ (ψ w t) (a.coeff.symm z) - a.coeff.symm z)
      have hz' : (mapCocycles j (cocycleEquiv e c)).val (χ w t) = U.ρ (χ w t) z - z := hz t
      rw [← eval, hz', map_sub, a.commutes, hχ, a.coeff.apply_symm_apply]
  exact
    { toFun := fun x => ⟨p x.val, (hp x.val).1 x.property⟩
      invFun := fun y => ⟨p.symm y.val,
        (hp _).2 (by simpa only [p.apply_symm_apply] using y.property)⟩
      left_inv := fun x => Subtype.ext (p.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (p.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add p x.val y.val)
      map_smul' := fun n x => Subtype.ext (map_zsmul p n x.val) }

#print axioms localKernelEquiv

end

end H2CocycleTransport
