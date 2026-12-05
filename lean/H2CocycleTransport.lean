import H2KummerComparison

/-! Transport continuous crossed homomorphisms through a change of Galois
group and a compatible change of coefficient module. -/
namespace H2CocycleTransport

open H2KummerCocycle

noncomputable section

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
  {X : TopRep ℤ G} {Y : TopRep ℤ D}

/-- An equivariant change of coefficient and group models. -/
structure Change (X : TopRep ℤ G) (Y : TopRep ℤ D) where
  group : G ≃* D
  group_cont : Continuous group
  group_symm_cont : Continuous group.symm
  coeff : X ≃ₗ[ℤ] Y
  coeff_cont : Continuous coeff
  coeff_symm_cont : Continuous coeff.symm
  commutes : ∀ g : G, ∀ x : X, coeff (X.ρ g x) = Y.ρ (group g) (coeff x)

variable (e : Change X Y)

def Change.symm : Change Y X where
  group := e.group.symm
  group_cont := e.group_symm_cont
  group_symm_cont := e.group_cont
  coeff := e.coeff.symm
  coeff_cont := e.coeff_symm_cont
  coeff_symm_cont := e.coeff_cont
  commutes := by
    intro g x
    apply e.coeff.injective
    rw [e.coeff.apply_symm_apply, e.commutes, e.group.apply_symm_apply, e.coeff.apply_symm_apply]

def cocycleMap : Cocycles X →ₗ[ℤ] Cocycles Y where
  toFun c := ⟨⟨fun g => e.coeff (c.val (e.group.symm g)),
    e.coeff_cont.comp (c.val.continuous.comp e.group_symm_cont)⟩, fun g h => by
      change e.coeff (c.val (e.group.symm (g * h))) =
        e.coeff (c.val (e.group.symm g)) + Y.ρ g (e.coeff (c.val (e.group.symm h)))
      rw [map_mul, c.property, map_add, e.commutes, e.group.apply_symm_apply]⟩
  map_add' c d := Subtype.ext (ContinuousMap.ext fun _ => map_add e.coeff _ _)
  map_smul' n c := Subtype.ext (ContinuousMap.ext fun _ => map_zsmul e.coeff n _)

/-- Equivalence of the continuous cocycle spaces. -/
def cocycleEquiv : Cocycles X ≃ₗ[ℤ] Cocycles Y :=
  { cocycleMap e with
    invFun := cocycleMap e.symm
    left_inv c := Subtype.ext (ContinuousMap.ext fun g => by
      change e.coeff.symm (e.coeff (c.val (e.group.symm (e.group g)))) = c.val g
      rw [e.coeff.symm_apply_apply, e.group.symm_apply_apply])
    right_inv c := Subtype.ext (ContinuousMap.ext fun g => by
      change e.coeff (e.coeff.symm (c.val (e.group (e.group.symm g)))) = c.val g
      rw [e.coeff.apply_symm_apply, e.group.apply_symm_apply]) }

theorem cocycleEquiv_coboundary (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) (a : X) :
    cocycleEquiv e (coboundary X hX a) = coboundary Y hY (e.coeff a) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  change e.coeff (X.ρ (e.group.symm g) a - a) = Y.ρ g (e.coeff a) - e.coeff a
  rw [map_sub, e.commutes, e.group.apply_symm_apply]

theorem map_coboundary_range (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) :
    (LinearMap.range (coboundary X hX)).map (cocycleEquiv e).toLinearMap =
      LinearMap.range (coboundary Y hY) := by
  rw [← LinearMap.range_comp]
  ext c
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.coeff x, (cocycleEquiv_coboundary e hX hY x).symm.trans hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.coeff.symm y, ?_⟩
    change cocycleEquiv e (coboundary X hX (e.coeff.symm y)) = c
    rw [cocycleEquiv_coboundary, e.coeff.apply_symm_apply]
    exact hy

/-- Transport cohomology classes along the change of model. -/
def h1Equiv (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) :
    H1 X hX ≃ₗ[ℤ] H1 Y hY :=
  Submodule.Quotient.equiv _ _ (cocycleEquiv e) (map_coboundary_range e hX hY)

#print axioms h1Equiv

end

end H2CocycleTransport
