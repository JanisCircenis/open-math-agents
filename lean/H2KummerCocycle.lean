import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.GroupTheory.Torsion

/-! Continuous crossed homomorphisms and their coboundaries. -/
namespace H2KummerCocycle

open TopRep ContRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The cocycle equation uses the convention `c(gh) = c(g) + g c(h)`. -/
def Cocycles (X : TopRep ℤ G) : Submodule ℤ C(G, X) where
  carrier := {c | ∀ g h, c (g * h) = c g + X.ρ g (c h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro x y hx hy g h
    change x (g * h) + y (g * h) = x g + y g + X.ρ g (x h + y h)
    rw [hx g h, hy g h, map_add]
    abel
  smul_mem' := by
    intro n x hx g h
    change n • x (g * h) = n • x g + X.ρ g (n • x h)
    rw [hx g h, smul_add, map_zsmul]

variable (X : TopRep ℤ G)

abbrev ContinuousOrbits := ∀ a : X, Continuous fun g => X.ρ g a

/-- The coboundary represented by a point of the coefficient module. -/
def coboundary (hX : ContinuousOrbits X) : X →ₗ[ℤ] Cocycles X where
  toFun a := ⟨⟨fun g => X.ρ g a - a, (hX a).sub continuous_const⟩, fun g h => by
    change X.ρ (g * h) a - a = X.ρ g a - a + X.ρ g (X.ρ h a - a)
    rw [map_mul]
    change X.ρ g (X.ρ h a) - a = _
    rw [map_sub]
    abel⟩
  map_add' a b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change X.ρ g (a + b) - (a + b) = (X.ρ g a - a) + (X.ρ g b - b)
    rw [map_add]
    abel
  map_smul' n a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change X.ρ g (n • a) - n • a = n • (X.ρ g a - a)
    rw [map_zsmul, smul_sub]

abbrev H1 (hX : ContinuousOrbits X) := Cocycles X ⧸ LinearMap.range (coboundary X hX)

abbrev classOf (hX : ContinuousOrbits X) :
    Cocycles X →ₗ[ℤ] H1 X hX :=
  (LinearMap.range (coboundary X hX)).mkQ

theorem classOf_eq_zero (hX : ContinuousOrbits X) (c : Cocycles X) :
    classOf X hX c = 0 ↔ ∃ a : X, coboundary X hX a = c := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

variable {X}
variable {Y : TopRep ℤ G}

/-- Push forward a continuous cocycle under an equivariant map. -/
def mapCocycles (f : X ⟶ Y) : Cocycles X →ₗ[ℤ] Cocycles Y where
  toFun c := by
    letI : Module ℤ X := X.hV2
    letI : Module ℤ Y := Y.hV2
    have hc : Continuous (fun x : X => f.hom x) := f.hom.toContinuousLinearMap.2
    refine ⟨⟨fun g => f.hom (c.val g), hc.comp c.val.continuous⟩, fun g h => ?_⟩
    change f.hom (c.val (g * h)) = f.hom (c.val g) + Y.ρ g (f.hom (c.val h))
    rw [c.property g h, map_add]
    exact congrArg (f.hom (c.val g) + ·) (TopRep.hom_comm_apply f g (c.val h))
  map_add' c d := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    exact map_add f.hom (c.val g) (d.val g)
  map_smul' n c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    exact map_zsmul f.hom n (c.val g)

theorem mapCocycles_coboundary (f : X ⟶ Y)
    (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) (a : X) :
    mapCocycles f (coboundary X hX a) = coboundary Y hY (f.hom a) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  change f.hom (X.ρ g a - a) = Y.ρ g (f.hom a) - f.hom a
  rw [map_sub]
  exact congrArg (· - f.hom a) (TopRep.hom_comm_apply f g a)

/-- The induced map of first continuous cohomology in the cocycle model. -/
def mapH1 (f : X ⟶ Y) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y) :
    H1 X hX →ₗ[ℤ] H1 Y hY :=
  (LinearMap.range (coboundary X hX)).liftQ
    ((classOf Y hY).comp (mapCocycles f)) (by
      rintro _ ⟨a, rfl⟩
      change classOf Y hY (mapCocycles f (coboundary X hX a)) = 0
      rw [mapCocycles_coboundary f hX hY]
      exact (classOf_eq_zero Y hY _).2 ⟨_, rfl⟩)

theorem mapH1_classOf (f : X ⟶ Y) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)
    (c : Cocycles X) : mapH1 f hX hY (classOf X hX c) = classOf Y hY (mapCocycles f c) := rfl

#print axioms mapH1

end H2KummerCocycle

