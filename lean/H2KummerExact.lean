import H2KummerCocycle
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Isomorphisms

/-! Exactness for the inclusion of primary torsion in continuous first cohomology. -/
namespace H2KummerExact

open CategoryTheory H2KummerCocycle

variable {G : Type*} [Group G] [TopologicalSpace G]
  {X Y : TopRep ℤ G} (f : X ⟶ Y)
  (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)

/-- A cocycle lifts through an embedded submodule exactly when its values lift. -/
theorem mem_range_mapCocycles (hf : Topology.IsEmbedding f.hom) (c : Cocycles Y) :
    c ∈ LinearMap.range (mapCocycles f) ↔ ∀ g, c.val g ∈ Set.range f.hom := by
  constructor
  · rintro ⟨b, rfl⟩ g
    exact ⟨b.val g, rfl⟩
  · intro hc
    choose b hb using hc
    have hbcont : Continuous b := by
      apply hf.continuous_iff.mpr
      convert c.val.continuous using 1
      exact funext hb
    let d : Cocycles X := ⟨⟨b, hbcont⟩, fun g h => by
      apply hf.injective
      change f.hom (b (g * h)) = f.hom (b g + X.ρ g (b h))
      rw [hb, map_add, TopRep.hom_comm_apply, hb, hb]
      exact c.property g h⟩
    exact ⟨d, Subtype.ext (ContinuousMap.ext hb)⟩

/-- Geometric points fixed modulo the included coefficients. -/
def Preimage :=
  (LinearMap.range (mapCocycles f)).comap (coboundary Y hY)

/-- The connecting map sends a point fixed modulo the torsion to its
coboundary, with values in the torsion representation. -/
noncomputable def connecting (hf : Function.Injective f.hom) :
    Preimage f hY →ₗ[ℤ] H1 X hX := by
  have hm : Function.Injective (mapCocycles f) := by
    intro a b hab
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    exact hf (congrArg (fun c : Cocycles Y => c.val g) hab)
  let d := (coboundary Y hY).domRestrict (Preimage f hY)
  exact (classOf X hX).comp
    ((LinearEquiv.ofInjective (mapCocycles f) hm).symm.toLinearMap.comp
      (d.codRestrict _ fun x => x.property))

theorem connecting_class_of (hf : Function.Injective f.hom) (a : Preimage f hY)
    (b : Cocycles X) (hb : mapCocycles f b = coboundary Y hY a.val) :
    connecting f hX hY hf a = classOf X hX b := by
  let e := LinearEquiv.ofInjective (mapCocycles f) (by
    intro u v huv
    exact Subtype.ext (ContinuousMap.ext fun g =>
      hf (congrArg (fun c : Cocycles Y => c.val g) huv)))
  change classOf X hX (e.symm ⟨coboundary Y hY a.val, a.property⟩) = classOf X hX b
  have he : e.symm ⟨coboundary Y hY a.val, a.property⟩ = b := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hb.symm
  rw [he]

theorem range_connecting_eq_ker (hf : Function.Injective f.hom) :
    LinearMap.range (connecting f hX hY hf) = LinearMap.ker (mapH1 f hX hY) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := a.property
    rw [connecting_class_of f hX hY hf a b hb, LinearMap.mem_ker, mapH1_classOf, hb]
    exact (classOf_eq_zero Y hY _).2 ⟨a.val, rfl⟩
  · intro hx
    obtain ⟨b, rfl⟩ := (LinearMap.range (coboundary X hX)).mkQ_surjective x
    have hz := LinearMap.mem_ker.mp hx
    rw [mapH1_classOf] at hz
    obtain ⟨a, ha⟩ := (classOf_eq_zero Y hY _).1 hz
    exact ⟨⟨a, ⟨b, ha.symm⟩⟩, connecting_class_of f hX hY hf _ b ha.symm⟩

/-- Dividing the coboundary witness lifts any primary class to torsion-valued cohomology. -/
theorem primary_le_range_mapH1 (hf : Topology.IsEmbedding f.hom) (p : ℕ)
    (hT : ∀ y : Y, y ∈ Set.range f.hom ↔ y ∈ AddCommGroup.primaryComponent Y p)
    (hdiv : ∀ n : ℕ, Function.Surjective fun a : Y => p ^ n • a) :
    (AddCommGroup.primaryComponent (H1 Y hY) p).toIntSubmodule ≤
      LinearMap.range (mapH1 f hX hY) := by
  intro x hx
  obtain ⟨b, rfl⟩ := (LinearMap.range (coboundary Y hY)).mkQ_surjective x
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp hx
  change p ^ n • classOf Y hY b = 0 at hn
  rw [← map_nsmul] at hn
  obtain ⟨a, ha⟩ := (classOf_eq_zero Y hY _).1 hn
  obtain ⟨v, hv⟩ := hdiv n a
  change p ^ n • v = a at hv
  let d := b - coboundary Y hY v
  have hd : p ^ n • d = 0 := by
    change p ^ n • (b - coboundary Y hY v) = 0
    rw [nsmul_sub, ← map_nsmul, hv, ha, sub_self]
  have hdt (g : G) : d.val g ∈ Set.range f.hom :=
    (hT _).2 ⟨n, congrArg (fun c : Cocycles Y => c.val g) hd⟩
  obtain ⟨c, hc⟩ := (mem_range_mapCocycles f hf d).2 hdt
  refine ⟨classOf X hX c, ?_⟩
  rw [mapH1_classOf, hc]
  change classOf Y hY (b - coboundary Y hY v) = classOf Y hY b
  rw [map_sub, (classOf_eq_zero Y hY _).2 ⟨v, rfl⟩, sub_zero]

/-- Compactness bounds the orders of the values of any continuous torsion-valued cocycle. -/
theorem range_mapH1_le_primary [CompactSpace G] [DiscreteTopology X] (p : ℕ)
    (hT : ∀ a : X, ∃ n : ℕ, p ^ n • a = 0) :
    LinearMap.range (mapH1 f hX hY) ≤
      (AddCommGroup.primaryComponent (H1 Y hY) p).toIntSubmodule := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := (LinearMap.range (coboundary X hX)).mkQ_surjective x
  choose exponent hexp using hT
  have hs := (isCompact_range c.val.continuous).finite_of_discrete
  obtain ⟨n, hn⟩ := (hs.image exponent).bddAbove
  have hzero : p ^ n • c = 0 := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change p ^ n • c.val g = 0
    have hg : exponent (c.val g) ≤ n := hn ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    rw [hk, pow_add, mul_comm, mul_smul, hexp, nsmul_zero]
  change ∃ n : ℕ, p ^ n • mapH1 f hX hY (classOf X hX c) = 0
  exact ⟨n, by rw [← map_nsmul, ← map_nsmul, hzero, map_zero, map_zero]⟩

#print axioms range_connecting_eq_ker
#print axioms primary_le_range_mapH1
#print axioms range_mapH1_le_primary

theorem connecting_eq_zero_iff (hf : Function.Injective f.hom) (a : Preimage f hY) :
    connecting f hX hY hf a = 0 ↔
      ∃ t : X, ∀ g : G, Y.ρ g (a.val - f.hom t) = a.val - f.hom t := by
  obtain ⟨b, hb⟩ := a.property
  rw [connecting_class_of f hX hY hf a b hb, classOf_eq_zero]
  have hbg (g : G) : f.hom (b.val g) = Y.ρ g a.val - a.val :=
    congrArg (fun c : Cocycles Y => c.val g) hb
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun g => sub_eq_zero.mp ?_⟩
    have hg := congrArg (fun c : Cocycles Y => c.val g) hb
    change f.hom (X.ρ g t - t) = Y.ρ g a.val - a.val at hg
    rw [map_sub] at hg
    have hgt := TopRep.hom_comm_apply f g t
    rw [hgt] at hg
    rw [map_sub]
    calc
      Y.ρ g a.val - Y.ρ g (f.hom t) - (a.val - f.hom t) =
          (Y.ρ g a.val - a.val) - (Y.ρ g (f.hom t) - f.hom t) := by abel
      _ = 0 := sub_eq_zero.mpr hg.symm
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext (ContinuousMap.ext fun g => hf ?_)⟩
    change f.hom (X.ρ g t - t) = f.hom (b.val g)
    rw [map_sub, TopRep.hom_comm_apply, hbg]
    apply sub_eq_zero.mp
    calc
      Y.ρ g (f.hom t) - f.hom t - (Y.ρ g a.val - a.val) =
          (a.val - f.hom t) - (Y.ρ g a.val - Y.ρ g (f.hom t)) := by abel
      _ = 0 := by rw [← map_sub, ht g, sub_self]

/-- Divide the points fixed modulo torsion by the points whose connecting class is zero. -/
noncomputable def injectiveConnecting (hf : Function.Injective f.hom) :
    (Preimage f hY ⧸ LinearMap.ker (connecting f hX hY hf)) →ₗ[ℤ] H1 X hX :=
  (LinearMap.range (connecting f hX hY hf)).subtype.comp
    (connecting f hX hY hf).quotKerEquivRange.toLinearMap

theorem injectiveConnecting_injective (hf : Function.Injective f.hom) :
    Function.Injective (injectiveConnecting f hX hY hf) :=
  Subtype.val_injective.comp (connecting f hX hY hf).quotKerEquivRange.injective

theorem range_injectiveConnecting (hf : Function.Injective f.hom) :
    LinearMap.range (injectiveConnecting f hX hY hf) = LinearMap.ker (mapH1 f hX hY) := by
  unfold injectiveConnecting
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (connecting f hX hY hf).quotKerEquivRange.surjective)]
  rw [Submodule.range_subtype, range_connecting_eq_ker]

#print axioms connecting_eq_zero_iff
#print axioms injectiveConnecting_injective
#print axioms range_injectiveConnecting

end H2KummerExact

