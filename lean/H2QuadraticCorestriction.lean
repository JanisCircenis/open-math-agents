import H2QuadraticRestriction
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Corestriction in degree one for an open subgroup of index two. -/
namespace H2QuadraticCorestriction

set_option linter.unusedSectionVars false

open H2KummerCocycle H2QuadraticRestriction
open scoped BigOperators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H)

private def rep (i : Bool) : G := if i then t else 1

private noncomputable def coset (g : G) : Bool := by
  classical
  exact if g ∈ H then false else true

private theorem coset_mul_subgroup (g : G) {h : G} (hh : h ∈ H) :
    coset H (g * h) = coset H g := by
  have he : g * h ∈ H ↔ g ∈ H :=
    ⟨fun hgh => by simpa using H.mul_mem hgh (H.inv_mem hh), fun hg => H.mul_mem hg hh⟩
  simp [coset, he]

private theorem coset_rep (H : Subgroup G) (t : G) (ht : t ∉ H) (i : Bool) : coset H (rep t i) = i := by
  cases i <;> simp [coset, rep, ht]

private noncomputable def act (g : G) (i : Bool) := coset H (g * rep t i)

private noncomputable def factor (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (g : G) (i : Bool) : H :=
  ⟨(rep t (act H t g i))⁻¹ * (g * rep t i), by
    classical
    by_cases h : g * rep t i ∈ H
    · have he : act H t g i = false := by simp only [act, coset, if_pos h]
      simpa [he, rep] using h
    · have h' : t⁻¹ * (g * rep t i) ∈ H :=
        (H.mul_mem_iff_of_index_two hH).2 (iff_of_false (mt H.inv_mem_iff.mp ht) h)
      have he : act H t g i = true := by simp only [act, coset, if_neg h]
      simpa [he, rep] using h'⟩

private theorem rep_factor (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (g : G) (i : Bool) :
    rep t (act H t g i) * (factor H hH t ht g i).val = g * rep t i := by
  simp [factor]

private theorem act_mul (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (g k : G) (i : Bool) :
    act H t (g * k) i = act H t g (act H t k i) := by
  change coset H ((g * k) * rep t i) = coset H (g * rep t (act H t k i))
  rw [mul_assoc, ← rep_factor H hH t ht k i, ← mul_assoc,
    coset_mul_subgroup H _ (factor H hH t ht k i).property]

private theorem factor_mul (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (g k : G) (i : Bool) :
    factor H hH t ht (g * k) i =
      factor H hH t ht g (act H t k i) * factor H hH t ht k i := by
  apply Subtype.ext
  change (rep t (act H t (g * k) i))⁻¹ * ((g * k) * rep t i) =
    ((rep t (act H t g (act H t k i)))⁻¹ * (g * rep t (act H t k i))) *
      (factor H hH t ht k i).val
  rw [act_mul H hH t ht, mul_assoc g, ← rep_factor H hH t ht k i]
  simp only [mul_assoc]

private noncomputable def permutation (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (g : G) : Bool ≃ Bool where
  toFun := act H t g
  invFun := act H t g⁻¹
  left_inv i := by
    rw [← act_mul H hH t ht, inv_mul_cancel]
    simpa [act] using coset_rep H t ht i
  right_inv i := by
    rw [← act_mul H hH t ht, mul_inv_cancel]
    simpa [act] using coset_rep H t ht i

private theorem coset_locallyConstant (hOpen : IsOpen (H : Set G)) :
    IsLocallyConstant (coset H) := by
  classical
  apply IsLocallyConstant.iff_isOpen_fiber.2
  intro b
  cases b
  · convert hOpen using 1
    ext x
    simp [coset]
  · have hc := H.isClosed_of_isOpen hOpen
    convert hc.isOpen_compl using 1
    ext x
    by_cases hx : x ∈ H <;> simp [coset, hx]

private theorem factor_continuous (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (hOpen : IsOpen (H : Set G)) (i : Bool) :
    Continuous (fun g => factor H hH t ht g i) := by
  have hc : IsLocallyConstant (fun g => act H t g i) := by
    exact (coset_locallyConstant H hOpen).comp_continuous (continuous_id.mul continuous_const)
  have hr : Continuous (fun g => rep t (act H t g i)) := (hc.comp (rep t)).continuous
  exact continuous_induced_rng.2 (hr.inv.mul (continuous_id.mul continuous_const))

variable (X : TopRep ℤ G)

private theorem rho_mul_apply (g h : G) (x : X) :
    X.ρ (g * h) x = X.ρ g (X.ρ h x) :=
  DFunLike.congr_fun (map_mul X.ρ g h) x

private noncomputable def term (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (c : Cocycles (TopRep.res H.subtype X)) (g : G) (i : Bool) : X :=
  X.ρ (rep t (act H t g i)) (c.val (factor H hH t ht g i))

private theorem term_continuous (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G))
    (c : Cocycles (TopRep.res H.subtype X)) (i : Bool) :
    Continuous (fun g => term H hH t ht X c g i) := by
  have hc : IsLocallyConstant (fun g => act H t g i) :=
    (coset_locallyConstant H hOpen).comp_continuous (continuous_id.mul continuous_const)
  apply continuous_iff_continuousAt.2
  intro g
  have hp := c.val.continuous.comp (factor_continuous H hH t ht hOpen i)
  letI : Module ℤ X := X.hV2
  have hm : Continuous (fun k : G => X.ρ (rep t (act H t g i))
      (c.val (factor H hH t ht k i))) := (X.ρ (rep t (act H t g i))).2.comp hp
  apply hm.continuousAt.congr
  filter_upwards [hc.eventually_eq g] with k hk
  unfold term
  rw [hk]

private theorem term_mul (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (c : Cocycles (TopRep.res H.subtype X)) (g k : G) (i : Bool) :
    term H hH t ht X c (g * k) i =
      term H hH t ht X c g (act H t k i) + X.ρ g (term H hH t ht X c k i) := by
  unfold term
  rw [act_mul H hH t ht, factor_mul H hH t ht, c.property, map_add]
  congr 1
  change X.ρ (rep t (act H t g (act H t k i)))
    (X.ρ (factor H hH t ht g (act H t k i)).val (c.val (factor H hH t ht k i))) =
      X.ρ g (X.ρ (rep t (act H t k i)) (c.val (factor H hH t ht k i)))
  rw [← rho_mul_apply, rep_factor, rho_mul_apply]

/-- Sum the two translates of a restricted cocycle using a coset transversal. -/
noncomputable def corestrictCocycles (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G)) :
    Cocycles (TopRep.res H.subtype X) →ₗ[ℤ] Cocycles X where
  toFun c := ⟨⟨fun g => ∑ i : Bool, term H hH t ht X c g i,
    continuous_finsetSum _ (fun i _ => term_continuous H hH t ht X hOpen c i)⟩, fun g k => by
      change ∑ i : Bool, term H hH t ht X c (g * k) i =
        (∑ i : Bool, term H hH t ht X c g i) + X.ρ g (∑ i : Bool, term H hH t ht X c k i)
      simp_rw [term_mul H hH t ht, Finset.sum_add_distrib, map_sum]
      congr 1
      exact (permutation H hH t ht k).sum_comp (term H hH t ht X c g)⟩
  map_add' c d := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change ∑ i : Bool, X.ρ (rep t (act H t g i))
        ((c.val + d.val) (factor H hH t ht g i)) =
      (∑ i : Bool, term H hH t ht X c g i) + ∑ i : Bool, term H hH t ht X d g i
    simp only [term, ContinuousMap.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' n c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change ∑ i : Bool, X.ρ (rep t (act H t g i)) (n • c.val (factor H hH t ht g i)) =
      n • ∑ i : Bool, term H hH t ht X c g i
    simp_rw [map_zsmul, Finset.smul_sum, term]

#print axioms corestrictCocycles

private theorem corestrict_coboundary (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G))
    (hX : ContinuousOrbits X) (a : X) :
    corestrictCocycles H hH t ht X hOpen
      (coboundary _ (restrictedOrbits H X hX) a) =
      coboundary X hX (∑ i : Bool, X.ρ (rep t i) a) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  change (∑ i : Bool, term H hH t ht X
    (coboundary _ (restrictedOrbits H X hX) a) g i) =
      X.ρ g (∑ i : Bool, X.ρ (rep t i) a) - ∑ i : Bool, X.ρ (rep t i) a
  have he (i : Bool) : term H hH t ht X
      (coboundary _ (restrictedOrbits H X hX) a) g i =
        X.ρ g (X.ρ (rep t i) a) - X.ρ (rep t (act H t g i)) a := by
    change X.ρ (rep t (act H t g i)) (X.ρ (factor H hH t ht g i).val a - a) = _
    rw [map_sub, ← rho_mul_apply, rep_factor, rho_mul_apply]
  simp_rw [he, Finset.sum_sub_distrib]
  rw [← map_sum]
  exact congrArg (_ - ·) ((permutation H hH t ht g).sum_comp (fun i => X.ρ (rep t i) a))

/-- The cocycle transfer descends to first continuous cohomology. -/
noncomputable def corestrictH1 (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X) :
    H1 (TopRep.res H.subtype X) (restrictedOrbits H X hX) →ₗ[ℤ] H1 X hX :=
  (LinearMap.range (coboundary _ (restrictedOrbits H X hX))).liftQ
    ((classOf X hX).comp (corestrictCocycles H hH t ht X hOpen)) (by
      rintro _ ⟨a, rfl⟩
      change classOf X hX (corestrictCocycles H hH t ht X hOpen
        (coboundary _ (restrictedOrbits H X hX) a)) = 0
      rw [corestrict_coboundary H hH t ht X hOpen hX]
      exact (classOf_eq_zero X hX _).2 ⟨_, rfl⟩)

/-- Corestriction after restriction is multiplication by two on H¹. -/
theorem corestrict_restrict (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H) (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X)
    (x : H1 X hX) :
    corestrictH1 H hH t ht X hOpen hX (restrictH1 H X hX x) = (2 : ℕ) • x := by
  obtain ⟨c, rfl⟩ := (LinearMap.range (coboundary X hX)).mkQ_surjective x
  let c' : Cocycles (TopRep.res H.subtype X) :=
    ⟨⟨fun h => c.val h.val, c.val.continuous.comp continuous_subtype_val⟩,
      fun g k => c.property g.val k.val⟩
  let a := ∑ i : Bool, c.val (rep t i)
  have he : corestrictCocycles H hH t ht X hOpen c' =
      (2 : ℕ) • c + coboundary X hX a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    change (∑ i : Bool, term H hH t ht X c' g i) =
      (2 : ℕ) • c.val g + (X.ρ g a - a)
    have hterm (i : Bool) : term H hH t ht X c' g i =
        c.val g + X.ρ g (c.val (rep t i)) - c.val (rep t (act H t g i)) := by
      have hh := c.property (rep t (act H t g i)) (factor H hH t ht g i).val
      rw [rep_factor, c.property] at hh
      apply (eq_sub_iff_add_eq).2
      change X.ρ (rep t (act H t g i)) (c.val (factor H hH t ht g i).val) +
        c.val (rep t (act H t g i)) = c.val g + X.ρ g (c.val (rep t i))
      exact (add_comm _ _).trans hh.symm
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hperm :
        (∑ i : Bool, c.val (rep t (act H t g i))) = a :=
      (permutation H hH t ht g).sum_comp (fun i => c.val (rep t i))
    have hs : (∑ i : Bool, X.ρ g (c.val (rep t i))) = X.ρ g a :=
      (map_sum (X.ρ g) _ _).symm
    rw [hperm, hs, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
    abel
  change classOf X hX (corestrictCocycles H hH t ht X hOpen c') =
    (2 : ℕ) • classOf X hX c
  rw [he, map_add, map_nsmul, (classOf_eq_zero X hX _).2 ⟨a, rfl⟩, add_zero]

#print axioms corestrict_restrict


/-- Over an element of the index-two subgroup the two terms are the
original and conjugate cocycle values. -/
theorem corestrict_apply_mem (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G))
    (c : Cocycles (TopRep.res H.subtype X)) (g : H) :
    (corestrictCocycles H hH t ht X hOpen c).val g.val =
      c.val g + X.ρ t (c.val ⟨t⁻¹ * g.val * t,
        by simpa only [inv_inv] using (H.normal_of_index_eq_two hH).conj_mem g.val g.property t⁻¹⟩) := by
  have ha : act H t g.val false = false := by simp [act, rep, coset, g.property]
  have hgt : g.val * t ∉ H := fun h =>
    ht (((H.mul_mem_iff_of_index_two hH).1 h).1 g.property)
  have hb : act H t g.val true = true := by simp [act, rep, coset, hgt]
  change (∑ i : Bool, term H hH t ht X c g.val i) = _
  rw [Fintype.sum_bool]
  simp [term, factor, rep, ha, hb, mul_assoc, add_comm]

/-- Over the other coset, the cocycle values are taken at the two
products that land in the subgroup. -/
theorem corestrict_apply_notMem (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (X : TopRep ℤ G) (hOpen : IsOpen (H : Set G))
    (c : Cocycles (TopRep.res H.subtype X)) (g : G) (hg : g ∉ H)
    (hl : t⁻¹ * g ∈ H) (hr : g * t ∈ H) :
    (corestrictCocycles H hH t ht X hOpen c).val g =
      X.ρ t (c.val ⟨t⁻¹ * g, hl⟩) + c.val ⟨g * t, hr⟩ := by
  have ha : act H t g false = true := by simp [act, rep, coset, hg]
  have hb : act H t g true = false := by simp [act, rep, coset, hr]
  have hlf : factor H hH t ht g false = ⟨t⁻¹ * g, hl⟩ := by
    apply Subtype.ext
    change (rep t (act H t g false))⁻¹ * (g * rep t false) = t⁻¹ * g
    simp [ha, rep]
  have hrf : factor H hH t ht g true = ⟨g * t, hr⟩ := by
    apply Subtype.ext
    change (rep t (act H t g true))⁻¹ * (g * rep t true) = g * t
    simp [hb, rep]
  change (∑ i : Bool, term H hH t ht X c g i) = _
  rw [Fintype.sum_bool]
  unfold term
  rw [ha, hb, hlf, hrf]
  simp [rep, add_comm]

/-- A change of quadratic coset representative changes the transfer cocycle
by a coboundary. -/
theorem corestrict_change_rep (H : Subgroup G) (hH : H.index = 2) (t s : G)
    (ht : t ∉ H) (hs : s ∉ H) (X : TopRep ℤ G)
    (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X)
    (c : Cocycles (TopRep.res H.subtype X)) :
    ∃ a : X, corestrictCocycles H hH s hs X hOpen c =
      corestrictCocycles H hH t ht X hOpen c + coboundary X hX a := by
  let u (i : Bool) : H := ⟨(rep t i)⁻¹ * rep s i, by
    cases i
    · simp [rep]
    · simpa [rep] using
        (H.mul_mem_iff_of_index_two hH).2 (iff_of_false (mt H.inv_mem_iff.mp ht) hs)⟩
  have hrep (i : Bool) : rep s i = rep t i * (u i).val := by simp [u]
  have hact (g : G) (i : Bool) : act H s g i = act H t g i := by
    change coset H (g * rep s i) = coset H (g * rep t i)
    rw [hrep, ← mul_assoc, coset_mul_subgroup H _ (u i).property]
  let a := ∑ i : Bool, X.ρ (rep t i) (c.val (u i))
  refine ⟨a, Subtype.ext (ContinuousMap.ext fun g => ?_)⟩
  change (∑ i : Bool, term H hH s hs X c g i) =
    (∑ i : Bool, term H hH t ht X c g i) + (X.ρ g a - a)
  have hterm (i : Bool) :
      term H hH s hs X c g i = term H hH t ht X c g i +
        X.ρ g (X.ρ (rep t i) (c.val (u i))) -
        X.ρ (rep t (act H t g i)) (c.val (u (act H t g i))) := by
    let j := act H t g i
    have hfac : u j * factor H hH s hs g i = factor H hH t ht g i * u i := by
      apply Subtype.ext
      change (u j).val * ((rep s (act H s g i))⁻¹ * (g * rep s i)) =
        ((rep t j)⁻¹ * (g * rep t i)) * (u i).val
      rw [hact, hrep j, hrep i, mul_inv_rev]
      simp only [mul_assoc, ← mul_assoc (u j).val, mul_inv_cancel, one_mul]
    have hc := congrArg c.val hfac
    rw [c.property, c.property] at hc
    have hh := congrArg (fun x : X => X.ρ (rep t j) x) hc
    change X.ρ (rep t j) (c.val (u j) +
      X.ρ (u j).val (c.val (factor H hH s hs g i))) =
      X.ρ (rep t j) (c.val (factor H hH t ht g i) +
        X.ρ (factor H hH t ht g i).val (c.val (u i))) at hh
    rw [map_add, map_add, ← rho_mul_apply, ← rho_mul_apply, ← hrep j,
      rep_factor H hH t ht, rho_mul_apply] at hh
    change X.ρ (rep s (act H s g i)) (c.val (factor H hH s hs g i)) = _
    rw [hact]
    apply eq_sub_of_add_eq
    change X.ρ (rep s j) (c.val (factor H hH s hs g i)) +
        X.ρ (rep t j) (c.val (u j)) =
      X.ρ (rep t j) (c.val (factor H hH t ht g i)) + X.ρ g (X.ρ (rep t i) (c.val (u i)))
    exact (add_comm _ _).trans hh
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hp :
      (∑ i : Bool, X.ρ (rep t (act H t g i)) (c.val (u (act H t g i)))) = a :=
    (permutation H hH t ht g).sum_comp (fun i => X.ρ (rep t i) (c.val (u i)))
  have hh : (∑ i : Bool, X.ρ g (X.ρ (rep t i) (c.val (u i)))) = X.ρ g a :=
    (map_sum (X.ρ g) _ _).symm
  rw [hp, hh]
  abel

#print axioms corestrict_apply_mem
#print axioms corestrict_apply_notMem
#print axioms corestrict_change_rep

end H2QuadraticCorestriction



