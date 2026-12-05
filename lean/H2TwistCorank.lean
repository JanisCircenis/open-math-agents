import H2QuadraticNorm
import H2DualKummerAlgebra

/-! The two quadratic norm identities imply the corank sum. -/
namespace H2TwistCorank

open H2DualKummerAlgebra

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

universe u

abbrev Dual (A : Type*) [AddCommGroup A] := A →ₗ[ℤ] Coeff 2

private theorem rank_le_of_comp_nsmul {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[2] A] [Module ℤ_[2] B]
    (f : A →ₗ[ℤ_[2]] B) (g : B →ₗ[ℤ_[2]] A)
    (n : ℕ) (hn : n ≠ 0) (h : ∀ a, g (f a) = n • a) :
    Module.rank ℤ_[2] A ≤ Module.rank ℤ_[2] B := by
  have ht : LinearMap.ker f ≤ Submodule.torsion ℤ_[2] A := by
    intro a ha
    apply (Submodule.mem_torsion_iff a).2
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)⟩, ?_⟩
    change (n : ℤ_[2]) • a = 0
    rw [Nat.cast_smul_eq_nsmul, ← h, LinearMap.mem_ker.mp ha, map_zero]
  have hr := (rank_quotient_eq_of_le_torsion ht).symm.trans f.quotKerEquivRange.rank_eq
  rw [hr]
  exact Submodule.rank_le _

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (rp : A →ₗ[ℤ] C) (cp : C →ₗ[ℤ] A) (rm : B →ₗ[ℤ] C) (cm : C →ₗ[ℤ] B)
  (σ : C →ₗ[ℤ] C)

private theorem norm_cross_terms
    (hcp : ∀ a, cp (rp a) = (2 : ℕ) • a) (hcm : ∀ b, cm (rm b) = (2 : ℕ) • b)
    (hp : ∀ x, rp (cp x) = x + σ x) (hm : ∀ x, rm (cm x) = x - σ x) :
    (∀ b, (2 : ℕ) • cp (rm b) = 0) ∧ (∀ a, (2 : ℕ) • cm (rp a) = 0) := by
  have hσp (a : A) : σ (rp a) = rp a := by
    have h := hp (rp a)
    rw [hcp, map_nsmul, two_nsmul] at h
    exact (add_left_cancel h).symm
  have hσm (b : B) : σ (rm b) = -rm b := by
    have h := hm (rm b)
    rw [hcm, map_nsmul, two_nsmul, sub_eq_add_neg] at h
    simpa only [neg_neg] using congrArg Neg.neg (add_left_cancel h).symm
  have hcpσ (x : C) : cp (σ x) = cp x := by
    have h := congrArg cp (hp x)
    rw [hcp, map_add, two_nsmul] at h
    exact (add_left_cancel h).symm
  have hcmσ (x : C) : cm (σ x) = -cm x := by
    have h := congrArg cm (hm x)
    rw [hcm, map_sub, two_nsmul, sub_eq_add_neg] at h
    simpa only [neg_neg] using congrArg Neg.neg (add_left_cancel h).symm
  constructor
  · intro b
    have h := hcpσ (rm b)
    rw [hσm, map_neg] at h
    rw [two_nsmul]
    exact (congrArg (· + cp (rm b)) h.symm).trans (neg_add_cancel _)
  · intro a
    have h := hcmσ (rp a)
    rw [hσp] at h
    rw [two_nsmul]
    exact (congrArg (· + cm (rp a)) h).trans (neg_add_cancel _)

/-- Restriction to the minus part is an isogeny, with inverse up to two
given by the twist's corestriction. -/
theorem minus_isogeny
    (hcm : ∀ b, cm (rm b) = (2 : ℕ) • b)
    (hm : ∀ x, rm (cm x) = x - σ x) :
    ∃ (r : B →ₗ[ℤ] LinearMap.ker (σ + LinearMap.id))
      (c : LinearMap.ker (σ + LinearMap.id) →ₗ[ℤ] B),
      (∀ b, c (r b) = (2 : ℕ) • b) ∧ (∀ x, r (c x) = (2 : ℕ) • x) := by
  have hσm (b : B) : σ (rm b) = -rm b := by
    have h := hm (rm b)
    rw [hcm, map_nsmul, two_nsmul, sub_eq_add_neg] at h
    simpa only [neg_neg] using congrArg Neg.neg (add_left_cancel h).symm
  refine ⟨rm.codRestrict _ (fun b => by
    change σ (rm b) + rm b = 0
    rw [hσm, neg_add_cancel]), cm.domRestrict _, hcm, fun x => Subtype.ext ?_⟩
  have hx : σ x.val = -x.val := eq_neg_of_add_eq_zero_left x.property
  change rm (cm x.val) = (2 : ℕ) • x.val
  rw [hm, hx, sub_neg_eq_add, two_nsmul]

/-- The arithmetic corank equality from ordinary and twist restriction and
transfer with the two signs of the same involution. -/
theorem rank_sum
    (hcp : ∀ a, cp (rp a) = (2 : ℕ) • a) (hcm : ∀ b, cm (rm b) = (2 : ℕ) • b)
    (hp : ∀ x, rp (cp x) = x + σ x) (hm : ∀ x, rm (cm x) = x - σ x) :
    Module.rank ℤ_[2] (Dual C) =
      Module.rank ℤ_[2] (Dual A) + Module.rank ℤ_[2] (Dual B) := by
  obtain ⟨hx, hy⟩ := norm_cross_terms rp cp rm cm σ hcp hcm hp hm
  let R : A × B →ₗ[ℤ] C := rp.coprod rm
  let S : C →ₗ[ℤ] A × B := (2 : ℕ) • (cp.prod cm)
  have hrs (x : C) : R (S x) = (4 : ℕ) • x := by
    change rp ((2 : ℕ) • cp x) + rm ((2 : ℕ) • cm x) = _
    rw [map_nsmul, map_nsmul, hp, hm]
    abel
  have hsr (x : A × B) : S (R x) = (4 : ℕ) • x := by
    apply Prod.ext
    · change (2 : ℕ) • cp (rp x.1 + rm x.2) = (4 : ℕ) • x.1
      rw [map_add, nsmul_add, hcp, hx, add_zero, smul_smul]
      rfl
    · change (2 : ℕ) • cm (rp x.1 + rm x.2) = (4 : ℕ) • x.2
      rw [map_add, nsmul_add, hcm, hy, zero_add, smul_smul]
      rfl
  let e : Dual (A × B) ≃ₗ[ℤ_[2]] (Dual A × Dual B) :=
    { toFun := fun f => (f.comp (LinearMap.inl ℤ A B), f.comp (LinearMap.inr ℤ A B))
      invFun := fun f => f.1.coprod f.2
      left_inv := fun f => by
        apply LinearMap.ext
        intro x
        change f (x.1, 0) + f (0, x.2) = f x
        rw [← map_add]
        congr 1 <;> simp
      right_inv := fun f => by
        rcases f with ⟨a, b⟩
        ext x <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := e.toLinearMap.comp (pullback (T := Coeff 2) R)
  let g := (pullback (T := Coeff 2) S).comp e.symm.toLinearMap
  have hf (a : Dual C) : g (f a) = (4 : ℕ) • a := by
    change pullback (R := ℤ_[2]) S (e.symm (e (pullback (R := ℤ_[2]) R a))) = _
    rw [e.symm_apply_apply]
    ext x
    change a (R (S x)) = (4 : ℕ) • a x
    rw [hrs, map_nsmul]
  have hg (b : Dual A × Dual B) : f (g b) = (4 : ℕ) • b := by
    apply e.symm.injective
    change e.symm (e (pullback (R := ℤ_[2]) R (pullback (R := ℤ_[2]) S (e.symm b)))) = _
    rw [e.symm_apply_apply, map_nsmul]
    apply LinearMap.ext
    intro x
    change e.symm b (S (R x)) = (4 : ℕ) • e.symm b x
    rw [hsr, map_nsmul]
  have hr := le_antisymm (rank_le_of_comp_nsmul f g 4 (by decide) hf)
    (rank_le_of_comp_nsmul g f 4 (by decide) hg)
  let p := LinearMap.fst ℤ_[2] (Dual A) (Dual B)
  have hp' : Function.Surjective p := fun a => ⟨(a, 0), rfl⟩
  have hk : Module.rank ℤ_[2] (LinearMap.ker p) = Module.rank ℤ_[2] (Dual B) := by
    change Module.rank ℤ_[2] (LinearMap.ker (LinearMap.fst ℤ_[2] (Dual A) (Dual B))) = _
    rw [LinearMap.ker_fst,
      rank_range_of_injective _ (LinearMap.inr_injective (R := ℤ_[2]) (M := Dual A) (M₂ := Dual B))]
  have hh := rank_quotient_add_rank_of_isDomain (LinearMap.ker p)
  rw [(p.quotKerEquivOfSurjective hp').rank_eq, hk] at hh
  exact hr.trans hh.symm


/-- The natural-number corank sum follows when the rational duals have finite rank. -/
theorem corank_sum [Module.Finite ℤ_[2] (Dual A)] [Module.Finite ℤ_[2] (Dual B)]
    (hcp : ∀ a, cp (rp a) = (2 : ℕ) • a) (hcm : ∀ b, cm (rm b) = (2 : ℕ) • b)
    (hp : ∀ x, rp (cp x) = x + σ x) (hm : ∀ x, rm (cm x) = x - σ x) :
    Module.finrank ℤ_[2] (Dual C) =
      Module.finrank ℤ_[2] (Dual A) + Module.finrank ℤ_[2] (Dual B) := by
  change Cardinal.toNat (Module.rank ℤ_[2] (Dual C)) = _
  rw [rank_sum rp cp rm cm σ hcp hcm hp hm]
  exact Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)

#print axioms rank_sum

#print axioms minus_isogeny
#print axioms corank_sum

end

end H2TwistCorank
