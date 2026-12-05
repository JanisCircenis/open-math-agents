import H2TwistCorank

/-! The minus eigenspace can also be compared on the 2-adic duals. -/
namespace H2TwistCorank

open H2DualKummerAlgebra

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]
  (rm : B →ₗ[ℤ] C) (cm : C →ₗ[ℤ] B) (σ : C →ₗ[ℤ] C)

/-- Pullback of characters along the deck map. -/
abbrev dualDeck := pullback (R := ℤ_[2]) (T := Coeff 2) σ

/-- On the 2-adic duals, the twist is isogenous to the minus eigenspace
by maps whose two composites are multiplication by two. -/
theorem dual_minus_isogeny (hcm : ∀ b, cm (rm b) = (2 : ℕ) • b)
    (hm : ∀ x, rm (cm x) = x - σ x) :
    ∃ (r : Dual B →ₗ[ℤ_[2]] LinearMap.ker (dualDeck σ + LinearMap.id))
      (c : LinearMap.ker (dualDeck σ + LinearMap.id) →ₗ[ℤ_[2]] Dual B),
      (∀ b, c (r b) = (2 : ℕ) • b) ∧ (∀ x, r (c x) = (2 : ℕ) • x) := by
  let r := pullback (R := ℤ_[2]) (T := Coeff 2) cm
  let c := pullback (R := ℤ_[2]) (T := Coeff 2) rm
  let τ := dualDeck σ
  have hc (b : Dual B) : c (r b) = (2 : ℕ) • b := by
    apply LinearMap.ext
    intro x
    change b (cm (rm x)) = (2 : ℕ) • b x
    rw [hcm, map_nsmul]
  have hr (b : Dual C) : r (c b) = b - τ b := by
    apply LinearMap.ext
    intro x
    change b (rm (cm x)) = b x - b (σ x)
    rw [hm, map_sub]
  have hτ (b : Dual B) : τ (r b) = -r b := by
    have h := hr (r b)
    rw [hc, map_nsmul, two_nsmul, sub_eq_add_neg] at h
    simpa only [neg_neg] using congrArg Neg.neg (add_left_cancel h).symm
  refine ⟨r.codRestrict _ (fun b => by
      change τ (r b) + r b = 0
      rw [hτ, neg_add_cancel]), c.domRestrict _, hc, fun x => Subtype.ext ?_⟩
  have hx : τ x.val = -x.val := eq_neg_of_add_eq_zero_left x.property
  change r (c x.val) = (2 : ℕ) • x.val
  rw [hr, hx, sub_neg_eq_add, two_nsmul]

#print axioms dual_minus_isogeny

end

end H2TwistCorank
