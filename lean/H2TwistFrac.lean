import H2TwistDual

/-! A two-isogeny becomes a linear equivalence over the 2-adic field. -/
namespace H2TwistCorank

open scoped TensorProduct

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Scalar extension inverts the two composites of a two-isogeny. -/
def tensorEquivOfTwo {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    [Module ℤ_[2] P] [Module ℤ_[2] Q] (f : P →ₗ[ℤ_[2]] Q) (g : Q →ₗ[ℤ_[2]] P)
    (hf : ∀ x, g (f x) = (2 : ℕ) • x) (hg : ∀ y, f (g y) = (2 : ℕ) • y) :
    (ℚ_[2] ⊗[ℤ_[2]] P) ≃ₗ[ℚ_[2]] (ℚ_[2] ⊗[ℤ_[2]] Q) := by
  let f' := f.baseChange ℚ_[2]
  let g' := (2 : ℚ_[2])⁻¹ • g.baseChange ℚ_[2]
  have hF : g'.comp f' = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change (2 : ℚ_[2])⁻¹ • (g.baseChange ℚ_[2] (f.baseChange ℚ_[2] (a ⊗ₜ x))) = a ⊗ₜ x
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hf, two_nsmul,
      TensorProduct.tmul_add, ← two_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2], smul_smul]
    norm_num
  have hG : f'.comp g' = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a y
    change f.baseChange ℚ_[2] ((2 : ℚ_[2])⁻¹ • g.baseChange ℚ_[2] (a ⊗ₜ y)) = a ⊗ₜ y
    rw [map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hg, two_nsmul,
      TensorProduct.tmul_add, ← two_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2], smul_smul]
    norm_num
  exact { f' with
    invFun := g'
    left_inv := fun x => LinearMap.congr_fun hF x
    right_inv := fun y => LinearMap.congr_fun hG y }

#print axioms tensorEquivOfTwo

end

end H2TwistCorank
