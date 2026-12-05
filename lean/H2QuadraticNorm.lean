import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! The norm quotient and the rank comparison used in quadratic Selmer parity. -/
namespace H2QuadraticNorm

section Norm

variable {A : Type*} [AddCommGroup A] (σ : A →ₗ[ℤ] A)

abbrev Fixed := LinearMap.ker (σ - LinearMap.id)

/-- The quadratic norm lands in the fixed subgroup. -/
def normToFixed (hσ : ∀ a, σ (σ a) = a) : A →ₗ[ℤ] Fixed σ :=
  (LinearMap.id + σ).codRestrict _ (fun a => by
    change σ (a + σ a) - (a + σ a) = 0
    rw [map_add, hσ, add_comm (σ a), sub_self])

abbrev NormQuotient (hσ : ∀ a, σ (σ a) = a) :=
  Fixed σ ⧸ LinearMap.range (normToFixed σ hσ)

theorem two_nsmul_normQuotient (hσ : ∀ a, σ (σ a) = a)
    (x : NormQuotient σ hσ) : (2 : ℕ) • x = 0 := by
  let I := LinearMap.range (normToFixed σ hσ)
  obtain ⟨y, rfl⟩ := I.mkQ_surjective x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hy : σ y.val = y.val := sub_eq_zero.mp y.property
  refine ⟨y.val, Subtype.ext ?_⟩
  change y.val + σ y.val = (2 : ℕ) • y.val
  rw [hy, two_nsmul]

/-- The local norm index is measured in the dimension of this vector space. -/
abbrev normQuotientModule (hσ : ∀ a, σ (σ a) = a) :
    Module (ZMod 2) (NormQuotient σ hσ) :=
  AddCommGroup.zmodModule (two_nsmul_normQuotient σ hσ)

end Norm

section Rank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem finrank_le_of_comp_two {R A B : Type*} [CommRing R] [IsDomain R] [CharZero R] [StrongRankCondition R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R B]
    (f : A →ₗ[R] B) (g : B →ₗ[R] A) (hf : ∀ a, g (f a) = (2 : R) • a) :
    Module.finrank R A ≤ Module.finrank R B := by
  have ht : LinearMap.ker f ≤ Submodule.torsion R A := by
    intro a ha
    apply (Submodule.mem_torsion_iff a).2
    refine ⟨⟨2, mem_nonZeroDivisors_iff_ne_zero.mpr two_ne_zero⟩, ?_⟩
    change (2 : R) • a = 0
    rw [← hf, LinearMap.mem_ker.mp ha, map_zero]
  have h := (finrank_quotient_eq_of_le_torsion ht).symm.trans f.quotKerEquivRange.finrank_eq
  rw [h]
  exact Submodule.finrank_le _

/-- Two-sided comparison maps whose composites are multiplication by two
give equal 2-adic ranks. This applies to quadratic restriction and the
sum and difference of the conjugate maps once their identities are proved. -/
theorem finrank_eq_of_comp_two {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[2] A] [Module ℤ_[2] B] [Module.Finite ℤ_[2] A] [Module.Finite ℤ_[2] B]
    (f : A →ₗ[ℤ_[2]] B) (g : B →ₗ[ℤ_[2]] A)
    (hf : ∀ a, g (f a) = (2 : ℤ_[2]) • a)
    (hg : ∀ b, f (g b) = (2 : ℤ_[2]) • b) :
    Module.finrank ℤ_[2] A = Module.finrank ℤ_[2] B :=
  le_antisymm (finrank_le_of_comp_two f g hf) (finrank_le_of_comp_two g f hg)

/-- Quadratic base change adds the two coranks when the usual comparison
maps for the curve and its twist are available. -/
theorem finrank_quadratic_of_comp_two {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℤ_[2] A] [Module ℤ_[2] B] [Module ℤ_[2] C]
    [Module.Finite ℤ_[2] A] [Module.Finite ℤ_[2] B] [Module.Finite ℤ_[2] C]
    (f : A × B →ₗ[ℤ_[2]] C) (g : C →ₗ[ℤ_[2]] A × B)
    (hf : ∀ a, g (f a) = (2 : ℤ_[2]) • a)
    (hg : ∀ c, f (g c) = (2 : ℤ_[2]) • c) :
    Module.finrank ℤ_[2] C = Module.finrank ℤ_[2] A + Module.finrank ℤ_[2] B := by
  let p := LinearMap.fst ℤ_[2] A B
  have hp : Function.Surjective p := fun a => ⟨(a, 0), rfl⟩
  have hker : Module.finrank ℤ_[2] (LinearMap.ker p) = Module.finrank ℤ_[2] B := by
    change Module.finrank ℤ_[2] (LinearMap.ker (LinearMap.fst ℤ_[2] A B)) = _
    rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ_[2]) (M := A) (M₂ := B))]
  have he := (LinearMap.ker p).finrank_quotient_add_finrank
  rw [(p.quotKerEquivOfSurjective hp).finrank_eq, hker] at he
  exact (finrank_eq_of_comp_two g f hg hf).trans he.symm

end Rank

#print axioms two_nsmul_normQuotient
#print axioms finrank_quadratic_of_comp_two

end H2QuadraticNorm

