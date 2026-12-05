import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.OrderOfElement

/-! Algebra of the dual Kummer sequence with a finite primary Sha term. -/
namespace H2SelmerAlgebra

open scoped nonZeroDivisors

/-- The dual of a finite group is killed by the order of its domain.
The codomain need not itself be finite. -/
theorem card_nsmul_dual_eq_zero {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (g : A →+ T) : Nat.card A • g = 0 := by
  ext a
  change Nat.card A • g a = 0
  rw [← map_nsmul, card_nsmul_eq_zero', map_zero]

/-- A surjective module map whose kernel embeds into the dual of a finite
group preserves rank. This is the application of finite primary Sha to the
dual Kummer sequence. -/
theorem finrank_eq_of_finite_dual_kernel {R X W A T : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup X] [Module R X]
    [AddCommGroup W] [Module R W] [AddCommGroup A] [Finite A] [AddCommGroup T]
    (f : X →ₗ[R] W) (hf : Function.Surjective f)
    (j : LinearMap.ker f →+ (A →+ T)) (hj : Function.Injective j) :
    Module.finrank R X = Module.finrank R W := by
  have ht : LinearMap.ker f ≤ Submodule.torsion R X := by
    intro x hx
    apply (Submodule.mem_torsion_iff x).2
    have hc : (Nat.card A : R) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    refine ⟨⟨(Nat.card A : R), mem_nonZeroDivisors_iff_ne_zero.mpr hc⟩, ?_⟩
    have hz : Nat.card A • (⟨x, hx⟩ : LinearMap.ker f) = 0 := by
      apply hj
      rw [map_nsmul, map_zero]
      exact card_nsmul_dual_eq_zero _
    change (Nat.card A : R) • x = 0
    rw [Nat.cast_smul_eq_nsmul]
    exact congrArg Subtype.val hz
  exact (finrank_quotient_eq_of_le_torsion ht).symm.trans
    (f.quotKerEquivOfSurjective hf).finrank_eq

/-- An integral linear map into a torsion-free ring kills integral torsion. -/
private theorem torsion_le_ker {M R : Type*} [AddCommGroup M]
    [CommRing R] [IsDomain R] [CharZero R] (f : M →ₗ[ℤ] R) :
    Submodule.torsion ℤ M ≤ LinearMap.ker f := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  change (a : ℤ) • x = 0 at ha
  have he : (a : ℤ) • f x = 0 := by rw [← map_smul, ha, map_zero]
  have haz : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  change f x = 0
  rw [zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr haz)

/-- The integral dual with values in a characteristic-zero domain has the
Mordell–Weil rank for any finitely generated abelian group. -/
theorem finrank_integral_dual {M R : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    [CommRing R] [IsDomain R] [CharZero R] :
    Module.finrank R (M →ₗ[ℤ] R) = Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  let j : ((M ⧸ T) →ₗ[ℤ] R) →ₗ[R] (M →ₗ[ℤ] R) :=
    { toFun := fun g => g.comp T.mkQ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Bijective j := by
    constructor
    · intro g₁ g₂ h
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := T.mkQ_surjective q
      exact LinearMap.congr_fun h x
    · intro g
      exact ⟨T.liftQ g (torsion_le_ker g), by ext x; rfl⟩
  have hEq := (LinearEquiv.ofBijective j hj).finrank_eq
  exact hEq.symm.trans ((Module.finrank_linearMap_self ℤ R (M ⧸ T)).trans
    (finrank_quotient_eq_of_le_torsion (le_rfl : T ≤ Submodule.torsion ℤ M)))

#print axioms finrank_eq_of_finite_dual_kernel
#print axioms finrank_integral_dual

end H2SelmerAlgebra
