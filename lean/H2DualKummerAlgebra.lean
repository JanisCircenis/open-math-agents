import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Character duality for a short exact sequence of abelian groups. -/
namespace H2DualKummerAlgebra

open scoped TensorProduct
universe u

variable {R A S C T : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup S]
  [AddCommGroup C] [AddCommGroup T] [Module R T]

/-- Pull a character back along an integral linear map. -/
def pullback (f : A →ₗ[ℤ] S) : (S →ₗ[ℤ] T) →ₗ[R] (A →ₗ[ℤ] T) where
  toFun g := g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullback_injective (f : A →ₗ[ℤ] S) (hf : Function.Surjective f) :
    Function.Injective (pullback (R := R) (T := T) f) := by
  intro g h he
  apply LinearMap.ext
  intro s
  obtain ⟨a, rfl⟩ := hf s
  exact LinearMap.congr_fun he a

theorem pullback_surjective {A' S' T' : Type u} [AddCommGroup A'] [AddCommGroup S']
    [AddCommGroup T'] [Module R T'] [DivisibleBy T' ℤ] (f : A' →ₗ[ℤ] S')
    (hf : Function.Injective f) :
    Function.Surjective (pullback (R := R) (T := T') f) := by
  intro g
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible T').injective.out f hf g
  exact ⟨h, LinearMap.ext hh⟩

/-- Characters vanishing on the image factor through the quotient map. -/
theorem range_pullback_eq_ker (i : A →ₗ[ℤ] S) (q : S →ₗ[ℤ] C)
    (hq : Function.Surjective q) (hex : LinearMap.range i = LinearMap.ker q) :
    LinearMap.range (pullback (R := R) (T := T) q) =
      LinearMap.ker (pullback (R := R) (T := T) i) := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    change (pullback (R := R) i) ((pullback (R := R) q) h) = 0
    ext a
    change h (q (i a)) = 0
    have hz : i a ∈ LinearMap.ker q := hex ▸ LinearMap.mem_range_self i a
    rw [LinearMap.mem_ker.mp hz, map_zero]
  · intro hg
    have hk : LinearMap.ker q ≤ LinearMap.ker g := by
      intro s hs
      rw [← hex] at hs
      obtain ⟨a, rfl⟩ := hs
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hg) a
    let h := ((LinearMap.ker q).liftQ g hk).comp
      (q.quotKerEquivOfSurjective hq).symm.toLinearMap
    refine ⟨h, LinearMap.ext fun s => ?_⟩
    change ((LinearMap.ker q).liftQ g hk) ((q.quotKerEquivOfSurjective hq).symm (q s)) = g s
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- The kernel of restriction is the character group of the quotient. -/
noncomputable def kerPullbackEquiv (i : A →ₗ[ℤ] S) (q : S →ₗ[ℤ] C)
    (hq : Function.Surjective q) (hex : LinearMap.range i = LinearMap.ker q) :
    LinearMap.ker (pullback (R := R) (T := T) i) ≃ₗ[R] (C →ₗ[ℤ] T) := by
  have he := range_pullback_eq_ker (R := R) (T := T) i q hq hex
  let f := pullback (R := R) (T := T) q
  exact ((LinearEquiv.ofInjective f (pullback_injective q hq)).trans
    (LinearEquiv.ofEq _ _ he)).symm

/-- The additive group of p-adic numbers modulo p-adic integers. -/
noncomputable abbrev Coeff (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

/-- Divide a representative in the field and then take its quotient class. -/
noncomputable instance coeff_divisible (p : ℕ) [Fact p.Prime] :
    DivisibleBy (Coeff p) ℤ := by
  apply divisibleByOfSMulRightSurj
  intro n hn y
  let I := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])
  obtain ⟨x, rfl⟩ := I.mkQ_surjective y
  refine ⟨I.mkQ ((n : ℚ_[p])⁻¹ * x), ?_⟩
  change n • I.mkQ ((n : ℚ_[p])⁻¹ * x) = I.mkQ x
  rw [← map_zsmul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_mul]

/-- Currying the dual of the Mordell–Weil tensor term preserves the
coefficient-ring action. -/
def tensorDualEquiv :
    ((A ⊗[ℤ] T) →ₗ[ℤ] T) ≃ₗ[R] (A →ₗ[ℤ] T →ₗ[ℤ] T) where
  toEquiv := (TensorProduct.lift.equiv (RingHom.id ℤ) A T T).symm.toEquiv
  map_add' _ _ := by ext a t; rfl
  map_smul' _ _ := by ext a t; rfl

#print axioms tensorDualEquiv
#print axioms pullback_injective
#print axioms pullback_surjective
#print axioms range_pullback_eq_ker
#print axioms kerPullbackEquiv
#print axioms coeff_divisible

end H2DualKummerAlgebra
