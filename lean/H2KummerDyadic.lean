import H2DualKummerAlgebra
import H2KummerLocalization
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.Basic

/-! The quotient of the dyadic integers by the integers is the 2-adic
coefficient quotient via the canonical map into the 2-adic field. -/
namespace H2KummerDyadic

open H2DualKummerAlgebra H2KummerLocalization

attribute [local instance] dyadicAddCommMonoid dyadicIntModule dyadicQuotientModule

set_option maxHeartbeats 800000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private noncomputable abbrev lattice := LinearMap.range (Algebra.linearMap ℤ_[2] ℚ_[2])

private theorem mkQ_eq_zero (x : ℚ_[2]) : lattice.mkQ x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private def denom (n : ℕ) : Powers := ⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩

private theorem units (s : Powers) : IsUnit ((Int.castRingHom ℚ_[2]) s) := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.property
  change IsUnit ((s.val : ℤ) : ℚ_[2])
  rw [← hn, Int.cast_pow, Int.cast_ofNat]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

private noncomputable def toPadic : H2KummerLocalization.Dyadic →+* ℚ_[2] := IsLocalization.lift units

private theorem toPadic_denom (k : ℤ) (n : ℕ) :
    toPadic (IsLocalization.mk' H2KummerLocalization.Dyadic k (denom n)) = (k : ℚ_[2]) / (2 : ℚ_[2]) ^ n := by
  apply (IsLocalization.lift_mk'_spec units _ _ _).2
  change (k : ℚ_[2]) = (((2 : ℤ) ^ n : ℤ) : ℚ_[2]) * ((k : ℚ_[2]) / (2 : ℚ_[2]) ^ n)
  rw [Int.cast_pow, Int.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]

private noncomputable def toCoeff : H2KummerLocalization.Dyadic →ₗ[ℤ] Coeff 2 where
  toFun x := lattice.mkQ (toPadic x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' n x := by
    change lattice.mkQ (toPadic (dyadicIntModule.smul n x)) = n • lattice.mkQ (toPadic x)
    rw [int_smul_eq_zsmul, map_zsmul, map_zsmul]

private theorem ker_toCoeff : LinearMap.ker toCoeff = integers := by
  ext d
  constructor
  · intro hd
    obtain ⟨⟨k, s⟩, rfl⟩ := IsLocalization.mk'_surjective (M := Powers) d
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.property
    obtain rfl : denom n = s := Subtype.ext hn
    have hh := LinearMap.mem_ker.mp hd
    change lattice.mkQ (toPadic (IsLocalization.mk' H2KummerLocalization.Dyadic k (denom n))) = 0 at hh
    rw [toPadic_denom, mkQ_eq_zero, div_eq_mul_inv, norm_mul, norm_inv,
      ← div_eq_mul_inv, div_le_one₀ (norm_pos_iff.mpr (pow_ne_zero _ (by norm_num)))] at hh
    have hh' : ‖(k : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-n : ℤ) := by
      exact hh.trans_eq (Padic.norm_p_pow n)
    obtain ⟨j, hj⟩ := (Padic.norm_int_le_pow_iff_dvd k n).1 hh'
    refine ⟨j, ?_⟩
    change algebraMap ℤ H2KummerLocalization.Dyadic j = IsLocalization.mk' H2KummerLocalization.Dyadic k (denom n)
    apply IsLocalization.eq_mk'_of_mul_eq
    change j * (2 : ℤ) ^ n = k
    have htwo : (↑(2 : ℕ) : ℤ) = 2 := by decide
    rw [mul_comm]
    simpa only [htwo] using hj.symm
  · rintro ⟨k, rfl⟩
    apply LinearMap.mem_ker.mpr
    change lattice.mkQ (toPadic (algebraMap ℤ H2KummerLocalization.Dyadic k)) = 0
    rw [toPadic, IsLocalization.lift_eq, mkQ_eq_zero]
    exact (k : ℤ_[2]).property

private theorem toCoeff_surjective : Function.Surjective toCoeff := by
  intro x
  obtain ⟨y, rfl⟩ := lattice.mkQ_surjective x
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero, map_zero]⟩
  have hp := norm_pos_iff.mpr hy
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt (p := 2) (inv_pos.mpr hp)
  let a : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * y, by
    rw [norm_mul, show ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-n : ℤ) from Padic.norm_p_pow n]
    exact (mul_le_mul_of_nonneg_right hn.le hp.le).trans_eq (inv_mul_cancel₀ hp.ne')⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n a)
  have he := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hb
  push_cast at he
  change (b : ℚ_[2]) * (2 : ℚ_[2]) ^ n =
    (2 : ℚ_[2]) ^ n * y - ((a.appr n : ℕ) : ℚ_[2]) at he
  refine ⟨IsLocalization.mk' H2KummerLocalization.Dyadic (a.appr n : ℤ) (denom n), ?_⟩
  change lattice.mkQ (toPadic (IsLocalization.mk' H2KummerLocalization.Dyadic (a.appr n : ℤ) (denom n))) = lattice.mkQ y
  rw [toPadic_denom, Int.cast_natCast, ← sub_eq_zero, ← map_sub, mkQ_eq_zero]
  have hdiff : ((a.appr n : ℕ) : ℚ_[2]) / (2 : ℚ_[2]) ^ n - y = -(b : ℚ_[2]) := by
    field_simp
    linear_combination he
  rw [hdiff, norm_neg]
  exact b.property

/-- The coefficient comparison sends a dyadic fraction to its class in the
2-adic numbers modulo the 2-adic integers. -/
noncomputable def coefficientEquiv : (H2KummerLocalization.Dyadic ⧸ integers) ≃ₗ[ℤ] Coeff 2 :=
  (Submodule.quotEquivOfEq _ _ ker_toCoeff.symm).trans
    (toCoeff.quotKerEquivOfSurjective toCoeff_surjective)

#print axioms coefficientEquiv

end H2KummerDyadic

