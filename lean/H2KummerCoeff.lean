import H2DualKummerAlgebra
import Mathlib.NumberTheory.Padics.RingHoms

namespace H2KummerCoeff

open H2DualKummerAlgebra

variable (p : ℕ) [Fact p.Prime]

private noncomputable abbrev lattice := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

private theorem mkQ_eq_zero (x : ℚ_[p]) :
    (lattice p).mkQ x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private noncomputable def generator (n : ℕ) : Coeff p :=
  (lattice p).mkQ (((p : ℚ_[p]) ^ n)⁻¹)

private theorem smul_generator_eq_zero (n : ℕ) (a : ℤ_[p]) :
    a • generator p n = 0 ↔ a.toZModPow n = 0 := by
  change (lattice p).mkQ ((a : ℚ_[p]) * (((p : ℚ_[p]) ^ n)⁻¹)) = 0 ↔ _
  rw [mkQ_eq_zero, norm_mul, norm_inv, Padic.norm_p_pow, ← div_eq_mul_inv]
  rw [div_le_one₀ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)]
  rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private theorem smul_generator_succ (n : ℕ) :
    (p : ℤ) • generator p (n + 1) = generator p n := by
  rw [generator, generator, ← map_zsmul]
  congr 1
  rw [zsmul_eq_mul, Int.cast_natCast, pow_succ, mul_inv, mul_comm (((p : ℚ_[p]) ^ n)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), one_mul]

private theorem exists_smul_generator_of_torsion (n : ℕ) (x : Coeff p)
    (hx : (p : ℤ) ^ n • x = 0) : ∃ a : ℤ_[p], a • generator p n = x := by
  obtain ⟨y, rfl⟩ := (lattice p).mkQ_surjective x
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  change (lattice p).mkQ ((a : ℚ_[p]) * (((p : ℚ_[p]) ^ n)⁻¹)) = (lattice p).mkQ y
  congr 1
  change (a : ℚ_[p]) = (p : ℤ) ^ n • y at ha
  rw [ha, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, mul_comm _ y, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)), mul_one]

private theorem exists_zsmul_generator_of_torsion (n : ℕ) (x : Coeff p)
    (hx : (p : ℤ) ^ n • x = 0) : ∃ a : ℤ, a • generator p n = x := by
  obtain ⟨a, rfl⟩ := exists_smul_generator_of_torsion p n x hx
  let k := (a.toZModPow n).val
  refine ⟨k, ?_⟩
  have he : (((k : ℤ) : ℤ_[p]) - a).toZModPow n = 0 := by
    rw [map_sub, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have hz := (smul_generator_eq_zero p n _).2 he
  rw [sub_smul, sub_eq_zero, Int.cast_smul_eq_zsmul] at hz
  exact hz

#print axioms smul_generator_eq_zero
#print axioms smul_generator_succ
#print axioms exists_zsmul_generator_of_torsion

private theorem zsmul_generator_eq_zero (n : ℕ) (a : ℤ) :
    a • generator p n = 0 ↔ (a : ZMod (p ^ n)) = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], smul_generator_eq_zero, map_intCast]

private theorem generator_torsion (n : ℕ) : (p : ℤ) ^ n • generator p n = 0 := by
  rw [zsmul_generator_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

private theorem exists_generator (x : Coeff p) :
    ∃ (n : ℕ) (a : ℤ), a • generator p n = x := by
  obtain ⟨y, rfl⟩ := (lattice p).mkQ_surjective x
  by_cases hy : y = 0
  · exact ⟨0, 0, by rw [hy, map_zero, zero_smul]⟩
  have hp := norm_pos_iff.mpr hy
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt (p := p) (inv_pos.mpr hp)
  refine ⟨n, exists_zsmul_generator_of_torsion p n _ ?_⟩
  rw [← map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, mkQ_eq_zero,
    norm_mul, Padic.norm_p_pow]
  exact (mul_le_mul_of_nonneg_right hn.le hp.le).trans_eq (inv_mul_cancel₀ hp.ne')

private noncomputable def scalar :
    ℤ_[p] →ₗ[ℤ_[p]] (Coeff p →ₗ[ℤ] Coeff p) :=
  LinearMap.toSpanSingleton ℤ_[p] _ (LinearMap.id : Coeff p →ₗ[ℤ] Coeff p)

private theorem scalar_injective : Function.Injective (scalar p) := by
  intro a b hab
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [← sub_eq_zero, ← map_sub, ← smul_generator_eq_zero, sub_smul, sub_eq_zero]
  exact LinearMap.congr_fun hab (generator p n)

private theorem scalar_surjective : Function.Surjective (scalar p) := by
  intro f
  have hf (n : ℕ) : (p : ℤ) ^ n • f (generator p n) = 0 := by
    rw [← map_zsmul, generator_torsion, map_zero]
  choose k hk using fun n => exists_zsmul_generator_of_torsion p n _ (hf n)
  have hc (n : ℕ) : (p : ℤ) ^ n ∣ k (n + 1) - k n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← zsmul_generator_eq_zero,
      sub_zsmul, ← sub_eq_add_neg, sub_eq_zero, hk n]
    calc
      k (n + 1) • generator p n =
          (p : ℤ) • (k (n + 1) • generator p (n + 1)) := by
            rw [smul_comm (p : ℤ), smul_generator_succ]
      _ = f (generator p n) := by rw [hk, ← map_zsmul, smul_generator_succ]
  let a := PadicInt.ofIntSeq k (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub k p hc)
  have ha (n : ℕ) : a.toZModPow n = k n :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub k p hc n
  have hag (n : ℕ) : a • generator p n = f (generator p n) := by
    rw [← hk n, ← Int.cast_smul_eq_zsmul ℤ_[p], ← sub_eq_zero, ← sub_smul,
      smul_generator_eq_zero, map_sub, map_intCast, ha, sub_self]
  refine ⟨a, LinearMap.ext fun x => ?_⟩
  obtain ⟨n, j, rfl⟩ := exists_generator p x
  rw [map_zsmul, map_zsmul]
  exact congrArg (j • ·) (hag n)

/-- Scalar multiplication identifies the endomorphism module of the p-adic
coefficient quotient with the p-adic integers. -/
noncomputable def coefficientEndEquiv :
    (Coeff p →ₗ[ℤ] Coeff p) ≃ₗ[ℤ_[p]] ℤ_[p] :=
  (LinearEquiv.ofBijective (scalar p) ⟨scalar_injective p, scalar_surjective p⟩).symm

#print axioms coefficientEndEquiv

end H2KummerCoeff

