import H2GoodReductionHensel
import H2GoodReductionNorm
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Complex.Basic

/-! The scalar norm term at an odd unramified quadratic place. -/
namespace H2GoodReduction

open IsLocalRing Polynomial H2QuadraticNorm H2GoodReductionNorm

noncomputable section

/-- The nontrivial automorphism of the quadratic residue extension is
the Frobenius appearing in the scalar norm. -/
theorem finite_quadratic_scalar_norm {k₀ k₁ : Type*} [Field k₀] [Field k₁]
    [Fintype k₀] [Finite k₁] [Algebra k₀ k₁] (hdeg : Module.finrank k₀ k₁ = 2)
    (a : k₀) :
    ∃ b : k₁, b * FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁ b =
      algebraMap k₀ k₁ a := by
  obtain ⟨b, hb⟩ := FiniteField.norm_surjective k₀ k₁ a
  refine ⟨b, ?_⟩
  rw [← hb, Algebra.norm_eq_prod_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k₀ k₁).prod_comp]
  have hprod (n : ℕ) (f : ℕ → k₁) (hn : n = 2) :
      (∏ i : Fin n, f i.val) = f 0 * f 1 := by
    subst n
    rw [Fin.prod_univ_two]
    rfl
  change _ = ∏ i : Fin (Module.finrank k₀ k₁), ((FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁) ^ i.val) b
  rw [hprod _ (fun n => ((FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁)^n) b) hdeg,
    pow_zero, pow_one]
  rfl

variable {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]

/-- A fixed unit is a norm once it is a scalar norm in the residue field.
Hensel's lemma lifts the principal-unit error to a fixed square root. -/
theorem scalar_norm_of_residue (σ : R ≃+* R) (τ : ResidueField R ≃+* ResidueField R)
    (hσ : ∀ a, σ (σ a) = a) (he : ∀ a, residue R (σ a) = τ (residue R a))
    (h2 : (2 : ResidueField R) ≠ 0)
    {a : R} (ha : IsUnit a) (hfix : σ a = a)
    (hres : ∃ b, b * τ b = residue R a) :
    ∃ x : R, x * σ x = a := by
  obtain ⟨b, hb⟩ := hres
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective b
  change residue R x = b at hx
  let n := x * σ x
  have hn : residue R n = residue R a := by
    change residue R (x * σ x) = _
    rw [map_mul, he, hx, hb]
  have hnfix : σ n = n := by simp [n, hσ, mul_comm]
  have hnunit : IsUnit n := (residue_ne_zero_iff_isUnit n).mp
    (hn ▸ (residue_ne_zero_iff_isUnit a).mpr ha)
  obtain ⟨d, hd⟩ := hnunit
  let c := a * (↑d⁻¹ : R)
  have hc : c * n = a := by simp [c, ← hd, mul_assoc]
  have hcfix : σ c = c := by
    have hh := congrArg σ hc
    rw [map_mul, hnfix, hfix, ← hc] at hh
    exact (mul_left_inj' (show n ≠ 0 by rw [← hd]; exact Units.ne_zero _)).mp hh
  have hcr : residue R c = 1 := by
    have hh := congrArg (residue R) hc
    rw [map_mul, hn] at hh
    apply (mul_left_inj' ((residue_ne_zero_iff_isUnit a).mpr ha)).mp
    simpa only [one_mul] using hh
  let p : R[X] := X^2 - C c
  have hm : p.Monic := by dsimp [p]; monicity!
  obtain ⟨r, hr, hrr⟩ := lift_simple_root p hm 1 (by simp [p, hcr])
    (by simpa [p, derivative_pow, map_ofNat] using h2)
  have hrsq : r^2 = c := by simpa [p, sub_eq_zero] using hr
  have hs : (σ r)^2 = c := by rw [← map_pow, hrsq, hcfix]
  have hsum : σ r + r ≠ 0 := by
    intro hz
    have hh := congrArg (residue R) hz
    rw [map_add, he, hrr, map_one, map_zero] at hh
    exact h2 (by simpa [one_add_one_eq_two] using hh)
  have hrf : σ r = r := by
    apply sub_eq_zero.mp
    apply (mul_left_inj' hsum).mp
    rw [zero_mul]
    linear_combination hs - hrsq
  refine ⟨r*x, ?_⟩
  rw [map_mul, hrf, mul_mul_mul_comm, ← pow_two, hrsq]
  exact hc

/-- The local sign equality once the geometric reduction map gives zero
norm index and the two good-reduction signs and scalar norm sign are one. -/
theorem good_unramified_local_identity {A : Type*} [AddCommGroup A]
    (σ : A →ₗ[ℤ] A) (hσ : ∀ a, σ (σ a) = a)
    (hn : Function.Surjective (normToFixed σ hσ))
    (w wt χ : ℂ) (hw : w = 1) (hwt : wt = 1) (hχ : χ = 1) :
    letI := normQuotientModule σ hσ
    w * wt * χ = (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient σ hσ) := by
  let := normQuotientModule σ hσ
  rw [norm_index_zero_of_surjective σ hσ hn, hw, hwt, hχ]
  simp

#print axioms finite_quadratic_scalar_norm
#print axioms scalar_norm_of_residue
#print axioms good_unramified_local_identity

end

end H2GoodReduction
