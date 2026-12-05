import H2ArithmeticTwist
import H2TwistNormalization
import H2TwistFrac
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization

/-! Quadratic base change decomposes the Selmer corank into the original
curve and its quadratic twist. -/
namespace H2QuadraticSelmerCorank

open H2KummerRepresentation H2QuadraticRationalSelmer H2ArithmeticTwist
open H2TwistNormalization NumberField
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 2500000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Dual (A : Type*) [AddCommGroup A] := H2TwistCorank.Dual A

variable (E : WeierstrassCurve.Affine ℚ)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

/-- Comparison with the minus subgroup, with the two composites equal to
multiplication by two, and the rank sum on the three Selmer duals. -/
structure Comparison (d : ℚ) where
  deck : Upper E K →ₗ[ℤ] Upper E K
  deck_involutive : Function.Involutive deck
  restrictPlus : CheckedSelmer E →ₗ[ℤ] Upper E K
  transferPlus : Upper E K →ₗ[ℤ] CheckedSelmer E
  norm_plus : ∀ x, restrictPlus (transferPlus x) = x + deck x
  restrictMinus : CheckedSelmer (quadraticTwist E d) →ₗ[ℤ] LinearMap.ker (deck + LinearMap.id)
  transferMinus : LinearMap.ker (deck + LinearMap.id) →ₗ[ℤ] CheckedSelmer (quadraticTwist E d)
  transfer_restrict : ∀ x, transferMinus (restrictMinus x) = (2 : ℕ) • x
  restrict_transfer : ∀ x, restrictMinus (transferMinus x) = (2 : ℕ) • x
  dual_minus :
    ∃ (r : Dual (CheckedSelmer (quadraticTwist E d)) →ₗ[ℤ_[2]]
          LinearMap.ker (H2TwistCorank.dualDeck deck + LinearMap.id))
      (c : LinearMap.ker (H2TwistCorank.dualDeck deck + LinearMap.id) →ₗ[ℤ_[2]]
          Dual (CheckedSelmer (quadraticTwist E d))),
      (∀ a, c (r a) = (2 : ℕ) • a) ∧ (∀ x, r (c x) = (2 : ℕ) • x)
  rank_sum : Module.rank ℤ_[2] (Dual (Upper E K)) =
    Module.rank ℤ_[2] (Dual (CheckedSelmer E)) +
    Module.rank ℤ_[2] (Dual (CheckedSelmer (quadraticTwist E d)))

/-- The arithmetic comparison for a square root that is negated by the
nontrivial coset. -/
theorem comparison_for_generator (hK : Module.finrank ℚ K = 2)
    (t : GQ) (ht : t ∉ H K) (d : ℚ) (u : K) (hu : u.val ≠ 0)
    (hs : u.val ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) d)
    (hneg : t.toAlgHom u.val = -u.val) : Nonempty (Comparison E K d) := by
  let Et := quadraticTwist E d
  let b := H2TwistNormalization.coeffTwist E K t d u hu hs hneg
  obtain ⟨rp, cp, rm, cm, σ, hσ, hcp, hcm, hp, hm⟩ :=
    signed_arithmetic_maps E Et K hK t ht b
  obtain ⟨r, c, hcr, hrc⟩ := H2TwistCorank.minus_isogeny rm cm σ hcm hm
  exact ⟨⟨σ, hσ, rp, cp, hp, r, c, hcr, hrc,
    H2TwistCorank.dual_minus_isogeny rm cm σ hcm hm,
    H2TwistCorank.rank_sum rp cp rm cm σ hcp hcm hp hm⟩⟩

/-- Every quadratic extension admits a twist with the minus comparison
and corank identity. The parameter is exhibited as a square in the
quadratic field with its root negated by the nontrivial coset. -/
theorem exists_comparison (hK : Module.finrank ℚ K = 2) :
    ∃ (d : ℚ) (u : K) (t : GQ), d ≠ 0 ∧ t ∉ H K ∧ u.val ≠ 0 ∧
      u.val ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) d ∧ t.toAlgHom u.val = -u.val ∧
      Nonempty (Comparison E K d) := by
  have hn := index_two K hK
  obtain ⟨t, ht, _⟩ := (H K).index_eq_two_iff_exists_notMem_and.mp hn
  obtain ⟨d, u, hu, hs, hneg⟩ := H2QuadraticGenerator.exists_generator K hK t ht
  have hd : d ≠ 0 := fun h => (pow_ne_zero 2 hu) (by simpa only [h, map_zero] using hs)
  exact ⟨d, u, t, hd, ht, hu, hs, hneg, comparison_for_generator E K hK t ht d u hu hs hneg⟩

/-- The twist dual realizes the minus subgroup after extending scalars to ℚ₂. -/
theorem Comparison.minus_equiv {d : ℚ} (h : Comparison E K d) :
    Nonempty
      ((ℚ_[2] ⊗[ℤ_[2]] Dual (CheckedSelmer (quadraticTwist E d))) ≃ₗ[ℚ_[2]]
        (ℚ_[2] ⊗[ℤ_[2]] LinearMap.ker (H2TwistCorank.dualDeck h.deck + LinearMap.id))) := by
  obtain ⟨r, c, hr, hc⟩ := h.dual_minus
  exact ⟨H2TwistCorank.tensorEquivOfTwo r c hr hc⟩

/-- The rationalized twist dual is the −1 eigenspace of the rationalized deck action. -/
theorem Comparison.minus_eigenspace {d : ℚ} (h : Comparison E K d) :
    Nonempty
      ((ℚ_[2] ⊗[ℤ_[2]] Dual (CheckedSelmer (quadraticTwist E d))) ≃ₗ[ℚ_[2]]
        LinearMap.ker ((H2TwistCorank.dualDeck h.deck).baseChange ℚ_[2] + LinearMap.id)) := by
  let : Module.Flat ℤ_[2] ℚ_[2] := IsLocalization.flat ℚ_[2] (nonZeroDivisors ℤ_[2])
  obtain ⟨e⟩ := h.minus_equiv
  let f := H2TwistCorank.dualDeck h.deck
  have heq : TensorProduct.AlgebraTensorModule.lTensor ℚ_[2] ℚ_[2] (f + LinearMap.id) =
      f.baseChange ℚ_[2] + LinearMap.id := by
    change (f + LinearMap.id).baseChange ℚ_[2] = _
    rw [LinearMap.baseChange_add, LinearMap.baseChange_id]
  have k := LinearMap.tensorKerEquiv ℚ_[2] ℚ_[2] (f + LinearMap.id)
  rw [heq] at k
  exact ⟨e.trans k⟩

/-- The ordinary finite-corank version of the rank identity. Only
finiteness of the two lower ranks is needed. -/
theorem Comparison.corank_sum {d : ℚ} (h : Comparison E K d)
    (hE : Module.rank ℤ_[2] (Dual (CheckedSelmer E)) < Cardinal.aleph0)
    (hEt : Module.rank ℤ_[2] (Dual (CheckedSelmer (quadraticTwist E d))) < Cardinal.aleph0) :
    Module.finrank ℤ_[2] (Dual (Upper E K)) =
      Module.finrank ℤ_[2] (Dual (CheckedSelmer E)) +
      Module.finrank ℤ_[2] (Dual (CheckedSelmer (quadraticTwist E d))) := by
  change Cardinal.toNat (Module.rank ℤ_[2] (Dual (Upper E K))) = _
  rw [h.rank_sum]
  exact Cardinal.toNat_add hE hEt

#print axioms exists_comparison
#print axioms Comparison.minus_eigenspace
#print axioms Comparison.corank_sum

end

end H2QuadraticSelmerCorank
