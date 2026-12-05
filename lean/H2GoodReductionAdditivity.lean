import H2ReductionProjective
import H2ReductionAffineAddition

/-! The good-reduction homomorphism in odd residue characteristic. -/
namespace H2GoodReduction

open IsLocalRing

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
variable [ValuationRing R] [IsIntegrallyClosed R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
variable [DecidableEq (k R)]

private theorem reducePoint_add_of_nonzero_reduction (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    {P Q : (ModelK (K := K) W).Point} (h₀ : reducePoint W P ≠ 0) :
    reducePoint W (P + Q) = reducePoint W P + reducePoint W Q := by
  by_cases h : reducePoint W P = reducePoint W Q
  · by_cases ht : reducePoint W P = -reducePoint W P
    · rw [reducePoint_add_of_equal_two_torsion W h₀ h ht, ← h]
      symm
      exact (congrArg (· + reducePoint W P) ht).trans (neg_add_cancel _)
    · have hdiff : reducePoint W (P - Q) = 0 := by
        rw [sub_eq_add_neg, reducePoint_add_of_distinct_reductions W
          (by rwa [reducePoint_neg W Q, ← h]), reducePoint_neg W Q, ← h, add_neg_cancel]
      have hsum : reducePoint W (Q + Q) ≠ 0 := by
        rw [reducePoint_double W Q, ← h]
        exact fun hz => ht (eq_neg_of_add_eq_zero_left hz)
      have hd : P + Q = (P - Q) + (Q + Q) := by abel
      rw [hd, reducePoint_add_of_distinct_reductions W (by rw [hdiff]; exact hsum.symm),
        hdiff, zero_add, reducePoint_double W Q, h]
  · exact reducePoint_add_of_distinct_reductions W h

/-- Coordinate reduction of an elliptic curve with good reduction preserves addition.
The identity fibre is handled by translation by any point with nonzero reduction. -/
theorem reducePoint_add (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic]
    (P Q : (ModelK (K := K) W).Point) :
    reducePoint W (P + Q) = reducePoint W P + reducePoint W Q := by
  by_cases hp : reducePoint W P = 0
  · by_cases hq : reducePoint W Q = 0
    · by_cases hex : ∃ T : (ModelK (K := K) W).Point, reducePoint W T ≠ 0
      · obtain ⟨T, ht⟩ := hex
        have hQT : reducePoint W (Q + T) = reducePoint W T := by
          rw [reducePoint_add_of_distinct_reductions W (by rw [hq]; exact ht.symm),
            hq, zero_add]
        have hPQT : reducePoint W ((P + Q) + T) = reducePoint W T := by
          rw [add_assoc, reducePoint_add_of_distinct_reductions W
            (by rw [hp, hQT]; exact ht.symm), hp, zero_add, hQT]
        rw [hp, hq, add_zero]
        by_contra hn
        rw [reducePoint_add_of_nonzero_reduction W hn] at hPQT
        exact hn (add_right_cancel (hPQT.trans (zero_add _).symm))
      · push Not at hex
        rw [hex, hp, hq, add_zero]
    · exact reducePoint_add_of_distinct_reductions W (by rw [hp]; exact Ne.symm hq)
  · exact reducePoint_add_of_nonzero_reduction W hp

/-- The arithmetic reduction homomorphism on the usual affine point group. -/
def reductionLinear (W : WeierstrassCurve R)
    [(ModelK (K := K) W).IsElliptic] [(Modelk W).IsElliptic] :
    (ModelK (K := K) W).Point →ₗ[ℤ] (Modelk W).Point :=
  (show (ModelK (K := K) W).Point →+ (Modelk W).Point from
    { toFun := reducePoint W
      map_zero' := rfl
      map_add' := reducePoint_add W }).toIntLinearMap

#print axioms reducePoint_add
#print axioms reductionLinear

end

end H2GoodReduction
