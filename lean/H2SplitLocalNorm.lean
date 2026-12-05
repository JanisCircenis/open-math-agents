import H2QuadraticNorm
import Mathlib.Analysis.Complex.Basic

/-! The norm term at a split place. -/
namespace H2SplitLocalNorm

open H2QuadraticNorm

noncomputable section

variable (A : Type*) [AddCommGroup A]

def swap : A × A →ₗ[ℤ] A × A :=
  (LinearMap.snd ℤ A A).prod (LinearMap.fst ℤ A A)

theorem swap_squared (x : A × A) : swap A (swap A x) = x := rfl

/-- Under the split local identification, trace is addition on the two factors. -/
theorem norm_surjective : Function.Surjective (normToFixed (swap A) (swap_squared A)) := by
  intro x
  have hx : swap A x.val = x.val := sub_eq_zero.mp x.property
  have he : x.val.1 = x.val.2 := congrArg Prod.snd hx
  refine ⟨(x.val.1, 0), Subtype.ext ?_⟩
  change (x.val.1, 0) + (0, x.val.1) = x.val
  exact Prod.ext (add_zero _) ((zero_add _).trans he)

theorem norm_index_zero :
    letI := normQuotientModule (swap A) (swap_squared A)
    Module.finrank (ZMod 2) (NormQuotient (swap A) (swap_squared A)) = 0 := by
  let := normQuotientModule (swap A) (swap_squared A)
  let Q := LinearMap.range (normToFixed (swap A) (swap_squared A))
  have hz (x : NormQuotient (swap A) (swap_squared A)) : x = 0 := by
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (norm_surjective A y)
  let : Subsingleton (NormQuotient (swap A) (swap_squared A)) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- At a split place the twist has the same sign, and the scalar character is trivial. -/
theorem split_local_identity (w : ℂ) (hw : w * w = 1) :
    letI := normQuotientModule (swap A) (swap_squared A)
    w * w * 1 = (-1 : ℂ) ^ Module.finrank (ZMod 2) (NormQuotient (swap A) (swap_squared A)) := by
  let := normQuotientModule (swap A) (swap_squared A)
  rw [norm_index_zero A, pow_zero, hw, mul_one]

#print axioms split_local_identity

end

end H2SplitLocalNorm

