import H2QuadraticSelmerCorank
import H2MonskyParity

/-! Quadratic parity using the arithmetic Selmer corank comparison. -/
namespace H2ArithmeticQuadraticParity

open H2ArithmeticTwist H2QuadraticRationalSelmer H2TwistNormalization
open H2QuadraticSelmerCorank H2KummerRepresentation NumberField UpperHalfPlane
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev corank (A : Type*) [AddCommGroup A] := Module.finrank ℤ_[2] (Dual A)
abbrev HasFiniteCorank (A : Type*) [AddCommGroup A] :=
  Module.rank ℤ_[2] (Dual A) < Cardinal.aleph0

variable (E : WeierstrassCurve.Affine ℚ)
  (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
  {d : ℚ} {ι : Type*} (s : Finset ι) (w wTw hilbert : ι → ℂ) (index : ι → ℕ)

/-- Apply the quadratic parity calculation to the actual arithmetic Selmer groups.
The local formula and Kramer's global norm-index comparison are separate inputs. -/
theorem analytic_parity_of_norm_indices
    (C : Comparison E K d)
    (hE : HasFiniteCorank (CheckedSelmer E))
    (hEt : HasFiniteCorank (CheckedSelmer (quadraticTwist E d)))
    (hKramer : corank (Upper E K) % 2 = (∑ v ∈ s, index v) % 2)
    (hLocal : ∀ v ∈ s, w v * wTw v * hilbert v = (-1 : ℂ) ^ index v)
    (hHilbert : ∏ v ∈ s, hilbert v = 1)
    {m mTw : ℤ}
    (hRoot : (∏ v ∈ s, w v) = (-1 : ℂ) ^ m)
    (hRootTw : (∏ v ∈ s, wTw v) = (-1 : ℂ) ^ mTw)
    (hTw : mTw % 2 = (corank (CheckedSelmer (quadraticTwist E d)) : ℤ) % 2) :
    m % 2 = (corank (CheckedSelmer E) : ℤ) % 2 := by
  have hRank := Comparison.corank_sum E K C hE hEt
  change corank (Upper E K) =
    corank (CheckedSelmer E) + corank (CheckedSelmer (quadraticTwist E d)) at hRank
  rw [hRank] at hKramer
  have hProduct :=
    H2QuadraticParity.root_product_from_local_norms s w wTw hilbert index hLocal hHilbert
  rw [hRoot, hRootTw] at hProduct
  exact H2QuadraticParity.parity_from_twist hTw hKramer hProduct

/-- The arithmetic comparison is automatic once the quadratic generator
and its action by the nontrivial coset are specified. -/
theorem analytic_parity_for_generator
    (hK : Module.finrank ℚ K = 2) (t : GQ) (ht : t ∉ H K)
    (u : K) (hu : u.val ≠ 0) (hs : u.val ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) d)
    (hneg : t.toAlgHom u.val = -u.val)
    (hE : HasFiniteCorank (CheckedSelmer E))
    (hEt : HasFiniteCorank (CheckedSelmer (quadraticTwist E d)))
    (hKramer : corank (Upper E K) % 2 = (∑ v ∈ s, index v) % 2)
    (hLocal : ∀ v ∈ s, w v * wTw v * hilbert v = (-1 : ℂ) ^ index v)
    (hHilbert : ∏ v ∈ s, hilbert v = 1)
    {m mTw : ℤ}
    (hRoot : (∏ v ∈ s, w v) = (-1 : ℂ) ^ m)
    (hRootTw : (∏ v ∈ s, wTw v) = (-1 : ℂ) ^ mTw)
    (hTw : mTw % 2 = (corank (CheckedSelmer (quadraticTwist E d)) : ℤ) % 2) :
    m % 2 = (corank (CheckedSelmer E) : ℤ) % 2 := by
  obtain ⟨C⟩ := comparison_for_generator E K hK t ht d u hu hs hneg
  exact analytic_parity_of_norm_indices E K s w wTw hilbert index C hE hEt hKramer
    hLocal hHilbert hRoot hRootTw hTw

/-- Pass from the arithmetic quadratic comparison to the checked Fricke sign
using finite primary Sha for the base curve. -/
theorem fricke_sign_of_norm_indices [E.IsElliptic] [Module.Finite ℤ E.Point]
    [Finite (H2SelmerParity.PrimarySha E 2)]
    (C : Comparison E K d)
    (hE : HasFiniteCorank (CheckedSelmer E))
    (hEt : HasFiniteCorank (CheckedSelmer (quadraticTwist E d)))
    (hKramer : corank (Upper E K) % 2 = (∑ v ∈ s, index v) % 2)
    (hLocal : ∀ v ∈ s, w v * wTw v * hilbert v = (-1 : ℂ) ^ index v)
    (hHilbert : ∏ v ∈ s, hilbert v = 1)
    {N : ℕ} [NeZero N] (F : HeckeRing.GL2.Newform N 2) (hχ : F.χ = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    {m mTw : ℤ} (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ))
    (hRoot : (∏ v ∈ s, w v) = (-1 : ℂ) ^ m)
    (hRootTw : (∏ v ∈ s, wTw v) = (-1 : ℂ) ^ mTw)
    (hTw : mTw % 2 = (corank (CheckedSelmer (quadraticTwist E d)) : ℤ) % 2) :
    -F.frickeSign hχ = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) := by
  apply H2KummerFricke.fricke_sign_eq_mordellWeil_of_selmer_parity E F hχ hCoeff hL hm
  exact analytic_parity_of_norm_indices E K s w wTw hilbert index C hE hEt hKramer
    hLocal hHilbert hRoot hRootTw hTw

#print axioms analytic_parity_of_norm_indices
#print axioms analytic_parity_for_generator
#print axioms fricke_sign_of_norm_indices

end

end H2ArithmeticQuadraticParity

