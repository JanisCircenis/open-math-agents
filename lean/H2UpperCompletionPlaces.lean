import H2UpperPointComparison
import H2LocalKernelTransport

/-! The arithmetic Selmer kernel using all completions of the upper field. -/
namespace H2UpperCompletionPlaces

open CategoryTheory ContinuousCohomology NumberField IsDedekindDomain
open H2KummerRepresentation H2UpperPointComparison H2CocycleTransport
open scoped Valued

noncomputable section

set_option maxHeartbeats 1000000

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]

abbrev Place := InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)

def localField : Place K → Type
  | .inl w => w.Completion
  | .inr w => w.adicCompletion K

instance (w : Place K) : Field (localField K w) := by
  cases w with
  | inl w => exact (inferInstance : Field w.Completion)
  | inr w => exact (inferInstance : Field (w.adicCompletion K))

instance (w : Place K) : Algebra K (localField K w) := by
  cases w with
  | inl w => exact (inferInstance : Algebra K w.Completion)
  | inr w => exact (inferInstance : Algebra K (w.adicCompletion K))

def upperAbsMap (w : Place K) :
    Field.absoluteGaloisGroup (localField K w) →ₜ* Field.absoluteGaloisGroup K :=
  Field.absoluteGaloisGroup.map (algebraMap K (localField K w))

variable (E : WeierstrassCurve.Affine ℚ)

/-- The arithmetic (2^\infty)-Selmer kernel for the curve over (K). -/
abbrev Selmer := localKernel (standardInclusion E K) (upperAbsMap K)

/-- The defining condition is the inverse image of the library's
Tate–Shafarevich group for the curve over (K). -/
theorem mem_selmer_iff_sha (x : continuousCohomology 1 (standardTorsion E K)) :
    x ∈ Selmer K E ↔ toGlobal (E.baseChange K).galoisRepresentation 2 x ∈
      (E.baseChange K).tateShafarevich := by
  let Z := (E.baseChange K).galoisRepresentation
  let y := toGlobal Z 2 x
  change _ ↔ y ∈ (E.baseChange K).tateShafarevich
  simp only [Selmer, localKernel, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  change (∀ w : Place K, (ContinuousCohomology.map (upperAbsMap K w) (𝟙 _) 1).hom y = 0) ↔ _
  change _ ↔ y ∈ (ContinuousCohomology.tateShafarevich
    (fun w : InfinitePlace K => w.Completion) Z 1 ⊓ ContinuousCohomology.tateShafarevich
    (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) Z 1)
  rw [AddSubgroup.mem_inf, ContinuousCohomology.mem_tateShafarevich,
    ContinuousCohomology.mem_tateShafarevich]
  exact ⟨fun h => ⟨fun w => h (.inl w), fun w => h (.inr w)⟩,
    fun h w => Sum.rec h.1 h.2 w⟩


#print axioms mem_selmer_iff_sha

end

end H2UpperCompletionPlaces
