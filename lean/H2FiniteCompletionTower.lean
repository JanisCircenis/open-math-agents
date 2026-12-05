import H2CompletionTowerImage
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-! The algebra map between finite completions at primes in a lying-over pair. -/
namespace H2FiniteCompletion

open IsDedekindDomain NumberField
open IsDedekindDomain.HeightOneSpectrum
open scoped Valued

noncomputable section

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

local notation "Fv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion L

private abbrev beforeCompletion :
    WithVal (v.valuation F) →+* WithVal (w.valuation L) := algebraMap _ _

private theorem continuous_beforeCompletion :
    Continuous (beforeCompletion v w) :=
  (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := F) (L := L) (v := v) (w := w)).continuous

/-- The extension of the global embedding from one finite completion to the other. -/
def completionMap : Fv →+* Lw :=
  ((adicCompletion.equiv L w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom (beforeCompletion v w)
      (continuous_beforeCompletion v w))).comp
    (adicCompletion.equiv F v).toRingHom

theorem continuous_completionMap : Continuous (completionMap v w) := by
  exact (adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp
      (adicCompletion.uniformEquiv F v).uniformContinuous_toFun.continuous)

theorem completionMap_algebraMap (x : F) :
    completionMap v w (algebraMap F Fv x) = algebraMap F Lw x := by
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom (beforeCompletion v w)
      (continuous_beforeCompletion v w) ((WithVal.toVal (v.valuation F) x :
        WithVal (v.valuation F)) : (v.valuation F).Completion) =
    ((WithVal.toVal (w.valuation L) (algebraMap F L x) :
        WithVal (w.valuation L)) : (w.valuation L).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

scoped instance completionAlgebra : Algebra Fv Lw :=
  (completionMap v w).toAlgebra

scoped instance completionScalarTower : IsScalarTower F Fv Lw :=
  IsScalarTower.of_algebraMap_eq fun x => (completionMap_algebraMap v w x).symm

scoped instance completionContinuousSMul : ContinuousSMul Fv Lw where
  continuous_smul := (continuous_completionMap v w |>.comp continuous_fst).mul continuous_snd

#print axioms completionMap_algebraMap

section Quadratic

open scoped H2FiniteCompletion

theorem finitePlace_has_upper (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal := by
  letI : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨I, hI⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver v.asIdeal (𝓞 L)))
  exact ⟨⟨I, hI.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hI⟩, hI.2⟩

/-- Apply the local Galois comparison at an actual pair of finite places. -/
theorem finitePlace_image_of_liesOver
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver v.asIdeal]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (v.adicCompletion ℚ))] :
    ∃ (s : Field.absoluteGaloisGroup ℚ)
      (r : Field.absoluteGaloisGroup (w.adicCompletion K) →* K.fixingSubgroup),
      Set.range r = {h : K.fixingSubgroup |
        ∃ d : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          h.val = s⁻¹ * Field.absoluteGaloisGroup.mapOfAlgebra
            ℚ (v.adicCompletion ℚ) d * s} :=
  H2CompletionGalois.exists_conjugate_finitePlaceMap K hK v w

#print axioms finitePlace_has_upper
#print axioms finitePlace_image_of_liesOver

end Quadratic

end

end H2FiniteCompletion
