import H2CompletionTowerImage
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances

/-! Realization of complex embeddings by Archimedean completions. -/
namespace H2InfiniteCompletion

open NumberField InfinitePlace
open scoped NumberField.LiesOver TensorProduct

noncomputable section

/-- An embedding into the complex numbers is the restriction of an embedding
of the completion at the infinite place that it defines. -/
theorem exists_extensionEmbedding {L : Type*} [Field L] (j : L →+* ℂ) :
    ∃ i : (InfinitePlace.mk j).Completion →+* ℂ,
      Continuous i ∧ ∀ x : L, i (algebraMap L (InfinitePlace.mk j).Completion x) = j x := by
  let w := InfinitePlace.mk j
  have he (x : L) : Completion.extensionEmbedding w (algebraMap L w.Completion x) =
      w.embedding x := Completion.extensionEmbedding_coe w (WithAbs.toAbs w.1 x)
  rcases InfinitePlace.embedding_mk_eq j with h | h
  · exact ⟨Completion.extensionEmbedding w, (Completion.isometry_extensionEmbedding w).continuous, fun x => (he x).trans (DFunLike.congr_fun h x)⟩
  · refine ⟨Complex.conjAe.toRingEquiv.toRingHom.comp (Completion.extensionEmbedding w),
      Complex.continuous_conj.comp (Completion.isometry_extensionEmbedding w).continuous, fun x => ?_⟩
    change star (Completion.extensionEmbedding w (algebraMap L w.Completion x)) = j x
    rw [he, show w.embedding = ComplexEmbedding.conjugate j from h]
    exact star_star (j x)

/-- Every infinite place above the rationals yields the compatible
completion algebra from Mathlib's archimedean construction. -/
instance liesOverRat {L : Type*} [Field L] [NumberField L]
    (v : InfinitePlace ℚ) (w : InfinitePlace L) : w.LiesOver v where
  comp_eq := by
    have h : w.comap (algebraMap ℚ L) = v := Subsingleton.elim _ _
    exact congrArg Subtype.val h

theorem denseRange_algebraMap {L : Type*} [Field L] (w : InfinitePlace L) :
    DenseRange (algebraMap L w.Completion) := by
  apply (Completion.denseRange_coe w).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨(WithAbs.equiv w.1) x, rfl⟩

@[instance_reducible]
def ratCompletionNorm (v : InfinitePlace ℚ) : NontriviallyNormedField v.Completion where
  __ := (inferInstance : NormedField v.Completion)
  non_trivial := by
    refine ⟨(WithAbs.toAbs v.1 (2 : ℚ) : v.Completion), ?_⟩
    rw [Completion.norm_coe]
    change 1 < v (2 : ℚ)
    have h : v (2 : ℚ) = ‖v.embedding 2‖ :=
      by simpa only [InfinitePlace.mk_embedding] using (InfinitePlace.apply v.embedding (2 : ℚ))
    rw [h, map_ofNat]
    norm_num

/-- The upper infinite completion is finite over the lower completion,
since the image of the tensor product contains the dense upper field. -/
theorem finite_at_infinitePlace {L : Type*} [Field L] [NumberField L]
    (v : InfinitePlace ℚ) (w : InfinitePlace L) : Module.Finite v.Completion w.Completion := by
  have hcBase : CompleteSpace v.Completion := inferInstance
  letI := ratCompletionNorm v
  haveI : CompleteSpace v.Completion := hcBase
  let Φ : v.Completion ⊗[ℚ] L →ₗ[v.Completion] w.Completion :=
    (Algebra.TensorProduct.lift (Algebra.algHom v.Completion v.Completion w.Completion)
      (Algebra.algHom ℚ L w.Completion) (fun _ _ => mul_comm ..)).toLinearMap
  have hd : DenseRange Φ := by
    apply (denseRange_algebraMap w).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  apply Module.Finite.of_surjective Φ
  refine Set.range_eq_univ.mp ?_
  have hc : IsClosed (Set.range Φ) :=
    Φ.coe_range ▸ Submodule.closed_of_finiteDimensional Φ.range
  exact hc.closure_eq.symm.trans hd.closure_range

/-- The extension through the completion agrees with the fixed rational
completion embedding. -/
theorem exists_compatible_extension {L : Type*} [Field L] [NumberField L]
    (v : InfinitePlace ℚ) (j : L →+* ℂ) :
    ∃ i : (InfinitePlace.mk j).Completion →+* ℂ,
      (∀ x : L, i (algebraMap L (InfinitePlace.mk j).Completion x) = j x) ∧
      (∀ b : v.Completion,
        i (algebraMap v.Completion (InfinitePlace.mk j).Completion b) =
          Completion.extensionEmbedding v b) := by
  let w := InfinitePlace.mk j
  obtain ⟨i, hi, hix⟩ := exists_extensionEmbedding j
  refine ⟨i, hix, fun b => ?_⟩
  let f : v.Completion → ℂ := fun b => i (algebraMap v.Completion w.Completion b)
  let g : v.Completion → ℂ := Completion.extensionEmbedding v
  have hf : Continuous f :=
    hi.comp (NumberField.LiesOver.continuous_completionMap (v := v) (w := w))
  have hg : Continuous g := (Completion.isometry_extensionEmbedding v).continuous
  have he : f ∘ algebraMap ℚ v.Completion = g ∘ algebraMap ℚ v.Completion := by
    funext x
    change i (algebraMap v.Completion w.Completion (algebraMap ℚ v.Completion x)) =
      Completion.extensionEmbedding v (algebraMap ℚ v.Completion x)
    rw [← IsScalarTower.algebraMap_apply ℚ v.Completion w.Completion,
      IsScalarTower.algebraMap_apply ℚ L w.Completion, hix]
    change j (algebraMap ℚ L x) = Completion.extensionEmbedding v
      (WithAbs.toAbs v.1 x : v.Completion)
    rw [Completion.extensionEmbedding_coe]
    exact DFunLike.congr_fun (RingHom.ext_rat (j.comp (algebraMap ℚ L)) v.embedding) x
  exact congrFun ((denseRange_algebraMap v).equalizer hf hg he) b

#print axioms exists_compatible_extension

#print axioms exists_extensionEmbedding
#print axioms finite_at_infinitePlace

end

end H2InfiniteCompletion
