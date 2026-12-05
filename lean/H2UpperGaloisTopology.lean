import H2KummerRepresentation

/-! Continuity of the change of model of the upper absolute Galois group. -/
namespace H2UpperGaloisTopology

open Filter IntermediateField
open scoped Topology

set_option linter.style.haveILetI false

noncomputable section

private theorem continuous_of_eventually_fixes
    {G F A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field F] [Field A] [Algebra F A] (f : G →* (A ≃ₐ[F] A))
    (hf : ∀ x : A, ∀ᶠ g : G in 𝓝 1, f g x = x) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff F A U).1 hU
  haveI : FiniteDimensional F L := hL
  have hfin : Algebra.EssFiniteType F L := inferInstance
  obtain ⟨s, rfl⟩ := essFiniteType_iff.mp hfin
  have he : ∀ᶠ g : G in 𝓝 1, ∀ x ∈ s, f g x = x :=
    (Filter.eventually_all_finset s).2 fun x _ => hf x
  change ∀ᶠ g : G in 𝓝 1, f g ∈ U
  filter_upwards [he] with g hg
  apply hLU
  change f g ∈ (adjoin F (↑s : Set A)).fixingSubgroup
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, adjoin_le_iff]
  intro x hx
  have hsub : Subgroup.zpowers (f g) ≤ _root_.fixingSubgroup (A ≃ₐ[F] A) {x} :=
    Subgroup.zpowers_le.2 (by simpa only [_root_.mem_fixingSubgroup_iff,
      Set.mem_singleton_iff, forall_eq] using (show f g • x = x from hg x hx))
  exact fun a => (_root_.mem_fixingSubgroup_iff _).1 (hsub a.property) _ rfl

private theorem eventually_fixes
    {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsIntegral F A] (x : A) :
    ∀ᶠ g : A ≃ₐ[F] A in 𝓝 1, g x = x :=
  (stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds (by
    change (1 : A ≃ₐ[F] A) x = x
    rfl)

/-- The upper absolute Galois group identified with the fixing subgroup
in the fixed global closure. -/
def mulEquiv {F : Type*} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) :
    Field.absoluteGaloisGroup K ≃* K.fixingSubgroup :=
  α.autCongr.trans K.fixingSubgroupEquiv.symm

theorem continuous_mulEquiv {F : Type*} [Field F]
    (K : IntermediateField F (AlgebraicClosure F))
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) :
    Continuous (mulEquiv K α) := by
  apply Continuous.subtype_mk
  let f := K.fixingSubgroup.subtype.comp (mulEquiv K α).toMonoidHom
  change Continuous f
  apply continuous_of_eventually_fixes
  intro x
  haveI : Algebra.IsIntegral K (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic K)
  filter_upwards [eventually_fixes (F := K) (α.symm x)] with g hg
  change α ((show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g) (α.symm x)) = x
  rw [hg, α.apply_symm_apply]

theorem continuous_mulEquiv_symm {F : Type*} [Field F]
    (K : IntermediateField F (AlgebraicClosure F))
    (α : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) :
    Continuous (mulEquiv K α).symm := by
  change Continuous (mulEquiv K α).symm.toMonoidHom
  apply continuous_of_eventually_fixes
  intro x
  haveI : Algebra.IsIntegral F (AlgebraicClosure F) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic F)
  have hc : Continuous (fun g : K.fixingSubgroup => g.val) := continuous_subtype_val
  have ht := (hc.continuousAt : ContinuousAt (fun g : K.fixingSubgroup => g.val) 1)
  have hv : Tendsto (fun g : K.fixingSubgroup => g.val) (𝓝 1) (𝓝 1) := ht
  filter_upwards [hv.eventually (eventually_fixes (F := F) (α x))] with g hg
  exact (congrArg α.symm hg).trans (α.symm_apply_apply x)

#print axioms continuous_mulEquiv
#print axioms continuous_mulEquiv_symm

end

end H2UpperGaloisTopology
