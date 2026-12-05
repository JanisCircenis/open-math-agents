import H2ArithmeticExtensionSelmer

/-! A trace-zero generator of a quadratic subfield of the rational closure. -/
namespace H2QuadraticGenerator

open H2KummerRepresentation IntermediateField

set_option linter.style.haveILetI false

noncomputable section

abbrev A := AlgebraicClosure ℚ

/-- A nonzero trace-zero element of the quadratic field has a rational
square and is negated by an element of the other coset. -/
theorem exists_generator (K : IntermediateField ℚ A)
    (hK : Module.finrank ℚ K = 2) (t : GQ)
    (ht : (show A ≃ₐ[ℚ] A from t) ∉ K.fixingSubgroup) :
    ∃ (d : ℚ) (u : K), u.val ≠ 0 ∧ u.val ^ 2 = algebraMap ℚ A d ∧
      t.toAlgHom u.val = -u.val := by
  let H := K.fixingSubgroup
  let g : A ≃ₐ[ℚ] A := t
  change g ∉ H at ht
  let : Algebra.IsQuadraticExtension ℚ K :=
    { (inferInstance : Module.Free ℚ K) with finrank_eq_two' := hK }
  let hn : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  letI : IsAlgClosure ℚ A := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  letI : IsGalois ℚ A := IsAlgClosure.isGalois ℚ A
  have hH : H.index = 2 := K.finrank_eq_fixingSubgroup_index.symm.trans hK
  obtain ⟨x, hx⟩ := not_forall.mp
    (show ¬ ∀ x : A, x ∈ K → g x = x from fun h =>
      ht ((IntermediateField.mem_fixingSubgroup_iff K g).2 h))
  obtain ⟨hx, hgx⟩ := Classical.not_imp.mp hx
  let a := @AlgEquiv.restrictNormal_apply _ _ _ _ _ K hn g (⟨x, hx⟩ : K)
  have hmem : g x ∈ K := by
    rw [← a]
    exact Subtype.property _
  let u : K := ⟨x - g x, K.sub_mem hx hmem⟩
  have hune : u.val ≠ 0 := sub_ne_zero.mpr (Ne.symm hgx)
  have h2 : g * g ∈ H := (H.mul_mem_iff_of_index_two hH).2 (iff_of_false ht ht)
  have ht2 : g (g x) = x := (IntermediateField.mem_fixingSubgroup_iff K _).1 h2 x hx
  have hu : g u.val = -u.val := by
    change g (x - g x) = -(x - g x)
    rw [map_sub, ht2, neg_sub]
  have hfix (f : A ≃ₐ[ℚ] A) : f (u.val ^ 2) = u.val ^ 2 := by
    by_cases hf : f ∈ H
    · rw [map_pow, (IntermediateField.mem_fixingSubgroup_iff K f).1 hf _ u.property]
    · have hgf : g⁻¹ * f ∈ H := (H.mul_mem_iff_of_index_two hH).2
        (iff_of_false (mt H.inv_mem_iff.mp ht) hf)
      have he := (IntermediateField.mem_fixingSubgroup_iff K _).1 hgf _ u.property
      change g.symm (f u.val) = u.val at he
      have hfu : f u.val = g u.val := by
        exact (g.apply_symm_apply (f u.val)).symm.trans (congrArg g he)
      rw [map_pow, hfu, hu, neg_sq]
  obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ) (u.val ^ 2)).2 hfix)
  exact ⟨d, u, hune, hd.symm, hu⟩

#print axioms exists_generator

end

end H2QuadraticGenerator
