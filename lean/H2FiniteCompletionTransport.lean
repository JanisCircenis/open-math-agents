import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! Transporting finite completions along isomorphisms of global fields. -/
namespace H2FiniteCompletion

open IsDedekindDomain NumberField WithZero Filter
open MonoidWithZeroHom.ValueGroup₀
open IsDedekindDomain.HeightOneSpectrum
open scoped Valued Topology

noncomputable section

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
  (e : F ≃+* L) (v : HeightOneSpectrum (𝓞 F))

private abbrev eInt : 𝓞 F ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e

/-- The prime obtained by transporting the lower prime through the isomorphism. -/
def transport : HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.equivOfRingEquiv (eInt e) v

omit [NumberField F] [NumberField L] in
theorem transport_asIdeal :
    (transport e v).asIdeal = v.asIdeal.map (eInt e) :=
  Ideal.comap_symm _

private def idealMulEquiv : Ideal (𝓞 F) ≃* Ideal (𝓞 L) where
  toFun := Ideal.map (eInt e)
  invFun := Ideal.map (eInt e).symm
  left_inv I := by
    rw [← Ideal.comap_symm (eInt e), Ideal.map_comap_eq_self_of_equiv]
  right_inv I := by
    rw [← Ideal.comap_symm (eInt e).symm, RingEquiv.symm_symm,
      Ideal.map_comap_eq_self_of_equiv]
  map_mul' := Ideal.map_mul _

theorem intValuation_transport (x : 𝓞 F) :
    (transport e v).intValuation (eInt e x) = v.intValuation x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(transport e v).intValuation_eq_exp_neg_multiplicity (by simpa using hx),
    v.intValuation_eq_exp_neg_multiplicity hx, transport_asIdeal]
  have hspan : Ideal.map (eInt e) (Ideal.span {x}) = Ideal.span {eInt e x} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hspan]
  exact congrArg (fun n : ℕ => exp (-(n : ℤ)))
    (multiplicity_map_eq (a := v.asIdeal) (b := Ideal.span {x}) (idealMulEquiv e))

theorem valuation_transport (x : F) :
    (transport e v).valuation L (e x) = v.valuation F x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have he (y : 𝓞 F) : e (algebraMap (𝓞 F) F y) =
      algebraMap (𝓞 L) L (eInt e y) := rfl
  simp only [map_div₀, he, valuation_of_algebraMap, intValuation_transport]

#print axioms valuation_transport

private theorem continuous_congr (w : HeightOneSpectrum (𝓞 L))
    (h : ∀ x : F, w.valuation L (e x) = v.valuation F x) :
    Continuous (WithVal.congr (v.valuation F) (w.valuation L) e) := by
  let f := WithVal.congr (v.valuation F) (w.valuation L) e
  apply (uniformContinuous_of_continuousAt_zero f ?_).continuous
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  let ν : Valuation (WithVal (v.valuation F)) ℤᵐ⁰ := Valued.v
  have hs : Function.Surjective ν :=
    (v.valuation_surjective F).comp (WithVal.equiv (v.valuation F)).surjective
  let μ : Valuation (WithVal (w.valuation L)) ℤᵐ⁰ := Valued.v
  have hh (x : WithVal (v.valuation F)) : μ (f x) = ν x := h x.ofVal
  obtain ⟨x, hx⟩ := hs (embedding γ.val)
  have hne : ν.restrict x ≠ 0 := by
    intro hz
    have hz' := congrArg embedding hz
    rw [Valuation.embedding_restrict, map_zero, hx] at hz'
    exact γ.ne_zero (by simpa using hz')
  refine ⟨Units.mk0 (ν.restrict x) hne, trivial, fun y hy => ?_⟩
  change ν.restrict y < ν.restrict x at hy
  change μ.restrict (f y) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hh, ← hx]
  rwa [Valuation.restrict_lt_iff_lt_embedding, Valuation.embedding_restrict] at hy

/-- An isomorphism carrying the source prime to the target prime extends to
a ring equivalence of their adic completions. -/
def completionEquiv : v.adicCompletion F ≃+* (transport e v).adicCompletion L :=
  (adicCompletion.equiv F v).trans
    ((UniformSpace.Completion.mapRingEquiv _
      (continuous_congr e v (transport e v) (valuation_transport e v))
      (continuous_congr e.symm (transport e v) v fun y => by
        simpa using (valuation_transport e v (e.symm y)).symm)).trans
      (adicCompletion.equiv L (transport e v)).symm)

theorem completionEquiv_algebraMap (x : F) :
    completionEquiv e v (algebraMap F (v.adicCompletion F) x) =
      algebraMap L ((transport e v).adicCompletion L) (e x) := by
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom
      (WithVal.congr (v.valuation F) ((transport e v).valuation L) e).toRingHom
      (continuous_congr e v (transport e v) (valuation_transport e v))
      ((WithVal.toVal (v.valuation F) x : WithVal (v.valuation F)) :
        (v.valuation F).Completion) =
    ((WithVal.toVal ((transport e v).valuation L) (e x) :
        WithVal ((transport e v).valuation L)) : ((transport e v).valuation L).Completion)
  exact UniformSpace.Completion.mapRingHom_coe
    (f := (WithVal.congr (v.valuation F) ((transport e v).valuation L) e).toRingHom)
    (continuous_congr e v (transport e v) (valuation_transport e v))
    (WithVal.toVal (v.valuation F) x)

theorem continuous_completionEquiv :
    Continuous (completionEquiv e v) :=
  (adicCompletion.continuous_ofCompletion L (transport e v)).comp
    (UniformSpace.Completion.continuous_map.comp
      (adicCompletion.uniformEquiv F v).uniformContinuous_toFun.continuous)

#print axioms completionEquiv_algebraMap

end

end H2FiniteCompletion
