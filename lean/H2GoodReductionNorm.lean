import H2QuadraticNorm

/-! Lift surjectivity of quadratic norms through good reduction.
The lifting and doubling hypotheses expose the geometric inputs. -/
namespace H2GoodReductionNorm

open H2QuadraticNorm

noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Every Frobenius-fixed point has a norm preimage fixed by Frobenius squared
when the endomorphism \(1+F\) of geometric points is surjective. -/
theorem finite_field_norm_of_surjective
    (F : B →ₗ[ℤ] B) (hF : Function.Surjective ((LinearMap.id : B →ₗ[ℤ] B) + F))
    (y : Fixed F) : ∃ x : B, F (F x) = x ∧ x + F x = y.val := by
  obtain ⟨x, hx⟩ := hF y.val
  change x + F x = y.val at hx
  have hy : F y.val = y.val := sub_eq_zero.mp y.property
  have hh : F x + F (F x) = x + F x := by rw [← map_add, hx, hy]
  exact ⟨x, by rw [add_comm x (F x)] at hh; exact add_left_cancel hh, hx⟩

/-- Frobenius acts involutively on the points defined over the quadratic residue extension. -/
def residueDeck (F : B →ₗ[ℤ] B) : Fixed (F.comp F) →ₗ[ℤ] Fixed (F.comp F) :=
  (F.comp (Fixed (F.comp F)).subtype).codRestrict _ (fun x => by
    have hx : F (F x.val) = x.val := sub_eq_zero.mp x.property
    change F (F (F x.val)) - F x.val = 0
    rw [hx, sub_self])

theorem residueDeck_squared (F : B →ₗ[ℤ] B) (x : Fixed (F.comp F)) :
    residueDeck F (residueDeck F x) = x :=
  Subtype.ext (sub_eq_zero.mp x.property)

theorem residue_norm_surjective (F : B →ₗ[ℤ] B)
    (hF : Function.Surjective ((LinearMap.id : B →ₗ[ℤ] B) + F)) :
    Function.Surjective (normToFixed (residueDeck F) (residueDeck_squared F)) := by
  intro y
  have hy : F y.val.val = y.val.val :=
    congrArg Subtype.val (sub_eq_zero.mp y.property)
  obtain ⟨x, hx, hn⟩ := finite_field_norm_of_surjective F hF ⟨y.val.val, sub_eq_zero.mpr hy⟩
  exact ⟨⟨x, sub_eq_zero.mpr hx⟩, Subtype.ext (Subtype.ext hn)⟩

/-- A norm on the reduction quotient lifts when reduction is surjective and
doubling on the kernel is bijective. -/
theorem norm_surjective_of_reduction
    (σ : A →ₗ[ℤ] A) (τ : B →ₗ[ℤ] B) (r : A →ₗ[ℤ] B)
    (hσ : ∀ a, σ (σ a) = a) (hτ : ∀ b, τ (τ b) = b)
    (he : ∀ a, r (σ a) = τ (r a)) (hr : Function.Surjective r)
    (hn : Function.Surjective (normToFixed τ hτ))
    (hDouble : Function.Bijective (fun x : LinearMap.ker r => (2 : ℕ) • x)) :
    Function.Surjective (normToFixed σ hσ) := by
  intro y
  have hy : σ y.val = y.val := sub_eq_zero.mp y.property
  let z : Fixed τ := ⟨r y.val, sub_eq_zero.mpr ((he y.val).symm.trans (congrArg r hy))⟩
  obtain ⟨b, hb⟩ := hn z
  have hb' : b + τ b = r y.val := congrArg Subtype.val hb
  obtain ⟨a, ha⟩ := hr b
  let k := y.val - (a + σ a)
  have hk : r k = 0 := by
    change r (y.val - (a + σ a)) = 0
    rw [map_sub, map_add, he, ha, hb', sub_self]
  have hfix : σ k = k := by
    change σ (y.val - (a + σ a)) = _
    rw [map_sub, map_add, hy, hσ, add_comm (σ a) a]
  obtain ⟨c, hc⟩ := hDouble.surjective ⟨k, hk⟩
  have hc' : (2 : ℕ) • c.val = k := congrArg Subtype.val hc
  have hsc : r (σ c.val) = 0 := by rw [he, LinearMap.mem_ker.mp c.property, map_zero]
  have hcf : σ c.val = c.val := by
    let d : LinearMap.ker r := ⟨σ c.val, hsc⟩
    have hh : (2 : ℕ) • d = (2 : ℕ) • c := by
      apply Subtype.ext
      change (2 : ℕ) • σ c.val = (2 : ℕ) • c.val
      rw [← map_nsmul, hc', hfix]
    exact congrArg Subtype.val (hDouble.injective hh)
  refine ⟨a + c.val, Subtype.ext ?_⟩
  change (a + c.val) + σ (a + c.val) = y.val
  rw [map_add, hcf, add_add_add_comm, ← two_nsmul, hc']
  dsimp [k]
  abel

theorem norm_index_zero_of_surjective (σ : A →ₗ[ℤ] A) (hσ : ∀ a, σ (σ a) = a)
    (hN : Function.Surjective (normToFixed σ hσ)) :
    letI := normQuotientModule σ hσ
    Module.finrank (ZMod 2) (NormQuotient σ hσ) = 0 := by
  let := normQuotientModule σ hσ
  let Q := LinearMap.range (normToFixed σ hσ)
  have hz (x : NormQuotient σ hσ) : x = 0 := by
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero Q).mpr (hN y)
  let : Subsingleton (NormQuotient σ hσ) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact Module.finrank_zero_of_subsingleton

#print axioms finite_field_norm_of_surjective
#print axioms residue_norm_surjective
#print axioms norm_surjective_of_reduction
#print axioms norm_index_zero_of_surjective

end

end H2GoodReductionNorm

