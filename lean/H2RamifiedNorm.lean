import H2GoodReductionNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finiteness

/-! The norm quotient when the reduction of the deck involution is trivial. -/
namespace H2RamifiedNorm

open H2QuadraticNorm

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev twice (B : Type*) [AddCommGroup B] : B →ₗ[ℤ] B :=
  (2 : ℕ) • (LinearMap.id : B →ₗ[ℤ] B)

abbrev ModTwo (B : Type*) [AddCommGroup B] :=
  B ⧸ LinearMap.range (twice B)

theorem twice_modTwo (b : ModTwo B) : (2 : ℕ) • b = 0 := by
  let q := (LinearMap.range (twice B)).mkQ
  obtain ⟨b, rfl⟩ := (LinearMap.range (twice B)).mkQ_surjective b
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨b, rfl⟩

instance modTwoModule : Module (ZMod 2) (ModTwo B) :=
  AddCommGroup.zmodModule twice_modTwo

variable (σ : A →ₗ[ℤ] A) (hσ : ∀ a, σ (σ a) = a) (r : A →ₗ[ℤ] B)
  (he : ∀ a, r (σ a) = r a)
  (hDouble : Function.Bijective (fun a : LinearMap.ker r => (2 : ℕ) • a))

include hσ he hDouble in
/-- The reduction of the fixed points is onto. Correct an arbitrary lift
by half its difference from its conjugate. -/
theorem fixed_reduction_surjective (hr : Function.Surjective r) :
    Function.Surjective (r.comp (Fixed σ).subtype) := by
  intro b
  obtain ⟨a, ha⟩ := hr b
  let d : LinearMap.ker r := ⟨σ a - a, by simp only [LinearMap.mem_ker, map_sub, he, sub_self]⟩
  obtain ⟨c, hc⟩ := hDouble.surjective d
  have hc' : (2 : ℕ) • c.val = σ a - a := congrArg Subtype.val hc
  let sc : LinearMap.ker r := ⟨σ c.val, by
    change r (σ c.val) = 0
    rw [he]
    exact c.property⟩
  have hsc : sc = -c := by
    apply hDouble.injective
    apply Subtype.ext
    change (2 : ℕ) • σ c.val = (2 : ℕ) • -c.val
    rw [← map_nsmul, smul_neg, hc', map_sub, hσ, neg_sub]
  have hsc' : σ c.val = -c.val := congrArg Subtype.val hsc
  have hf : σ (a + c.val) = a + c.val := by
    rw [map_add, hsc']
    calc
      _ = a + ((σ a - a) - c.val) := by abel
      _ = _ := by rw [← hc', two_nsmul]; abel
  exact ⟨⟨a + c.val, sub_eq_zero.mpr hf⟩, by
    change r (a + c.val) = b
    rw [map_add, ha, LinearMap.mem_ker.mp c.property, add_zero]⟩

include he hDouble in
/-- A fixed point is a norm exactly when its reduction is a double. -/
theorem mem_norm_range_iff (hr : Function.Surjective r) (y : Fixed σ) :
    y ∈ LinearMap.range (normToFixed σ hσ) ↔ r y.val ∈ LinearMap.range (twice B) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨r a, by change (2 : ℕ) • r a = r (a + σ a); rw [map_add, he, two_nsmul]⟩
  · rintro ⟨b, hb⟩
    change (2 : ℕ) • b = r y.val at hb
    obtain ⟨a, ha⟩ := hr b
    let d : LinearMap.ker r := ⟨y.val - (a + σ a), by
      change r (y.val - (a + σ a)) = 0
      rw [map_sub, map_add, he, ha, ← two_nsmul, hb, sub_self]⟩
    have hy : σ y.val = y.val := sub_eq_zero.mp y.property
    have hd : σ d.val = d.val := by
      change σ (y.val - (a + σ a)) = y.val - (a + σ a)
      rw [map_sub, map_add, hy, hσ, add_comm (σ a) a]
    obtain ⟨c, hc⟩ := hDouble.surjective d
    have hc' : (2 : ℕ) • c.val = d.val := congrArg Subtype.val hc
    let sc : LinearMap.ker r := ⟨σ c.val, by
      change r (σ c.val) = 0
      rw [he]
      exact c.property⟩
    have hsc : sc = c := by
      apply hDouble.injective
      apply Subtype.ext
      change (2 : ℕ) • σ c.val = (2 : ℕ) • c.val
      rw [← map_nsmul, hc', hd]
    have hsc' : σ c.val = c.val := congrArg Subtype.val hsc
    refine ⟨a + c.val, Subtype.ext ?_⟩
    change (a + c.val) + σ (a + c.val) = y.val
    rw [map_add, hsc', add_add_add_comm, ← two_nsmul, hc']
    dsimp [d]
    abel

/-- For a totally ramified quadratic extension of odd residue characteristic,
the local norm quotient is the residue point group modulo doubling. -/
def normQuotientEquivModTwo (hr : Function.Surjective r) :
    letI := normQuotientModule σ hσ
    NormQuotient σ hσ ≃ₗ[ZMod 2] ModTwo B := by
  letI := normQuotientModule σ hσ
  let f := (LinearMap.range (twice B)).mkQ.comp (r.comp (Fixed σ).subtype)
  have hk : LinearMap.ker f = LinearMap.range (normToFixed σ hσ) := by
    ext y
    rw [LinearMap.mem_ker]
    change (LinearMap.range (twice B)).mkQ (r y.val) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (mem_norm_range_iff σ hσ r he hDouble hr y).symm
  have hs : Function.Surjective f :=
    (LinearMap.range (twice B)).mkQ_surjective.comp
      (fixed_reduction_surjective σ hσ r he hDouble hr)
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)
  exact LinearEquiv.ofBijective (e.toAddEquiv.toAddMonoidHom.toZModLinearMap 2) e.bijective

/-- The size of a finite group modulo doubling is the size of its two-torsion. -/
theorem card_modTwo_eq [Finite B] :
    Nat.card (ModTwo B) = Nat.card (LinearMap.ker (twice B)) := by
  let f := (twice B).toAddMonoidHom
  have he : Nat.card (LinearMap.range (twice B)) = Nat.card f.range := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl B) (fun _ => Iff.rfl)
  have hk : Nat.card (LinearMap.ker (twice B)) = Nat.card f.ker := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl B) (fun _ => Iff.rfl)
  have hc : Nat.card (LinearMap.ker (twice B)) * Nat.card (LinearMap.range (twice B)) = Nat.card B := by
    rw [he, hk, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hq : Nat.card (LinearMap.range (twice B)) * Nat.card (ModTwo B) = Nat.card B :=
    AddSubgroup.card_mul_index (LinearMap.range (twice B)).toAddSubgroup
  have hp : 0 < Nat.card (LinearMap.range (twice B)) := by
    let : Finite (LinearMap.range (twice B)) := Finite.of_injective _ Subtype.val_injective
    let : Nonempty (LinearMap.range (twice B)) := ⟨0⟩
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hp
  exact hq.trans (hc.symm.trans (Nat.mul_comm _ _))

theorem pow_finrank_modTwo_eq [Finite B] :
    2 ^ Module.finrank (ZMod 2) (ModTwo B) = Nat.card (LinearMap.ker (twice B)) := by
  let := Fintype.ofFinite B
  have := Finite.of_surjective _ (LinearMap.range (twice B)).mkQ_surjective
  let := Fintype.ofFinite (ModTwo B)
  rw [← card_modTwo_eq, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

#print axioms normQuotientEquivModTwo
#print axioms pow_finrank_modTwo_eq

end

end H2RamifiedNorm
