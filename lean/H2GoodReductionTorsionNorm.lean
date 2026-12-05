import H2GoodReductionNorm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

/-! A counting proof of the Frobenius norm on the prime-to-characteristic torsion. -/
namespace H2GoodReduction

noncomputable section

variable {A : Type*} [AddCommGroup A]

private theorem card_domain (f : A →+ A) (S : AddSubgroup A) :
    Nat.card (S.comap f) = Nat.card f.ker *
      Nat.card (((f.comp (S.comap f).subtype)).range) := by
  let r := f.comp (S.comap f).subtype
  let e : r.ker ≃ f.ker := {
    toFun x := ⟨x.val.val, x.property⟩
    invFun x := ⟨⟨x.val, by
      change f x.val ∈ S
      rw [x.property]
      exact S.zero_mem⟩, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change Nat.card (S.comap f) = Nat.card f.ker * Nat.card r.range
  rw [← Nat.card_congr e, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

/-- If an onto multiplication map has finite kernel, the image of an endomorphism
with finite kernel contains the torsion subgroup of that multiplication. -/
theorem torsion_surjective_of_finite_kernel (f g : A →+ A)
    (hfg : ∀ a, f (g a) = g (f a)) (hg : Function.Surjective g)
    [Finite f.ker] [Finite g.ker] (y : g.ker) :
    ∃ x : A, f x = y.val := by
  let S := f.ker.comap g
  let T := g.ker.comap f
  have hST : S = T := by
    ext x
    change f (g x) = 0 ↔ g (f x) = 0
    rw [hfg]
  let e : (g.comp S.subtype).range ≃ f.ker := {
    toFun z := ⟨z.val, by
      obtain ⟨x, hx⟩ := z.property
      change g x.val = z.val at hx
      rw [← hx]
      exact x.property⟩
    invFun z := ⟨z.val, by
      obtain ⟨x, hx⟩ := hg z.val
      exact ⟨⟨x, by change f (g x) = 0; rw [hx]; exact z.property⟩, hx⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hS : Nat.card S = Nat.card g.ker * Nat.card f.ker :=
    (card_domain g f.ker).trans (congrArg (Nat.card g.ker * ·) (Nat.card_congr e))
  let r := f.comp T.subtype
  have hT : Nat.card T = Nat.card f.ker * Nat.card r.range := card_domain f g.ker
  have heq : Nat.card r.range = Nat.card g.ker := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.ker))
    rw [← hT, ← hST, hS, Nat.mul_comm]
  let i : r.range → g.ker := fun z => ⟨z.val, by
    obtain ⟨x, hx⟩ := z.property
    change f x.val = z.val at hx
    rw [← hx]
    exact x.property⟩
  have hi : Function.Injective i := fun x z h => Subtype.ext (congrArg (fun z => z.val) h)
  obtain ⟨z, hz⟩ := ((Nat.bijective_iff_injective_and_card i).mpr ⟨hi, heq⟩).surjective y
  obtain ⟨x, hx⟩ := z.property
  have hxy : f x.val = y.val := hx.trans (congrArg Subtype.val hz)
  exact ⟨x.val, hxy⟩

private theorem finite_ker_comp (f g : A →+ A) [Finite f.ker] [Finite g.ker] :
    Finite (f.comp g).ker := by
  change Finite (f.ker.comap g)
  let r := g.comp (f.ker.comap g).subtype
  let i : r.range → f.ker := fun z => ⟨z.val, by
    obtain ⟨x, hx⟩ := z.property
    change g x.val = z.val at hx
    rw [← hx]
    exact x.property⟩
  have : Finite r.range := Finite.of_injective i (fun x z h => Subtype.ext (congrArg (fun z => z.val) h))
  apply Nat.finite_of_card_ne_zero
  rw [card_domain g f.ker]
  exact mul_ne_zero (Nat.card_pos (α := g.ker)).ne' (Nat.card_pos (α := r.range)).ne'

private def times (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' _ _ := nsmul_add _ _ _

private theorem finite_ker_times_pow_two [Finite (times (A := A) 2).ker] (j : ℕ) :
    Finite (times (A := A) (2^j)).ker := by
  induction j with
  | zero =>
    apply Finite.of_injective (fun _ => ())
    intro x y _
    have hx : (1 : ℕ) • x.val = 0 := x.property
    have hy : (1 : ℕ) • y.val = 0 := y.property
    exact Subtype.ext (by simpa only [one_nsmul] using hx.trans hy.symm)
  | succ j ih =>
    let := ih
    rw [show times (A := A) (2^(j+1)) = (times (2^j)).comp (times 2) by
      apply AddMonoidHom.ext
      intro x
      change ((2^j * 2 : ℕ) • x) = (2^j : ℕ) • ((2 : ℕ) • x)
      rw [← mul_nsmul, Nat.mul_comm]]
    exact finite_ker_comp _ _

private theorem surj_times_pow_two (h : Function.Surjective (times (A := A) 2)) (j : ℕ) :
    Function.Surjective (times (A := A) (2^j)) := by
  induction j with
  | zero => intro y; exact ⟨y, one_nsmul _⟩
  | succ j ih =>
    intro y
    obtain ⟨x, hx⟩ := ih y
    obtain ⟨z, hz⟩ := h x
    refine ⟨z, ?_⟩
    change (2^(j+1) : ℕ) • z = y
    have hz' : (2^j : ℕ) • ((2 : ℕ) • z) = y := by
      change times (2^j) (times 2 z) = y
      rw [hz]
      exact hx
    simpa only [← mul_nsmul, mul_comm, pow_succ] using hz'

open H2QuadraticNorm H2GoodReductionNorm

/-- Finite squared fixed subgroup and geometric division by two imply that
the Frobenius norm is onto. -/
theorem residue_norm_of_geometric_halving (F : A →ₗ[ℤ] A)
    [Finite (Fixed (F.comp F))]
    (hDouble : Function.Surjective (fun x : A => (2 : ℕ) • x))
    (hFinite : Finite {x : A // (2 : ℕ) • x = 0}) :
    Function.Surjective (normToFixed (residueDeck F) (residueDeck_squared F)) := by
  let : Finite (times (A := A) 2).ker := hFinite
  let f : A →+ A := ((LinearMap.id : A →ₗ[ℤ] A) + F).toAddMonoidHom
  have : Finite f.ker := Finite.of_injective (fun x : f.ker =>
    (⟨x.val, by
      have hh : x.val + F x.val = 0 := x.property
      have h := eq_neg_of_add_eq_zero_right hh
      change F (F x.val) - x.val = 0
      rw [h, map_neg, h, neg_neg, sub_self]⟩ : Fixed (F.comp F)))
    (fun x y h => Subtype.ext (congrArg (fun z => z.val) h))
  intro y
  have hy : F y.val.val = y.val.val := congrArg Subtype.val (sub_eq_zero.mp y.property)
  let n := Nat.card (Fixed (F.comp F))
  have hn : n ≠ 0 := (Nat.card_pos (α := Fixed (F.comp F))).ne'
  obtain ⟨j, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcard : n • y.val = 0 := by
    change (Multiplicative.ofAdd y.val) ^ Nat.card (Multiplicative (Fixed (F.comp F))) = 1
    exact pow_card_eq_one'
  have hy' : n • y.val.val = 0 := congrArg Subtype.val hcard
  let := finite_ker_times_pow_two (A := A) j
  have hz : (2^j : ℕ) • (m • y.val.val) = 0 := by
    rw [← mul_nsmul, Nat.mul_comm m, ← hnm]
    exact hy'
  obtain ⟨z, hz'⟩ := torsion_surjective_of_finite_kernel f (times (2^j))
    (fun x => f.map_nsmul (2^j) x) (surj_times_pow_two hDouble j) ⟨_, hz⟩
  obtain ⟨l, hl⟩ := hm
  let x := z - l • y.val.val
  have hnorm : x + F x = y.val.val := by
    change f x = y.val.val
    dsimp [x]
    rw [map_sub, hz', map_nsmul]
    change m • y.val.val - l • (y.val.val + F y.val.val) = _
    rw [hy, ← two_nsmul, ← mul_nsmul, hl]
    simp [add_nsmul, two_mul, add_comm]
  have hx : F (F x) = x := by
    have h := congrArg F hnorm
    rw [map_add, hy, ← hnorm, add_comm x (F x)] at h
    exact add_left_cancel h
  exact ⟨⟨x, sub_eq_zero.mpr hx⟩, Subtype.ext (Subtype.ext hnorm)⟩

#print axioms torsion_surjective_of_finite_kernel
#print axioms residue_norm_of_geometric_halving

end
end H2GoodReduction
