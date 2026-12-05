import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.Torsion

/-! Localizing a saturated subgroup and then dividing by the original subgroup. -/
namespace H2KummerLocalization

noncomputable section

open scoped TensorProduct

abbrev Powers := Submonoid.powers (2 : ℤ)
abbrev Dyadic := Localization Powers

noncomputable abbrev dyadicAddCommMonoid : AddCommMonoid Dyadic :=
  (inferInstance : CommSemiring Dyadic).toAddCommMonoid
noncomputable abbrev dyadicIntModule : Module ℤ Dyadic := Algebra.toModule

attribute [local instance] dyadicAddCommMonoid dyadicIntModule

noncomputable abbrev integers : Submodule ℤ Dyadic :=
  LinearMap.range (Algebra.linearMap ℤ Dyadic)

noncomputable abbrev dyadicQuotientModule : Module ℤ (Dyadic ⧸ integers) :=
  Submodule.Quotient.module integers

attribute [local instance] dyadicQuotientModule

local instance dyadicTensorModule (M : Type*) [AddCommGroup M] : Module ℤ (Dyadic ⊗[ℤ] M) :=
  TensorProduct.instModule

abbrev primary (P : Type*) [AddCommGroup P] :=
  (AddCommGroup.primaryComponent P 2).toIntSubmodule

theorem powers_surjective {P : Type*} [AddCommGroup P]
    (h : Function.Surjective fun a : P => (2 : ℕ) • a) (n : ℕ) :
    Function.Surjective fun a : P => (2 : ℕ) ^ n • a := by
  induction n with
  | zero => intro a; exact ⟨a, by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨b, hb⟩ := ih a
    obtain ⟨c, hc⟩ := h b
    change (2 : ℕ) ^ n • b = a at hb
    change (2 : ℕ) • c = b at hc
    exact ⟨c, by change (2 : ℕ) ^ (n + 1) • c = a; rw [pow_succ, mul_smul, hc, hb]⟩

private theorem int_two_pow_smul {P : Type*} [AddCommGroup P] (n : ℕ) (x : P) :
    (2 : ℤ) ^ n • x = (2 : ℕ) ^ n • x := by
  have h : (↑((2 : ℕ) ^ n) : ℤ) = (2 : ℤ) ^ n := by exact_mod_cast (rfl : (2 : ℕ) ^ n = _)
  rw [← h, natCast_zsmul]

variable {M P : Type*} [AddCommGroup M] [AddCommGroup P]

private theorem quotient_two_pow_bijective
    (hdiv : Function.Surjective fun a : P => (2 : ℕ) • a) (n : ℕ) :
    Function.Bijective fun a : P ⧸ primary P => (2 : ℕ) ^ n • a := by
  let T := primary P
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := T.mkQ_surjective a
    obtain ⟨y, rfl⟩ := T.mkQ_surjective b
    change (2 : ℕ) ^ n • T.mkQ x = (2 : ℕ) ^ n • T.mkQ y at hab
    rw [← map_nsmul, ← map_nsmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, ← nsmul_sub] at hab
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hab
    apply (Submodule.Quotient.eq T).2
    exact ⟨k + n, by rw [pow_add, mul_smul, hk]⟩
  · intro a
    obtain ⟨x, rfl⟩ := T.mkQ_surjective a
    obtain ⟨y, hy⟩ := powers_surjective hdiv n x
    change (2 : ℕ) ^ n • y = x at hy
    exact ⟨T.mkQ y, by change (2 : ℕ) ^ n • T.mkQ y = T.mkQ x; rw [← map_nsmul, hy]⟩

private theorem localized (f : M →ₗ[ℤ] P) (hf : Function.Injective f)
    (hsat : ∀ a : P, ∃ (n : ℕ) (m : M), (2 : ℕ) ^ n • a = f m)
    (hdiv : Function.Surjective fun a : P => (2 : ℕ) • a) :
    IsLocalizedModule Powers ((primary P).mkQ.comp f) := by
  let T := primary P
  constructor
  · intro s
    obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.property
    rw [Module.End.isUnit_iff]
    change Function.Bijective fun a : P ⧸ primary P => s.val • a
    simp only [← hn, int_two_pow_smul]
    exact quotient_two_pow_bijective hdiv n
  · intro a
    obtain ⟨x, rfl⟩ := T.mkQ_surjective a
    obtain ⟨n, m, hm⟩ := hsat x
    refine ⟨(m, ⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩), ?_⟩
    change (2 : ℤ) ^ n • T.mkQ x = T.mkQ (f m)
    rw [int_two_pow_smul, ← map_nsmul, hm]
  · intro a b hab
    change T.mkQ (f a) = T.mkQ (f b) at hab
    have ht := (Submodule.Quotient.eq T).1 hab
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp ht
    refine ⟨⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩, ?_⟩
    change (2 : ℤ) ^ n • a = (2 : ℤ) ^ n • b
    rw [int_two_pow_smul, int_two_pow_smul]
    apply hf
    rw [map_nsmul, map_nsmul, ← sub_eq_zero, ← nsmul_sub]
    exact hn

private theorem tensor_integer_range (M : Type*) [AddCommGroup M] :
    LinearMap.range (TensorProduct.map integers.subtype (LinearMap.id : M →ₗ[ℤ] M)) =
      LinearMap.range (TensorProduct.mk ℤ Dyadic M 1) := by
  let f := TensorProduct.map integers.subtype (LinearMap.id : M →ₗ[ℤ] M)
  let g := TensorProduct.mk ℤ Dyadic M 1
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change f x ∈ LinearMap.range g
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a x =>
      obtain ⟨n, hn⟩ := a.property
      refine ⟨n • x, ?_⟩
      change 1 ⊗ₜ[ℤ] (n • x) = f (a ⊗ₜ[ℤ] x)
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change 1 ⊗ₜ[ℤ] (n • x) = a.val ⊗ₜ[ℤ] x
      change (algebraMap ℤ Dyadic) n = a.val at hn
      rw [← hn, Algebra.algebraMap_eq_smul_one]
      let r : Dyadic →ₗ[ℤ] Dyadic ⊗[ℤ] M := (TensorProduct.mk ℤ Dyadic M).flip x
      change g (n • x) = r (dyadicIntModule.smul n 1)
      exact (g.map_smul n x).trans (r.map_smul n 1).symm
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨x, rfl⟩
    let a : integers := ⟨1, ⟨1, map_one (algebraMap ℤ Dyadic)⟩⟩
    exact ⟨a ⊗ₜ[ℤ] x, by change f (a ⊗ₜ[ℤ] x) = g x; rw [TensorProduct.map_tmul]; rfl⟩

/-- A saturated, geometrically divisible group modulo its original subgroup
and primary torsion is the original group tensored with the dyadic quotient. -/
noncomputable def tensorEquiv (f : M →ₗ[ℤ] P) (hf : Function.Injective f)
    (hsat : ∀ a : P, ∃ (n : ℕ) (m : M), (2 : ℕ) ^ n • a = f m)
    (hdiv : Function.Surjective fun a : P => (2 : ℕ) • a) :
    M ⊗[ℤ] (Dyadic ⧸ integers) ≃ₗ[ℤ] P ⧸ (primary P ⊔ LinearMap.range f) := by
  let T := primary P
  let j := T.mkQ.comp f
  let g := TensorProduct.mk ℤ Dyadic M 1
  haveI : IsLocalizedModule Powers j := localized f hf hsat hdiv
  haveI : IsLocalizedModule Powers g := by
    change IsLocalizedModule Powers (TensorProduct.mk ℤ Dyadic M 1)
    exact IsLocalization.tensorProduct_isLocalizedModule (M := M) Powers Dyadic
  let e := IsLocalizedModule.linearEquiv Powers g j
  have he : (LinearMap.range g).map e.toLinearMap = LinearMap.range j := by
    rw [← LinearMap.range_comp]
    congr 1
    ext x
    exact IsLocalizedModule.linearEquiv_apply Powers g j x
  have hj : LinearMap.range j = (LinearMap.range f).map T.mkQ := LinearMap.range_comp _ _
  exact (TensorProduct.comm ℤ M (Dyadic ⧸ integers)).trans
    ((TensorProduct.quotientTensorEquiv M integers).trans
      ((Submodule.Quotient.equiv _ _ e ((tensor_integer_range M).symm ▸ (he.trans hj))).trans
        (Submodule.quotientQuotientEquivQuotientSup T (LinearMap.range f))))

#print axioms tensorEquiv

end

end H2KummerLocalization

