import H2EllipticResidueNorm
import Mathlib.FieldTheory.Finite.Extension

/-! Quadratic residue-field points as Frobenius-squared fixed points. -/
namespace H2GoodReduction

open WeierstrassCurve.Affine H2QuadraticNorm H2GoodReductionNorm Polynomial

noncomputable section

variable {k₀ k₁ Ω : Type*} [Field k₀] [Fintype k₀] [Field k₁] [Fintype k₁]
  [Field Ω] [DecidableEq Ω] [Algebra k₀ k₁] [Algebra k₀ Ω] [Algebra k₁ Ω]
  [IsScalarTower k₀ k₁ Ω]

/-- Every element fixed by squared Frobenius belongs to the embedded
quadratic residue field. -/
theorem mem_quadratic_residue_of_pow (hdeg : Module.finrank k₀ k₁ = 2) {x : Ω}
    (hx : x ^ (Fintype.card k₀ ^ 2) = x) :
    ∃ a : k₁, algebraMap k₁ Ω a = x := by
  let q := Fintype.card k₀
  let p : Ω[X] := X ^ (q^2) - X
  have hcard : Fintype.card k₁ = q^2 := by rw [Module.card_eq_pow_finrank (K := k₀), hdeg]
  let S := Finset.univ.map (⟨algebraMap k₁ Ω, (algebraMap k₁ Ω).injective⟩ : k₁ ↪ Ω)
  have hn : p.natDegree = q^2 := FiniteField.X_pow_card_pow_sub_X_natDegree_eq Ω
    (by decide : (2 : ℕ) ≠ 0) Fintype.one_lt_card
  have hp : p ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero Ω
    (by decide : (2 : ℕ) ≠ 0) Fintype.one_lt_card
  have hSr : ∀ a ∈ S, p.eval a = 0 := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    change p.eval ((algebraMap k₁ Ω) b) = 0
    simp [p, ← map_pow, ← hcard, FiniteField.pow_card]
  have hroots : p.roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero hSr (by simp [S, hn, hcard]) hp
  have hmem : x ∈ p.roots :=
    (mem_roots hp).mpr (by simpa [p, IsRoot, q] using sub_eq_zero.mpr hx)
  rw [hroots] at hmem
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (show x ∈ S from hmem)
  exact ⟨a, ha⟩

/-- The nonidentity automorphism of a quadratic finite field extension is Frobenius. -/
theorem quadratic_residue_deck_eq_frobenius (hdeg : Module.finrank k₀ k₁ = 2)
    (τ : k₁ ≃ₐ[k₀] k₁) (hτ : τ ≠ 1) :
    τ = FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁ := by
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k₀ k₁).surjective τ
  change FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁ ^ i.val = τ at hi
  have hlt : i.val < 2 := hdeg ▸ i.isLt
  have hpos : i.val ≠ 0 := by
    intro h
    exact hτ (by rw [← hi, h, pow_zero])
  have hi1 : i.val = 1 := by omega
  rw [← hi, hi1, pow_one]

variable [DecidableEq k₁]

private abbrev embedPoint (W : WeierstrassCurve.Affine k₀) :=
  Point.map (W' := W) (IsScalarTower.toAlgHom k₀ k₁ Ω)

private theorem embed_frob (W : WeierstrassCurve.Affine k₀) (P : (W.baseChange k₁).Point) :
    embedPoint (Ω := Ω) W (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ k₁) P) =
      frobeniusPoints (Ω := Ω) W (embedPoint W P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.map (W' := W) (IsScalarTower.toAlgHom k₀ k₁ Ω)
      (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ k₁) (Point.some x y h)) =
        Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)
          (Point.map (W' := W) (IsScalarTower.toAlgHom k₀ k₁ Ω) (Point.some x y h))
    simp only [Point.map_some, Point.some.injEq, FiniteField.frobeniusAlgHom_apply,
      IsScalarTower.coe_toAlgHom', map_pow, and_self]

private theorem frob_squared_embed (W : WeierstrassCurve.Affine k₀)
    (hdeg : Module.finrank k₀ k₁ = 2) (P : (W.baseChange k₁).Point) :
    frobeniusPoints (Ω := Ω) W (frobeniusPoints (Ω := Ω) W (embedPoint W P)) =
      embedPoint W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hcard : Fintype.card k₁ = Fintype.card k₀^2 := by
      rw [Module.card_eq_pow_finrank (K := k₀), hdeg]
    change Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)
      (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)
        (Point.map (W' := W) (IsScalarTower.toAlgHom k₀ k₁ Ω) (Point.some x y h))) = _
    simp only [embedPoint, Point.map_some, Point.some.injEq, FiniteField.frobeniusAlgHom_apply,
      ← pow_mul, IsScalarTower.coe_toAlgHom', ← map_pow, ← pow_two, ← hcard, FiniteField.pow_card,
      and_self]

/-- The elliptic points over the quadratic residue extension are the
fixed points of squared Frobenius on the geometric special fibre. -/
def quadraticResiduePointEquiv (W : WeierstrassCurve.Affine k₀)
    (hdeg : Module.finrank k₀ k₁ = 2) :
    (W.baseChange k₁).Point ≃ₗ[ℤ]
      Fixed ((frobeniusPoints (Ω := Ω) W).comp (frobeniusPoints (Ω := Ω) W)) :=
  LinearEquiv.ofBijective ((embedPoint (Ω := Ω) W).toIntLinearMap.codRestrict _
    (fun P => by
      change frobeniusPoints (Ω := Ω) W (frobeniusPoints W (embedPoint W P)) - embedPoint W P = 0
      exact sub_eq_zero.mpr (frob_squared_embed W hdeg P))) ⟨by
    intro P Q h
    exact Point.map_injective _ (congrArg (fun z => z.val) h), by
    rintro ⟨P, hP⟩
    have hh := sub_eq_zero.mp hP
    cases P with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y h =>
      change Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω)
        (Point.map (W' := W) (FiniteField.frobeniusAlgHom k₀ Ω) (Point.some x y h)) =
          Point.some x y h at hh
      simp only [Point.map_some, Point.some.injEq, FiniteField.frobeniusAlgHom_apply,
        ← pow_mul, ← pow_two] at hh
      obtain ⟨a, ha⟩ := mem_quadratic_residue_of_pow (k₀ := k₀) (k₁ := k₁) hdeg hh.1
      obtain ⟨b, hb⟩ := mem_quadratic_residue_of_pow (k₀ := k₀) (k₁ := k₁) hdeg hh.2
      have h' : (W.baseChange k₁).Nonsingular a b := by
        apply (W.baseChange_nonsingular (IsScalarTower.toAlgHom k₀ k₁ Ω).injective a b).mp
        change (W.baseChange Ω).Nonsingular (algebraMap k₁ Ω a) (algebraMap k₁ Ω b)
        rwa [ha, hb]
      refine ⟨Point.some a b h', Subtype.ext ?_⟩
      change embedPoint (Ω := Ω) W (Point.some a b h') = Point.some x y h
      rw [embedPoint, Point.map_some]
      exact (Point.some.injEq ..).mpr ⟨ha, hb⟩⟩

/-- The residue deck action is carried to the action of geometric Frobenius. -/
theorem quadraticResiduePointEquiv_deck (W : WeierstrassCurve.Affine k₀)
    (hdeg : Module.finrank k₀ k₁ = 2) (τ : k₁ ≃ₐ[k₀] k₁) (hτ : τ ≠ 1)
    (P : (W.baseChange k₁).Point) :
    quadraticResiduePointEquiv (Ω := Ω) W hdeg (Point.map (W' := W) τ.toAlgHom P) =
      residueDeck (frobeniusPoints (Ω := Ω) W) (quadraticResiduePointEquiv W hdeg P) := by
  rw [quadratic_residue_deck_eq_frobenius hdeg τ hτ]
  apply Subtype.ext
  have hF : (FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁).toAlgHom =
      FiniteField.frobeniusAlgHom k₀ k₁ := by
    ext x
    change FiniteField.frobeniusAlgEquivOfAlgebraic k₀ k₁ x =
      FiniteField.frobeniusAlgHom k₀ k₁ x
    rw [FiniteField.frobeniusAlgHom_apply]
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic k₀ k₁) x
  rw [hF]
  exact embed_frob (Ω := Ω) W P

#print axioms quadraticResiduePointEquiv
#print axioms quadraticResiduePointEquiv_deck

end

end H2GoodReduction
