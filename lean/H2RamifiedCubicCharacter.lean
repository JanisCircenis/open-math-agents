import H2RamifiedCubic

/-! The discriminant character of a separable cubic over a finite field
records whether exactly one of its roots is rational. -/
namespace H2RamifiedNorm

open Polynomial Matrix

noncomputable section

private theorem fixed_count_sign (s : Equiv.Perm (Fin 3)) :
    (Fintype.card {i // s i = i}, (s.sign : ℤ)) = (0, 1) ∨
    (Fintype.card {i // s i = i}, (s.sign : ℤ)) = (1, -1) ∨
    (Fintype.card {i // s i = i}, (s.sign : ℤ)) = (3, 1) := by
  revert s
  decide

variable {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [Field Ω] [DecidableEq Ω] [Algebra F Ω]

omit [DecidableEq F] [DecidableEq Ω] in
private theorem mem_base_of_pow {x : Ω} (hx : x ^ Fintype.card F = x) :
    ∃ a : F, algebraMap F Ω a = x := by
  let q := Fintype.card F
  let p : Ω[X] := X ^ q - X
  let S := Finset.univ.map (⟨algebraMap F Ω, (algebraMap F Ω).injective⟩ : F ↪ Ω)
  have hn : p.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq Ω Fintype.one_lt_card
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero Ω Fintype.one_lt_card
  have hSr : ∀ a ∈ S, p.eval a = 0 := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    change p.eval ((algebraMap F Ω) b) = 0
    simp [p, q, ← map_pow, FiniteField.pow_card]
  have hroots : p.roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero hSr (by simp [S, hn, q]) hp
  have hmem : x ∈ p.roots :=
    (mem_roots hp).mpr (by simpa [p, IsRoot, q] using sub_eq_zero.mpr hx)
  rw [hroots] at hmem
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (show x ∈ S from hmem)
  exact ⟨a, ha⟩

private def vandermonde3 (r : Fin 3 → Ω) : Matrix (Fin 3) (Fin 3) Ω :=
  Matrix.of (fun i j => r i ^ j.val)

omit [DecidableEq Ω] in
private theorem det_vandermonde3 (u v w : Ω) :
    (vandermonde3 ![u,v,w]).det = -((u-v)*(u-w)*(v-w)) := by
  rw [Matrix.det_fin_three]
  simp [vandermonde3]
  ring

/-- The nonzero discriminant has quadratic character minus one exactly in
the one-root case. The other cases are zero and three roots. -/
theorem cubic_discriminant_character [IsAlgClosed Ω] {a b c : F}
    (hD : cubicDisc a b c ≠ 0) (h₂ : (2 : F) ≠ 0) :
    let n := Nat.card {x : F // (monicCubic a b c).IsRoot x}
    (n, quadraticChar F (cubicDisc a b c)) = (0, 1) ∨
    (n, quadraticChar F (cubicDisc a b c)) = (1, -1) ∨
    (n, quadraticChar F (cubicDisc a b c)) = (3, 1) := by
  classical
  let i := algebraMap F Ω
  let fr := FiniteField.frobeniusAlgHom F Ω
  obtain ⟨u,v,w,hf⟩ := cubic_factorization (i a) (i b) (i c)
  let r : Fin 3 → Ω := ![u,v,w]
  let D := (vandermonde3 r).det
  have hDsq : i (cubicDisc a b c) = D^2 := by
    dsimp [D,r]
    rw [det_vandermonde3, neg_sq, ← cubic_discriminant_of_factorization hf]
    simp [i, cubicDisc, map_ofNat]
  have hD₀ : D ≠ 0 := by
    intro h
    apply (map_ne_zero_iff i i.injective).mpr hD
    rw [hDsq, h, zero_pow (by decide : 2 ≠ 0)]
  have hprod : (u-v)*(u-w)*(v-w) ≠ 0 := by
    simpa [D,r,det_vandermonde3] using hD₀
  have huv : u ≠ v := by
    intro he
    exact hprod (by simp [he])
  have huw : u ≠ w := by
    intro he
    exact hprod (by simp [he])
  have hvw : v ≠ w := by
    intro he
    exact hprod (by simp [he])
  have hri : Function.Injective r := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp [r, huv, huw, hvw, Ne.symm huv, Ne.symm huw, Ne.symm hvw] at h ⊢
  let p := monicCubic (i a) (i b) (i c)
  have hval (x : Ω) : p.eval x = (x-u)*(x-v)*(x-w) := by
    change (monicCubic (i a) (i b) (i c)).eval x = _
    rw [hf]
    simp
  have hr_root (m : Fin 3) : p.eval (r m) = 0 := by
    rw [hval]
    fin_cases m <;> simp [r]
  have root_repr {x : Ω} (hx : p.eval x = 0) : ∃ m : Fin 3, r m = x := by
    rw [hval] at hx
    rcases mul_eq_zero.mp hx with hh | hh
    · rcases mul_eq_zero.mp hh with hu | hv
      · exact ⟨0, (sub_eq_zero.mp hu).symm⟩
      · exact ⟨1, (sub_eq_zero.mp hv).symm⟩
    · exact ⟨2, (sub_eq_zero.mp hh).symm⟩
  have hmap (z : Ω) : p.eval (fr z) = fr (p.eval z) := by
    simp [p, monicCubic, fr, i, map_add, map_mul, map_pow, AlgHom.commutes]
  have hm (n : Fin 3) : ∃ m : Fin 3, r m = fr (r n) :=
    root_repr (by rw [hmap, hr_root, map_zero])
  choose f hf' using hm
  have hfi : Function.Injective f := by
    intro x y he
    apply hri
    apply fr.injective
    change fr (r x) = fr (r y)
    rw [← hf', ← hf', he]
  let s : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have hfr (m : Fin 3) : fr (r m) = r (s m) := (hf' m).symm
  have hDfr : fr D = ((s.sign : ℤ) : Ω) * D := by
    change fr.toRingHom (vandermonde3 r).det = _
    rw [RingHom.map_det]
    have hm' : fr.toRingHom.mapMatrix (vandermonde3 r) =
        (vandermonde3 r).submatrix s id := by
      ext m n
      simp [vandermonde3, hfr]
    rw [hm', Matrix.det_permute]
  have hSquare : IsSquare (cubicDisc a b c) ↔ fr D = D := by
    constructor
    · rintro ⟨z, hz⟩
      have hh : (i z - D)*(i z + D) = 0 := by
        have hz' := congrArg i hz
        rw [hDsq, map_mul] at hz'
        linear_combination -hz'
      rcases mul_eq_zero.mp hh with he | he
      · rw [← sub_eq_zero.mp he]
        exact fr.commutes z
      · have hd : D = -i z := eq_neg_of_add_eq_zero_right he
        rw [hd, map_neg, fr.commutes]
    · intro he
      obtain ⟨z, hz⟩ := mem_base_of_pow (F := F)
        (by simpa only [fr, FiniteField.frobeniusAlgHom_apply] using he)
      refine ⟨z, i.injective ?_⟩
      rw [hDsq, map_mul, hz, pow_two]
  have hch (h₂ : (2 : F) ≠ 0) : quadraticChar F (cubicDisc a b c) = (s.sign : ℤ) := by
    rcases Int.units_eq_one_or (s.sign) with h | h
    · rw [h]
      apply (quadraticChar_one_iff_isSquare hD).mpr
      apply hSquare.mpr
      simpa [h] using hDfr
    · rw [h]
      apply quadraticChar_neg_one_iff_not_isSquare.mpr
      intro hs
      have he := hSquare.mp hs
      have hn : D = -D := by simpa [he, h] using hDfr
      have htwo : (2 : Ω) ≠ 0 := by
        exact (map_ne_zero_iff i i.injective).mpr h₂ |> fun h => by simpa only [map_ofNat] using h
      exact (mul_ne_zero htwo hD₀) (by linear_combination hn)
  have hval_map (z : F) : p.eval (i z) = i ((monicCubic a b c).eval z) := by
    simp [p, monicCubic, i, map_mul, map_add, map_pow]
  have hex (m : {m : Fin 3 // s m = m}) : ∃ z : F, i z = r m.val := by
    apply mem_base_of_pow (F := F)
    simpa only [fr, FiniteField.frobeniusAlgHom_apply, m.property] using hfr m.val
  choose z hz using hex
  let g : {m : Fin 3 // s m = m} → {x : F // (monicCubic a b c).IsRoot x} :=
    fun m => ⟨z m, i.injective (by rw [← hval_map, hz, hr_root, map_zero])⟩
  have hgi : Function.Injective g := by
    intro m n he
    apply Subtype.ext
    apply hri
    rw [← hz, ← hz, show z m = z n from congrArg Subtype.val he]
  have hgs : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := root_repr (by rw [hval_map, hx, map_zero])
    have hfix : s m = m := hri (by rw [← hfr, hm]; exact fr.commutes x)
    refine ⟨⟨m, hfix⟩, Subtype.ext (i.injective ?_)⟩
    exact (hz ⟨m,hfix⟩).trans hm
  have hc := Nat.card_eq_of_bijective g ⟨hgi, hgs⟩
  dsimp only
  rw [hch h₂, ← hc, Nat.card_eq_fintype_card]
  exact fixed_count_sign s

#print axioms cubic_discriminant_character

end

end H2RamifiedNorm
