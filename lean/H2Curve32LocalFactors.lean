import H2Curve32Primary
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-! Local Euler polynomials for y² = x³ - x over ℚ. -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsDiscreteValuationRing WithZero Multiplicative
open scoped Polynomial

namespace H2Curve32LocalFactors

def curve32 (R : Type*) [Ring R] : WeierstrassCurve R := ⟨0,0,0,-1,0⟩

private theorem delta_eq (R : Type*) [CommRing R] : (curve32 R).Δ = (2 : R)^6 := by
  unfold curve32 WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

private theorem c4_eq (R : Type*) [CommRing R] : (curve32 R).c₄ = (2 : R)^4 * 3 := by
  unfold curve32 WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
  ring

abbrev Place := HeightOneSpectrum (𝓞 ℚ)

noncomputable abbrev rationalPrime (v : Place) : ℕ := Rat.HeightOneSpectrum.natGenerator v

local instance (v : Place) : Fact (rationalPrime v).Prime :=
  ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩

private abbrev K (v : Place) := v.adicCompletion ℚ
private noncomputable abbrev R (v : Place) := v.adicCompletionIntegers ℚ

private noncomputable abbrev w (v : Place) : Valuation (K v) ℤᵐ⁰ := Valued.v
private noncomputable abbrev w₀ (v : Place) : Valuation (K v) ℤᵐ⁰ :=
  valuation (K v) (maximalIdeal (R v))

private theorem w_equiv (v : Place) : (w₀ v).IsEquiv (w v) := by
  apply Valuation.isEquiv_iff_val_le_one.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    exact (adicCompletionIntegers.integers ℚ v).map_le_one a
  · intro hx
    obtain ⟨a, rfl⟩ := (adicCompletionIntegers.integers ℚ v).exists_of_le_one hx
    exact valuation_le_one (maximalIdeal (R v)) a

private theorem w_nat (v : Place) (n : ℕ) :
    w v (n : K v) = v.intValuation (n : 𝓞 ℚ) := by
  change Valued.v (n : K v) = _
  rw [← map_natCast (algebraMap (𝓞 ℚ) (K v))]
  exact (valuedAdicCompletion_eq_valuation (K := ℚ) (v := v) (n : 𝓞 ℚ)).trans
    (valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ))

private theorem w_nat_unit (v : Place) {n : ℕ} (h : ¬ rationalPrime v ∣ n) :
    w v (n : K v) = 1 := by
  rw [w_nat, v.intValuation_eq_one_iff]
  intro hn
  apply h
  apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).2
  let e := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toRingHom
  change (n : ℤ) ∈ v.asIdeal.map e
  rw [← map_natCast e]
  exact Ideal.mem_map_of_mem e hn

private theorem w_two (v : Place) (h : rationalPrime v = 2) :
    w v (2 : K v) = exp (-1 : ℤ) := by
  change w v ((2 : ℕ) : K v) = _
  rw [w_nat]
  apply v.intValuation_singleton (by norm_num)
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  let f := e.toRingHom
  have he : v.asIdeal.map f = Ideal.span {(2 : ℤ)} := by
    change v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) = _
    simpa [rationalPrime, h] using (Rat.HeightOneSpectrum.span_natGenerator v).symm
  have he' : (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}).map f = Ideal.span {(2 : ℤ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast f]
    rfl
  have hm := congrArg (Ideal.comap f) (he.trans he'.symm)
  rw [Ideal.comap_map_of_bijective f e.bijective,
    Ideal.comap_map_of_bijective f e.bijective] at hm
  exact hm

private theorem w_integral_delta (v : Place) (W : WeierstrassCurve (K v))
    [W.IsIntegral (R v)] : w v W.Δ ≤ 1 := by
  obtain ⟨d,hd⟩ := W.Δ_integral_of_isIntegral (R v)
  rw [← hd]
  exact (adicCompletionIntegers.integers ℚ v).map_le_one d

private theorem w_change_bad (v : Place) (h : rationalPrime v = 2)
    (C : WeierstrassCurve.VariableChange (K v)) [hI : (C • curve32 (K v)).IsIntegral (R v)] :
    w v (C • curve32 (K v)).Δ < 1 ∧ w v (C • curve32 (K v)).c₄ < 1 := by
  have h2 := w_two v h
  have h3 : w v (3 : K v) = 1 := w_nat_unit v (n := 3) (by rw [h]; decide)
  have hnon : w v (↑C.u⁻¹ : K v) ≠ 0 := (w v).ne_zero_iff.mpr (Units.ne_zero _)
  let j := log (w v (↑C.u⁻¹ : K v))
  have hj : w v (↑C.u⁻¹ : K v) = exp j := (exp_log hnon).symm
  have hd : w v (C • curve32 (K v)).Δ = exp (12*j - 6) := by
    rw [WeierstrassCurve.variableChange_Δ, delta_eq, map_mul, map_pow, map_pow, hj, h2,
      ← exp_nsmul, ← exp_nsmul, ← exp_add]
    congr 1
  have hc : w v (C • curve32 (K v)).c₄ = exp (4*j - 4) := by
    rw [WeierstrassCurve.variableChange_c₄, c4_eq, map_mul, map_mul, map_pow, map_pow, hj, h2, h3,
      mul_one, ← exp_nsmul, ← exp_nsmul, ← exp_add]
    congr 1
  have hle := w_integral_delta v (C • curve32 (K v))
  rw [hd, ← exp_zero, exp_le_exp] at hle
  rw [hd, hc, ← exp_zero, exp_lt_exp, exp_lt_exp]
  omega

private theorem baseChange_curve (v : Place) :
    (curve32 ℚ).baseChange (K v) = curve32 (K v) := by
  ext <;> simp [curve32, WeierstrassCurve.baseChange]

/-- At the rational prime 2, the actual Mathlib local polynomial is 1. -/
theorem localPolynomial_two (v : Place) (h : rationalPrime v = 2) :
    ((curve32 ℚ).baseChange (K v)).localPolynomial (R v) = 1 := by
  classical
  rw [baseChange_curve]
  let W := curve32 (K v)
  let C := (W.exists_isMinimal (R v)).choose
  have hmin : (C • W).IsMinimal (R v) := (W.exists_isMinimal (R v)).choose_spec
  have hbad := w_change_bad v h C
  have hadd : (W.minimal (R v)).HasAdditiveReduction (R v) := by
    change (C • W).HasAdditiveReduction (R v)
    let _ := hmin
    exact ⟨(w_equiv v).lt_one_iff_lt_one.mpr hbad.1,
      (w_equiv v).lt_one_iff_lt_one.mpr hbad.2⟩
  unfold WeierstrassCurve.localPolynomial
  have hnosplit : ¬ (W.minimal (R v)).HasSplitMultiplicativeReduction (R v) :=
    fun hs => (hadd.not_hasMultiplicativeReduction (R v)) hs.toHasMultiplicativeReduction
  rw [if_neg (hadd.not_hasGoodReduction (R v)), if_neg hnosplit,
    if_neg (hadd.not_hasMultiplicativeReduction (R v))]

/-- The factor indexed by the prime over 2 is the unit Dirichlet series. -/
theorem localEulerFactor_two (v : Place) (h : rationalPrime v = 2) :
    ((curve32 ℚ).baseChange (K v)).localEulerFactor (R v) = 1 := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [localPolynomial_two v h]
  have hi : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  simp [hi]

#print axioms localPolynomial_two
#print axioms localEulerFactor_two

/-- The residue field at a rational place is the field of size its rational prime. -/
noncomputable def residueEquiv (v : Place) :
    IsLocalRing.ResidueField (R v) ≃+* ZMod (rationalPrime v) := by
  letI : Fact (↑(Rat.HeightOneSpectrum.primesEquiv v) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  exact (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField

theorem residue_card (v : Place) :
    Nat.card (IsLocalRing.ResidueField (R v)) = rationalPrime v :=
  (Nat.card_congr (residueEquiv v).toEquiv).trans (Nat.card_zmod _)

private instance curve_integral (v : Place) : (curve32 (K v)).IsIntegral (R v) := by
  refine ⟨⟨curve32 (R v), ?_⟩⟩
  ext <;> simp [curve32, WeierstrassCurve.baseChange]

private theorem w_good (v : Place) (h : rationalPrime v ≠ 2) :
    w v (curve32 (K v)).Δ = 1 := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  have hn : ¬ rationalPrime v ∣ 2 := by
    intro hd
    exact h (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
  have ht : w v (2 : K v) = 1 := w_nat_unit v (n := 2) hn
  rw [delta_eq, map_pow, ht, one_pow]

private theorem w_minimal_good (v : Place) (h : rationalPrime v ≠ 2)
    (C : WeierstrassCurve.VariableChange (K v)) [hmin : (C • curve32 (K v)).IsMinimal (R v)] :
    w v (C • curve32 (K v)).Δ = 1 := by
  let W := C • curve32 (K v)
  have hC : C⁻¹ • W = curve32 (K v) := by
    simp [W, ← mul_smul]
  let _ : (C⁻¹ • W).IsIntegral (R v) := hC ▸ curve_integral v
  have hw : w₀ v (C⁻¹ • W).Δ = 1 := by
    rw [hC]
    exact (w_equiv v).eq_one_iff_eq_one.mpr (w_good v h)
  have hle : w₀ v W.Δ ≤ w₀ v (C⁻¹ • W).Δ := by
    rw [hw]
    exact (w_equiv v).le_one_iff_le_one.mpr (w_integral_delta v W)
  have hmax := (hmin.val_Δ_maximal).2 (j := C⁻¹)
    (show (C⁻¹ • W).IsIntegral (R v) from inferInstance)
  simp only [one_smul] at hmax
  have hL := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R v) W
  have hR := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R v) (C⁻¹ • W)
  have hcomp : WeierstrassCurve.valuation_Δ_aux (R v) W ≤
      WeierstrassCurve.valuation_Δ_aux (R v) (C⁻¹ • W) := by
    change (↑(WeierstrassCurve.valuation_Δ_aux (R v) W) : ℤᵐ⁰) ≤
      (↑(WeierstrassCurve.valuation_Δ_aux (R v) (C⁻¹ • W)) : ℤᵐ⁰)
    rwa [hL, hR]
  have hrev := hmax hcomp
  change (↑(WeierstrassCurve.valuation_Δ_aux (R v) (C⁻¹ • W)) : ℤᵐ⁰) ≤
    (↑(WeierstrassCurve.valuation_Δ_aux (R v) W) : ℤᵐ⁰) at hrev
  rw [hL, hR, hw] at hrev
  have hre : 1 ≤ w₀ v W.Δ := hrev
  exact (w_equiv v).eq_one_iff_eq_one.mp (le_antisymm (hw ▸ hle) hre)

/-- Away from 2, Mathlib's minimal equation has good reduction. -/
theorem localGood_of_ne_two (v : Place) (h : rationalPrime v ≠ 2) :
    (((curve32 ℚ).baseChange (K v)).minimal (R v)).HasGoodReduction (R v) := by
  rw [baseChange_curve]
  let W := curve32 (K v)
  let C := (W.exists_isMinimal (R v)).choose
  change (C • W).HasGoodReduction (R v)
  let _ := (W.exists_isMinimal (R v)).choose_spec
  exact ⟨(w_equiv v).eq_one_iff_eq_one.mpr (w_minimal_good v h C)⟩

#print axioms residue_card
#print axioms localGood_of_ne_two

private theorem integral_coeff_le (v : Place) (W : WeierstrassCurve (K v))
    [W.IsIntegral (R v)] :
    w v W.a₁ ≤ 1 ∧ w v W.a₃ ≤ 1 ∧ w v W.a₆ ≤ 1 := by
  obtain ⟨WI,hWI⟩ : ∃ WInt : WeierstrassCurve (R v), W = WInt.baseChange (K v) :=
    WeierstrassCurve.IsIntegral.integral
  subst W
  exact ⟨(adicCompletionIntegers.integers ℚ v).map_le_one WI.a₁,
    (adicCompletionIntegers.integers ℚ v).map_le_one WI.a₃,
    (adicCompletionIntegers.integers ℚ v).map_le_one WI.a₆⟩

private theorem odd_change_lifts (v : Place) (h : rationalPrime v ≠ 2)
    (C : WeierstrassCurve.VariableChange (K v)) [hmin : (C • curve32 (K v)).IsMinimal (R v)] :
    ∃ D : WeierstrassCurve.VariableChange (R v), D.map (algebraMap (R v) (K v)) = C := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  have hnot : ¬ rationalPrime v ∣ 2 := by
    intro hd
    exact h (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
  have h2 : w v (2 : K v) = 1 := w_nat_unit v (n := 2) hnot
  have hU12 := w_minimal_good v h C
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, w_good v h, mul_one] at hU12
  have hUi : w v (↑C.u⁻¹ : K v) = 1 := by
    rcases lt_trichotomy (w v (↑C.u⁻¹ : K v)) 1 with hh | hh | hh
    · have hlt := pow_lt_pow_left₀ hh zero_le (by decide : (12 : ℕ) ≠ 0)
      rw [hU12, one_pow] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact hh
    · have hlt := pow_lt_pow_left₀ hh zero_le_one (by decide : (12 : ℕ) ≠ 0)
      rw [hU12, one_pow] at hlt
      exact (lt_irrefl _ hlt).elim
  have hU : w v (↑C.u : K v) = 1 := by
    simpa [Units.val_inv_eq_inv_val] using hUi
  obtain ⟨ha1,ha3,ha6⟩ := integral_coeff_le v (C • curve32 (K v))
  have hs : w v C.s ≤ 1 := by
    have he : (C • curve32 (K v)).a₁ = ↑C.u⁻¹ * (2 * C.s) := by
      simp [WeierstrassCurve.variableChange_def, curve32]
    rwa [he, map_mul, map_mul, hUi, h2, one_mul, one_mul] at ha1
  have ht : w v C.t ≤ 1 := by
    have he : (C • curve32 (K v)).a₃ = (↑C.u⁻¹ : K v)^3 * (2 * C.t) := by
      simp [WeierstrassCurve.variableChange_def, curve32]
    rwa [he, map_mul, map_mul, map_pow, hUi, h2, one_pow, one_mul, one_mul] at ha3
  have ha6' : w v (C.r^3 - C.r - C.t^2) ≤ 1 := by
    have he : (C • curve32 (K v)).a₆ =
        (↑C.u⁻¹ : K v)^6 * (C.r^3 - C.r - C.t^2) := by
      simp [WeierstrassCurve.variableChange_def, curve32]
      ring
    rwa [he, map_mul, map_pow, hUi, one_pow, one_mul] at ha6
  have hr : w v C.r ≤ 1 := by
    by_contra hn
    have hgt : 1 < w v C.r := lt_of_not_ge hn
    have hpw : w v C.r < w v (C.r^3) := by
      rw [map_pow]
      exact lt_self_pow₀ hgt (by decide : 1 < (3 : ℕ))
    have hr3 : w v (C.r^3 - C.r) = w v (C.r^3) := by
      rw [sub_eq_add_neg, (w v).map_add_of_distinct_val (by simpa using hpw.ne'), Valuation.map_neg,
        max_eq_left hpw.le]
    have ht2 : w v (C.t^2) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ zero_le ht
    have hstrict : w v (C.t^2) < w v (C.r^3-C.r) := by rw [hr3]; exact ht2.trans_lt (hgt.trans hpw)
    have hval : w v (C.r^3-C.r-C.t^2) = w v (C.r^3-C.r) := by
      rw [sub_eq_add_neg, (w v).map_add_of_distinct_val (by simpa using hstrict.ne'),
        Valuation.map_neg, max_eq_left hstrict.le]
    rw [hval, hr3] at ha6'
    exact (hgt.trans hpw).not_ge ha6'
  let u : (R v)ˣ :=
    ⟨⟨↑C.u,hU.le⟩,⟨↑C.u⁻¹,hUi.le⟩,
      Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩
  let D : WeierstrassCurve.VariableChange (R v) :=
    ⟨u,⟨C.r,hr⟩,⟨C.s,hs⟩,⟨C.t,ht⟩⟩
  refine ⟨D,?_⟩
  ext <;> rfl

private theorem reduction_eq_mapped (v : Place) (h : rationalPrime v ≠ 2)
    (C : WeierstrassCurve.VariableChange (K v)) [hmin : (C • curve32 (K v)).IsMinimal (R v)] :
    ∃ D : WeierstrassCurve.VariableChange (ZMod (rationalPrime v)),
      ((C • curve32 (K v)).reduction (R v)).map (residueEquiv v).toRingHom =
        D • curve32 (ZMod (rationalPrime v)) := by
  obtain ⟨D,hD⟩ := odd_change_lifts v h C
  let W := C • curve32 (K v)
  let f := algebraMap (R v) (K v)
  have hf : (curve32 (R v)).map f = curve32 (K v) := by ext <;> simp [curve32]
  have hw : (D • curve32 (R v)).map f = W := by
    rw [← WeierstrassCurve.map_variableChange, hD, hf]
  have hi : W.integralModel (R v) = D • curve32 (R v) :=
    WeierstrassCurve.map_injective (IsFractionRing.injective (R v) (K v))
      ((W.baseChange_integralModel_eq (R v)).trans hw.symm)
  let e := (residueEquiv v).toRingHom.comp (IsLocalRing.residue (R v))
  refine ⟨D.map e,?_⟩
  change ((W.integralModel (R v)).map (IsLocalRing.residue (R v))).map _ = _
  rw [hi, WeierstrassCurve.map_map, ← WeierstrassCurve.map_variableChange]
  have he : (curve32 (R v)).map e = curve32 (ZMod (rationalPrime v)) := by
    ext <;> simp [curve32]
  rw [he]

#print axioms reduction_eq_mapped

private def pairChange {F : Type*} [Field F] (C : WeierstrassCurve.VariableChange F) :
    (F × F) ≃ (F × F) where
  toFun xy := ((C.u : F)^2 * xy.1 + C.r,
    (C.u : F)^3 * xy.2 + (C.u : F)^2 * C.s * xy.1 + C.t)
  invFun xy := ((xy.1 - C.r)/(C.u : F)^2,
    (xy.2 - C.s * (xy.1-C.r) - C.t)/(C.u : F)^3)
  left_inv xy := by
    have hu : (C.u : F) ≠ 0 := Units.ne_zero _
    ext <;> dsimp <;> field_simp <;> ring
  right_inv xy := by
    have hu : (C.u : F) ≠ 0 := Units.ne_zero _
    ext <;> dsimp <;> field_simp <;> ring

private theorem pairChange_equation {F : Type*} [Field F] (C : WeierstrassCurve.VariableChange F)
    (xy : F × F) :
    (C • curve32 F).toAffine.Equation xy.1 xy.2 ↔
      (curve32 F).toAffine.Equation (pairChange C xy).1 (pairChange C xy).2 := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := Units.ne_zero _
  simp only [pairChange, Equiv.coe_fn_mk, WeierstrassCurve.variableChange_def,
    curve32, Units.val_inv_eq_inv_val]
  constructor <;> intro he
  · field_simp at he
    linear_combination he
  · field_simp
    linear_combination he

private theorem calc_point_count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (curve32 (ZMod p)).toAffine.Point =
      ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card + 1) := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    norm_cast
    intro he
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp he
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  let _ : (curve32 (ZMod p)).IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).2 (isUnit_iff_ne_zero.mpr (by rw [delta_eq]; exact pow_ne_zero _ h2))
  rw [Nat.card_congr (curve32 (ZMod p)).toAffine.pointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p //
    (curve32 (ZMod p)).toAffine.Equation xy.1 xy.2}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  congr 1
  apply congrArg Finset.card
  ext xy
  simp [WeierstrassCurve.Affine.equation_iff, curve32, sub_eq_add_neg]

private theorem reduction_point_count (v : Place) (h : rationalPrime v ≠ 2) :
    Nat.card ((((curve32 ℚ).baseChange (K v)).minimal (R v)).reduction (R v)).toAffine.Point =
      ((Finset.univ.filter (fun xy : ZMod (rationalPrime v) × ZMod (rationalPrime v) =>
        xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card+1) := by
  let e := residueEquiv v
  let W := (curve32 ℚ).baseChange (K v)
  let W₀ := (W.minimal (R v)).reduction (R v)
  have hg := localGood_of_ne_two v h
  let _ : W₀.IsElliptic := (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R v)).1 hg
  have hd : ∃ D : WeierstrassCurve.VariableChange (ZMod (rationalPrime v)),
      W₀.map e.toRingHom = D • curve32 (ZMod (rationalPrime v)) := by
    let red (E : WeierstrassCurve (K v)) := (E.minimal (R v)).reduction (R v)
    change ∃ D, (red W).map e.toRingHom = D • curve32 (ZMod (rationalPrime v))
    rw [show W = curve32 (K v) from baseChange_curve v]
    let _ := ((curve32 (K v)).exists_isMinimal (R v)).choose_spec
    exact reduction_eq_mapped v h ((curve32 (K v)).exists_isMinimal (R v)).choose
  obtain ⟨D,hD⟩ := hd
  have h2 : (2 : ZMod (rationalPrime v)) ≠ 0 := by
    intro he
    have hp := Rat.HeightOneSpectrum.prime_natGenerator v
    exact h (((Nat.dvd_prime Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff (ZMod (rationalPrime v)) (rationalPrime v) 2).mp he)).resolve_left hp.ne_one)
  let _ : (curve32 (ZMod (rationalPrime v))).IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).2 (isUnit_iff_ne_zero.mpr (by rw [delta_eq]; exact pow_ne_zero _ h2))
  have hm := Nat.card_congr (W₀.toAffine.pointEquiv)
  have he := (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
    (p := fun xy => W₀.toAffine.Equation xy.1 xy.2)
    (q := fun xy => (D • curve32 (ZMod (rationalPrime v))).toAffine.Equation xy.1 xy.2) (fun xy => by
      rw [← hD]
      exact (WeierstrassCurve.Affine.map_equation W₀.toAffine e.injective xy.1 xy.2).symm)
  have hd' := (pairChange D).subtypeEquiv
    (p := fun xy => (D • curve32 (ZMod (rationalPrime v))).toAffine.Equation xy.1 xy.2)
    (q := fun xy => (curve32 (ZMod (rationalPrime v))).toAffine.Equation xy.1 xy.2)
    (pairChange_equation D)
  exact hm.trans ((Nat.card_congr (he.trans hd').optionCongr).trans
    ((Nat.card_congr (curve32 (ZMod (rationalPrime v))).toAffine.pointEquiv).symm.trans
      (calc_point_count h)))

/-- Away from 2, the actual local polynomial uses the point count of y²=x³−x over ZMod p. -/
theorem localPolynomial_odd (v : Place) (h : rationalPrime v ≠ 2) :
    ((curve32 ℚ).baseChange (K v)).localPolynomial (R v) =
      1 - Polynomial.C (H2Curve32Split.traceAt (rationalPrime v)) * Polynomial.X +
      Polynomial.C ((rationalPrime v : ℕ) : ℤ) * Polynomial.X^2 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos (localGood_of_ne_two v h),residue_card,reduction_point_count v h]
  have he : ((rationalPrime v : ℕ) : ℤ) + 1 -
      ((Finset.univ.filter (fun xy : ZMod (rationalPrime v) × ZMod (rationalPrime v) =>
        xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card + 1 : ℕ) =
      H2Curve32Split.traceAt (rationalPrime v) := by
    unfold H2Curve32Split.traceAt
    push_cast
    ring
  rw [he]

#print axioms localPolynomial_odd

end H2Curve32LocalFactors
