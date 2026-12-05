import FormalConjectures.Wikipedia.HasseWeil
import H2WidthOneModularity
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
Test the rational-field reflection route in Left to Solve PR #150866.
The coefficient match and the Fricke eigenrelation are explicit hypotheses.
-/

open Filter Set MeasureTheory Complex CongruenceSubgroup UpperHalfPlane
open scoped Topology Real ModularForm CongruenceSubgroup

namespace H2FrickeMellinPort

local notation "twoPos" => (by decide : (0 : ℤ) < 2)

/-- Mathlib's weight-two Mellin functional equation, specialized to a
Fricke eigenrelation on the positive imaginary axis. The positive scale
`a` is the reciprocal of the level in the usual normalization. -/
theorem fricke_reflection {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hFricke : ∀ t : ℝ, 0 < t →
      (ModularForm.weakFEPair twoPos f).g t =
        (w * (a : ℂ)) * (ModularForm.weakFEPair twoPos f).f (a * t)) :
    let Z := fun s : ℂ =>
      Complex.exp (((-(Real.log a) / 2 : ℝ) : ℂ) * s) * ModularForm.Λ twoPos f s
    ∀ s : ℂ, Z s = (-w) * Z (2 - s) := by
  let P := ModularForm.weakFEPair twoPos f
  let b : ℂ := Real.log a
  let Z (s : ℂ) := Complex.exp (-b / 2 * s) * P.Λ s
  have hStrong : IsStrongFEPair P := CuspForm.isStrongFEPair twoPos f
  have hWeight : (P.k : ℂ) = 2 := by norm_num [P, ModularForm.weakFEPair]
  have hMultiplier : P.ε = -1 := by
    change Complex.I ^ (2 : ℤ) = -1
    norm_num [I_sq]
  have hMellin (s : ℂ) : P.symm.Λ s = w * (a : ℂ) * (a : ℂ) ^ (-s) * P.Λ s := by
    rw [hStrong.symm_Λ_eq, hStrong.Λ_eq]
    calc
      mellin P.g s =
          mellin (fun t : ℝ => (w * (a : ℂ)) • P.f (a * t)) s := by
        unfold mellin
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht' : P.g t = (w * (a : ℂ)) * P.f (a * t) := hFricke t ht
        simp only [ht', smul_eq_mul]
      _ = _ := by
        rw [mellin_const_smul, mellin_comp_mul_left P.f s ha]
        simp only [smul_eq_mul]
        ring
  have hFE (s : ℂ) : P.Λ (2 - s) = (-w) * ((a : ℂ) * (a : ℂ) ^ (-s)) * P.Λ s := by
    calc
      P.Λ (2 - s) = P.ε * P.symm.Λ s := by
        simpa only [hWeight, smul_eq_mul] using P.functional_equation s
      _ = _ := by rw [hMellin, hMultiplier]; ring
  have hPow (s : ℂ) : (a : ℂ) ^ (-s) = Complex.exp (-b * s) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log ha.le]
    congr 1
    dsimp [b]
    ring
  have hExp : (a : ℂ) = Complex.exp b := by
    rw [show b = (Real.log a : ℂ) from rfl, ← Complex.ofReal_exp, Real.exp_log ha]
  have hScale (s : ℂ) :
      Complex.exp (-b / 2 * (2 - s)) * ((a : ℂ) * (a : ℂ) ^ (-s)) =
        Complex.exp (-b / 2 * s) := by
    calc
      _ = Complex.exp ((-b / 2 * (2 - s)) + b + (-b * s)) := by
        rw [hPow, hExp, Complex.exp_add, Complex.exp_add, mul_assoc]
      _ = _ := by congr 1; ring
  have hZ (s : ℂ) : Z (2 - s) = (-w) * Z s := by
    dsimp [Z]
    rw [hFE, ← hScale s]
    ring
  dsimp only
  intro s
  have h := hZ (2 - s)
  rw [show (2 : ℂ) - (2 - s) = s by ring] at h
  simpa only [Z, P, b, ModularForm.Λ, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using h

/-- Matching the positive Fourier coefficients against the elliptic
Dirichlet coefficients identifies the two series where Mathlib's cusp-form
series theorem applies. -/
theorem modular_L_eq_on_right_half_plane
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L twoPos f s = E.LSeries s := by
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by
    convert hs using 1
    norm_num
  have hsum : HasSum (fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n / n ^ s)
      (ModularForm.L twoPos f s) := by
    simpa using CuspForm.hasSum_L twoPos f hs'
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have hterms :
      (fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n / n ^ s) =
        LSeries.term ((↑) ∘ E.LFunction) s := by
    funext n
    rw [LSeries.term_of_ne_zero' hs0]
    by_cases hn : n = 0
    · simp [hn, Complex.zero_cpow hs0]
    · simp only [hCoeff n hn, Function.comp_apply]
  rw [hterms] at hsum
  exact hsum.tsum_eq.symm

/-- Agreement on the right half-plane used by Mathlib propagates to the
punctured germ of every Hasse--Weil meromorphic continuation. -/
theorem continuation_eq_modular_germ
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) (x : ℂ) :
    L =ᶠ[𝓝[≠] x] ModularForm.L twoPos f := by
  let M := ModularForm.L twoPos f
  have hM : Meromorphic M := fun z => ((CuspForm.differentiable_L twoPos f).analyticAt z).meromorphicAt
  have hThree : meromorphicOrderAt (L - M) 3 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply Filter.eventually_of_mem (nhdsWithin_le_nhds ((Complex.isOpen_re_gt 2).mem_nhds (by norm_num)))
    intro s hs
    change (2 : ℝ) < s.re at hs
    exact sub_eq_zero.mpr ((hL.2 s (by linarith)).trans
      (modular_L_eq_on_right_half_plane E f hCoeff hs).symm)
  have hTop : meromorphicOrderAt (L - M) x = ⊤ := by
    by_contra hx
    exact (hL.1.sub hM).exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, hx⟩ 3 hThree
  exact (meromorphicOrderAt_eq_top_iff.mp hTop).mono fun s hs => sub_eq_zero.mp hs

#print axioms fricke_reflection
#print axioms modular_L_eq_on_right_half_plane
#print axioms continuation_eq_modular_germ

private theorem completion_eq_scaled_Λ {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (((-Real.log a / 2 - Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
        Complex.Gamma s * ModularForm.L twoPos f s =
      Complex.exp (((-Real.log a / 2 : ℝ) : ℂ) * s) * ModularForm.Λ twoPos f s := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := Real.two_pi_pos
  have hpCast : (2 * (Real.pi : ℂ)) = (p : ℂ) := by simp [p]
  have hGamma : Complex.Gammaℂ s =
      2 * Complex.exp (-(Real.log p : ℂ) * s) * Complex.Gamma s := by
    have hexponent : (Real.log p : ℂ) * (-s) = -(Real.log p : ℂ) * s := by ring
    rw [Complex.Gammaℂ_def, hpCast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le, hexponent]
  have hArg : (((-Real.log a / 2 - Real.log p : ℝ) : ℂ) * s) =
      ((-Real.log a / 2 : ℝ) : ℂ) * s + -(Real.log p : ℂ) * s := by
    push_cast
    ring
  change Complex.exp (((-Real.log a / 2 - Real.log p : ℝ) : ℂ) * s) *
    Complex.Gamma s * ModularForm.L twoPos f s = _
  rw [hArg, Complex.exp_add, ModularForm.L, hGamma]
  field_simp [Complex.exp_ne_zero, Complex.Gamma_ne_zero_of_re_pos hs]

/-- Rational-field specialization of the reflection required by PR #150866.
The ordinary L-series agreement is deduced from positive coefficients, and
any choice of meromorphic continuation has the same punctured germ. -/
theorem rational_reflection_of_modular_data
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hFricke : ∀ t : ℝ, 0 < t →
      (ModularForm.weakFEPair twoPos f).g t =
        (w * (a : ℂ)) * (ModularForm.weakFEPair twoPos f).f (a * t))
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ c : ℝ,
      let F := fun s : ℂ =>
        Complex.exp ((c : ℂ) * s) * Complex.Gamma s ^ Module.finrank ℚ ℚ * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * F (2 - s) := by
  let c : ℝ := -Real.log a / 2 - Real.log (2 * Real.pi)
  let F (s : ℂ) := Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
  let Z (s : ℂ) :=
    Complex.exp (((-Real.log a / 2 : ℝ) : ℂ) * s) * ModularForm.Λ twoPos f s
  let R (s : ℂ) := 2 - s
  have hCenter : R 1 = 1 := by norm_num [R]
  have hR : Tendsto R (𝓝[≠] (1 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    have hCont : Continuous R := continuous_const.sub continuous_id
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hAt : ContinuousAt R (1 : ℂ) := hCont.continuousAt
      simpa only [hCenter] using hAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s ≠ (1 : ℂ) at hs
      change R s ≠ 1
      intro he
      apply hs
      calc
        s = 2 - R s := by simp [R]
        _ = 1 := by rw [he]; norm_num
  have hPos : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    Filter.eventually_of_mem
      (nhdsWithin_le_nhds ((Complex.isOpen_re_gt 0).mem_nhds (by norm_num)))
      (fun _ hs => hs)
  have hGerm := continuation_eq_modular_germ E f hCoeff hL 1
  have hEq {s : ℂ} (hAgree : L s = ModularForm.L twoPos f s) (hRe : 0 < s.re) :
      F s = Z s := by
    dsimp [F, Z, c]
    rw [hAgree]
    exact completion_eq_scaled_Λ f a hRe
  have hReflection : ∀ s : ℂ, Z s = (-w) * Z (R s) :=
    fricke_reflection f ha hFricke
  refine ⟨c, ?_⟩
  simp only [Module.finrank_self, pow_one]
  change F =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => (-w) * F (R s))
  filter_upwards [hGerm, hR.eventually hGerm, hPos, hR.eventually hPos] with s hSame hSameR hp hpR
  calc
    F s = Z s := hEq hSame hp
    _ = (-w) * Z (R s) := hReflection s
    _ = (-w) * F (R s) := by rw [hEq hSameR hpR]

#print axioms rational_reflection_of_modular_data

/-- A weight-two Fricke slash eigenvector with the width-one curve coefficients
gives the exact signed reflection of every meromorphic continuation. -/
theorem signed_reflection_of_fricke_slash
    (E : WeierstrassCurve ℚ) {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    {w : ℂ}
    (hFricke : ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] H2WidthOneModularity.frickeMatrix N) =
      w • (⇑f : ℍ → ℂ))
    (hCoeff : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ c : ℝ,
      let F := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (-w) * F (2 - s) := by
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  simpa only [Module.finrank_self, pow_one] using rational_reflection_of_modular_data E f ha
    (H2WidthOneModularity.fricke_axis_of_slash f hFricke) hCoeff hL

#print axioms signed_reflection_of_fricke_slash

end H2FrickeMellinPort

