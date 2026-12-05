import H2QuadraticCorestriction

/-! Local coboundary conditions for quadratic restriction and corestriction. -/
namespace H2QuadraticLocal

set_option linter.unusedSectionVars false

open H2KummerCocycle H2QuadraticRestriction H2QuadraticCorestriction

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group D]
  (X : TopRep ℤ G) (H : Subgroup G) (φ : D →* G)

private theorem rho_mul (g k : G) (x : X) :
    X.ρ (g * k) x = X.ρ g (X.ρ k x) :=
  DFunLike.congr_fun (map_mul X.ρ g k) x

private theorem rho_one (x : X) : X.ρ (1 : G) x = x :=
  DFunLike.congr_fun (map_one X.ρ) x

/-- A cocycle is a local coboundary after pullback along the local group map. -/
def Local (c : Cocycles X) : Prop :=
  ∃ a : X, ∀ d : D, c.val (φ d) = X.ρ (φ d) a - a

/-- Above a local group map, test each conjugate on the pullback of the
quadratic subgroup. Including all conjugates makes the condition
independent of the choice of coset representatives. -/
def LocalAbove (c : Cocycles (TopRep.res H.subtype X)) : Prop :=
  ∀ k : G, ∃ a : X, ∀ (d : D) (hd : k⁻¹ * φ d * k ∈ H),
    c.val ⟨k⁻¹ * φ d * k, hd⟩ = X.ρ (k⁻¹ * φ d * k) a - a

theorem localAbove_restrict (c : Cocycles X)
    (b : Cocycles (TopRep.res H.subtype X))
    (hb : ∀ h : H, b.val h = c.val h.val) (hc : Local X φ c) :
    LocalAbove X H φ b := by
  obtain ⟨a, ha⟩ := hc
  intro k
  refine ⟨X.ρ k⁻¹ (a + c.val k), fun d hd => ?_⟩
  rw [hb]
  let g := φ d
  let j := k⁻¹ * g * k
  have hj : k * j = g * k := by simp [j, ← mul_assoc]
  have h := c.property k j
  rw [hj, c.property g k, ha d] at h
  have hh := congrArg (fun x : X => X.ρ k⁻¹ x) h
  simp only [map_add, map_sub, ← rho_mul X, inv_mul_cancel, rho_one] at hh
  change c.val j = X.ρ j (X.ρ k⁻¹ (a + c.val k)) - X.ρ k⁻¹ (a + c.val k)
  rw [← rho_mul, show j * k⁻¹ = k⁻¹ * g by simp [j, mul_assoc], map_add, map_add]
  apply eq_sub_of_add_eq
  calc
    c.val j + (X.ρ k⁻¹ a + X.ρ k⁻¹ (c.val k)) =
        (X.ρ k⁻¹ (c.val k) + c.val j) + X.ρ k⁻¹ a := by abel
    _ = _ := by rw [← hh]; abel

private theorem witness_one (c : Cocycles (TopRep.res H.subtype X))
    (hc : LocalAbove X H φ c) :
    ∃ a : X, ∀ (d : D) (hd : φ d ∈ H),
      c.val ⟨φ d, hd⟩ = X.ρ (φ d) a - a := by
  obtain ⟨a, ha⟩ := hc 1
  refine ⟨a, fun d hd => ?_⟩
  have hd' : (1 : G)⁻¹ * φ d * 1 ∈ H := by simpa using hd
  simpa using ha d hd'

private theorem local_corestrict_split (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (c : Cocycles (TopRep.res H.subtype X))
    (hSplit : ∀ d : D, φ d ∈ H) (hc : LocalAbove X H φ c) :
    Local X φ (corestrictCocycles H hH t ht X hOpen c) := by
  obtain ⟨a, ha⟩ := witness_one X H φ c hc
  obtain ⟨b, hb⟩ := hc t
  refine ⟨a + X.ρ t b, fun d => ?_⟩
  rw [show (corestrictCocycles H hH t ht X hOpen c).val (φ d) = _
    from corestrict_apply_mem H hH t ht X hOpen c ⟨φ d, hSplit d⟩]
  rw [ha, hb, map_sub, map_add, ← rho_mul, ← rho_mul,
    show t * (t⁻¹ * φ d * t) = φ d * t by simp [← mul_assoc]]
  abel

private theorem local_corestrict_nonsplit (hH : H.index = 2) (d₀ : D)
    (hd₀ : φ d₀ ∉ H) (hOpen : IsOpen (H : Set G))
    (c : Cocycles (TopRep.res H.subtype X)) (hc : LocalAbove X H φ c) :
    Local X φ (corestrictCocycles H hH (φ d₀) hd₀ X hOpen c) := by
  obtain ⟨a, ha⟩ := witness_one X H φ c hc
  refine ⟨a + X.ρ (φ d₀) a, fun d => ?_⟩
  by_cases hd : φ d ∈ H
  · have hconj : φ (d₀⁻¹ * d * d₀) ∈ H := by
      simpa only [map_mul, map_inv, inv_inv] using
        (H.normal_of_index_eq_two hH).conj_mem (φ d) hd (φ d₀)⁻¹
    have hh := ha (d₀⁻¹ * d * d₀) hconj
    have he : φ (d₀⁻¹ * d * d₀) = (φ d₀)⁻¹ * φ d * φ d₀ := by simp
    have hh' : c.val ⟨(φ d₀)⁻¹ * φ d * φ d₀, he ▸ hconj⟩ =
        X.ρ ((φ d₀)⁻¹ * φ d * φ d₀) a - a := by
      calc
        _ = c.val ⟨φ (d₀⁻¹ * d * d₀), hconj⟩ :=
          congrArg c.val (Subtype.ext he.symm)
        _ = _ := hh.trans (congrArg (fun g => X.ρ g a - a) he)
    rw [show (corestrictCocycles H hH (φ d₀) hd₀ X hOpen c).val (φ d) = _
      from corestrict_apply_mem H hH (φ d₀) hd₀ X hOpen c ⟨φ d, hd⟩]
    rw [ha, hh', map_sub, map_add, ← rho_mul, ← rho_mul,
      show φ d₀ * ((φ d₀)⁻¹ * φ d * φ d₀) = φ d * φ d₀ by simp [← mul_assoc]]
    abel
  · have hl : (φ d₀)⁻¹ * φ d ∈ H := (H.mul_mem_iff_of_index_two hH).2
      (iff_of_false (mt H.inv_mem_iff.mp hd₀) hd)
    have hr : φ d * φ d₀ ∈ H := (H.mul_mem_iff_of_index_two hH).2 (iff_of_false hd hd₀)
    rw [corestrict_apply_notMem H hH (φ d₀) hd₀ X hOpen c (φ d) hd hl hr]
    have h₁ : φ (d₀⁻¹ * d) ∈ H := by
      simpa only [map_mul, map_inv] using (H.mul_mem_iff_of_index_two hH).2
        (iff_of_false (mt H.inv_mem_iff.mp hd₀) hd)
    have h₂ : φ (d * d₀) ∈ H := by
      simpa only [map_mul] using (H.mul_mem_iff_of_index_two hH).2 (iff_of_false hd hd₀)
    have hp := ha _ h₁
    have hq := ha _ h₂
    have he : φ (d₀⁻¹ * d) = (φ d₀)⁻¹ * φ d := by simp
    have he' : φ (d * d₀) = φ d * φ d₀ := map_mul φ _ _
    have hp' : c.val ⟨_, hl⟩ = X.ρ ((φ d₀)⁻¹ * φ d) a - a := by
      calc
        _ = c.val ⟨φ (d₀⁻¹ * d), h₁⟩ := congrArg c.val (Subtype.ext he.symm)
        _ = _ := hp.trans (congrArg (fun g => X.ρ g a - a) he)
    have hq' : c.val ⟨_, hr⟩ = X.ρ (φ d * φ d₀) a - a := by
      calc
        _ = c.val ⟨φ (d * d₀), h₂⟩ := congrArg c.val (Subtype.ext he'.symm)
        _ = _ := hq.trans (congrArg (fun g => X.ρ g a - a) he')
    rw [hp', hq', map_sub, map_add, ← rho_mul, ← rho_mul,
      show φ d₀ * ((φ d₀)⁻¹ * φ d) = φ d by simp [← mul_assoc]]
    abel

/-- Corestriction preserves local triviality. The split case sums the two
witnesses and the nonsplit case uses the norm of the witness. -/
theorem local_corestrict (hH : H.index = 2) (t : G) (ht : t ∉ H)
    (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X)
    (c : Cocycles (TopRep.res H.subtype X)) (hc : LocalAbove X H φ c) :
    Local X φ (corestrictCocycles H hH t ht X hOpen c) := by
  classical
  by_cases hs : ∀ d, φ d ∈ H
  · exact local_corestrict_split X H φ hH t ht hOpen c hs hc
  · push Not at hs
    obtain ⟨d₀, hd₀⟩ := hs
    obtain ⟨a, ha⟩ := local_corestrict_nonsplit X H φ hH d₀ hd₀ hOpen c hc
    obtain ⟨b, hb⟩ := corestrict_change_rep H hH t (φ d₀) ht hd₀ X hOpen hX c
    refine ⟨a - b, fun d => ?_⟩
    have hh := congrArg (fun z : Cocycles X => z.val (φ d)) hb
    change (corestrictCocycles H hH (φ d₀) hd₀ X hOpen c).val (φ d) =
      (corestrictCocycles H hH t ht X hOpen c).val (φ d) + (X.ρ (φ d) b - b) at hh
    rw [ha] at hh
    rw [map_sub]
    exact (eq_sub_of_add_eq hh.symm).trans (by abel)

#print axioms localAbove_restrict
#print axioms local_corestrict

end H2QuadraticLocal

