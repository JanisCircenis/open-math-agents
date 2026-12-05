import H2QuadraticSelmer

/-! The deck norm on the quadratic local-test Selmer group. -/
namespace H2QuadraticSelmer

open CategoryTheory H2KummerCocycle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : TopRep ℤ G} (f : X ⟶ Y)
  {V : Type*} {D : V → Type*} [∀ v, Group (D v)] (φ : ∀ v, D v →* G)
  (H : Subgroup G) (hH : H.index = 2) (t : G) (ht : t ∉ H)
  (hOpen : IsOpen (H : Set G)) (hX : ContinuousOrbits X) (hY : ContinuousOrbits Y)

private noncomputable abbrev r := restrictSelmer f φ H hX
private noncomputable abbrev c := corestrictSelmer f φ H hH t ht hOpen hX hY
private abbrev Upper := ExtensionSelmer f φ H hX

/-- On a restricted cocycle the transfer is the sum of the cocycle and its
coset conjugate. Subtracting the identity isolates the deck action. -/
noncomputable def deck :
    Upper f φ H hX →ₗ[ℤ] Upper f φ H hX :=
  (r f φ H hX).comp (c f φ H hH t ht hOpen hX hY) - LinearMap.id

theorem restrict_corestrict_selmer (x : Upper f φ H hX) :
    r f φ H hX (c f φ H hH t ht hOpen hX hY x) =
      x + deck f φ H hH t ht hOpen hX hY x := by
  change _ = x + (_ - x)
  abel

theorem deck_restrict (x : BaseSelmer f φ hX) :
    deck f φ H hH t ht hOpen hX hY (r f φ H hX x) = r f φ H hX x := by
  change r f φ H hX (c f φ H hH t ht hOpen hX hY (r f φ H hX x)) - _ = _
  rw [corestrict_restrict_selmer, map_nsmul]
  change (2 : ℕ) • r f φ H hX x - r f φ H hX x = r f φ H hX x
  abel

theorem deck_involutive : Function.Involutive (deck f φ H hH t ht hOpen hX hY) := by
  intro x
  let σ := deck f φ H hH t ht hOpen hX hY
  let rx := r f φ H hX (c f φ H hH t ht hOpen hX hY x)
  change σ (rx - x) = x
  rw [map_sub]
  have h : σ rx = rx := deck_restrict f φ H hH t ht hOpen hX hY _
  rw [h]
  change rx - (rx - x) = x
  abel

#print axioms restrict_corestrict_selmer
#print axioms deck_involutive

end H2QuadraticSelmer

