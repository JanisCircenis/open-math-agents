import H2KummerRepresentation

/-! Identification of Galois-fixed geometric points with rational points. -/
namespace H2KummerFixedPoints

open H2KummerRepresentation
open WeierstrassCurve.Affine
open scoped Classical

noncomputable def rationalInclusion (E : WeierstrassCurve.Affine ℚ) :
    E.Point →+ E.galoisRepresentation :=
  Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ)

theorem rationalInclusion_injective (E : WeierstrassCurve.Affine ℚ) :
    Function.Injective (rationalInclusion E) :=
  Point.map_injective (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ))

theorem rationalInclusion_fixed (E : WeierstrassCurve.Affine ℚ) (P : E.Point) (g : GQ) :
    E.galoisRepresentation.ρ g (rationalInclusion E P) = rationalInclusion E P := by
  change Point.map (W' := E) g.toAlgHom
      (Point.map (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) P) = _
  have h : g.toAlgHom.comp (Algebra.ofId ℚ (AlgebraicClosure ℚ)) =
      Algebra.ofId ℚ (AlgebraicClosure ℚ) := Subsingleton.elim _ _
  exact (Point.map_map (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) g.toAlgHom P).trans
    (congrArg (fun j : ℚ →ₐ[ℚ] AlgebraicClosure ℚ => Point.map (W' := E) j P) h)

theorem fixed_iff_rational (E : WeierstrassCurve.Affine ℚ) (P : E.galoisRepresentation) :
    (∀ g : GQ, E.galoisRepresentation.ρ g P = P) ↔ P ∈ Set.range (rationalInclusion E) := by
  constructor
  · intro h
    have hc : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
      ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
    have hg : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hP =>
      have he (g : GQ) : g.toAlgHom x = x ∧ g.toAlgHom y = y := by
        have hh := h g
        change Point.some (g.toAlgHom x) (g.toAlgHom y) _ = Point.some x y _ at hh
        simpa only [Point.some.injEq] using hh
      obtain ⟨u, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 fun g => (he g).1
      obtain ⟨v, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 fun g => (he g).2
      have hp := (E.map_nonsingular (f := algebraMap ℚ (AlgebraicClosure ℚ))
        (algebraMap ℚ (AlgebraicClosure ℚ)).injective u v).1 hP
      exact ⟨Point.some u v hp, rfl⟩
  · rintro ⟨a, rfl⟩ g
    exact rationalInclusion_fixed E a g

#print axioms fixed_iff_rational

end H2KummerFixedPoints

