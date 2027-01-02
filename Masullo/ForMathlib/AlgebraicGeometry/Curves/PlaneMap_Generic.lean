module

public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitz
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

/-!
# Generic étaleness in characteristic zero

For a finite dominant morphism between smooth curves the extension of
residue fields at the generic point is finite and separable.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.PlaneMap

/-- In characteristic zero the map on differentials of a nonconstant map of
smooth proper curves is nonzero. -/
theorem differential_ne_zero {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [IsCurve k p] [IsCurve k q] [Smooth p] [Smooth q] [IsProper p] [IsProper q]
    (f : X ⟶ Y) (hf : f ≫ q = p) (hnc : ¬ ∃ y : Y, ∀ x : X, f.base x = y) :
    Scheme.Hom.relativeDifferentialsMap f q p (𝟙 (Spec (.of k))) (by simpa using hf) ≠ 0 := by
  have := isFinite_of_not_constant k p q f hf hnc
  apply ((genericallyEtale_tfae p q f hf).out 1 5).mpr
  refine ⟨isDominant_of_not_constant k p q f hnc, ?_⟩
  let x := genericPoint X
  let := (f.residueFieldMap x).hom.toAlgebra
  have h : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    (isClosed_asFiber_iff_finite_residueField f x).mp isClosed_singleton
  let u : k →+* Y.residueField (f x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫ Y.Γevaluation (f x)).hom
  have : CharZero (Y.residueField (f x)) := charZero_of_injective_ringHom u.injective
  exact ⟨h, inferInstance⟩

end Masullo.PlaneMap
