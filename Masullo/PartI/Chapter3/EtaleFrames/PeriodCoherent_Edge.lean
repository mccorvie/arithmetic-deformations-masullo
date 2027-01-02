module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Span

/-!
# The edge represented by a positive span

Paper: Complete I.3.5.3.1, pp. 102–103. Represent the composite of the inverse of the left leg and the right leg in the actual quasicategory.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}} {P A B : ChainAlgebra R}

/-- The vertex associated to a positive chain algebra. -/
@[expose] def vertex (A : ChainAlgebra R) : (TotalLoc.derivedAlgebras R).obj _⦋0⦌ :=
  (OperatorRealization.algebras R).app _ (nerveEquiv.symm A)

variable (l : P ⟶ A) (r : P ⟶ B)

theorem representative (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    ∃ z : Edge (vertex A) (vertex B), homMk z = span l r hl := by
  have := (TotalLoc.derivedAlgebras R).property
  exact homMk_surjective (X := (TotalLoc.derivedAlgebras R).obj) (x := vertex A) (y := vertex B)
      (span l r hl)

/-- A representative algebra edge of the localized span. -/
def edge (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) : Edge (vertex A) (vertex B) :=
  (representative l r hl).choose

theorem edge_class (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    homMk (edge l r hl) = span l r hl := (representative l r hl).choose_spec

theorem edge_equiv (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    (edge l r hl).IsEquivalence ↔ QuasiIso ((ChainAlgebra.evaluation R).map r) := by
  have := (TotalLoc.derivedAlgebras R).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, edge_class]
  exact span_iso l r hl

end Masullo.Complete.EInfinity.AlgebraRoof
