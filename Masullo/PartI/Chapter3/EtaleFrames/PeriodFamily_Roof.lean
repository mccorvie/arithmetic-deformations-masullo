module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Evaluation

/-!
# The comparison for a whole diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The inverse of the left leg exists in the functor category, so the comparison is a coherent natural transformation.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {R : CommRingCat.{0}} {U A B : C ⥤ ChainAlgebra R}

variable (l : U ⟶ A) (r : U ⟶ B)

/-- The span in the homotopy category of the functor quasicategory. -/
@[expose] def roof (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    HomotopyCategory.mk (point A) ⟶ HomotopyCategory.mk (point B) := by
  have := (TotalLoc.derivedAlgebras R).property
  have := (leg_equiv l h).isIso_homotopyCategoryHomMk
  exact inv (homMk (leg l)) ≫ homMk (leg r)

theorem roof_left (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    homMk (leg l) ≫ roof l r h = homMk (leg r) := by
  have := (TotalLoc.derivedAlgebras R).property
  have := (leg_equiv l h).isIso_homotopyCategoryHomMk
  unfold roof
  rw [IsIso.hom_inv_id_assoc]

theorem representative (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    ∃ z : Edge (point A) (point B), homMk z = roof l r h := by
  have := (TotalLoc.derivedAlgebras R).property
  exact homMk_surjective (X := (ihom (nerve C)).obj (TotalLoc.derivedAlgebras R).obj) (x := point A) (y := point B) (roof l r h)

/-- The coherent natural transformation associated to the span. -/
def comparison (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    Edge (point A) (point B) := (representative l r h).choose

theorem comparison_class (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (l.app c))) :
    homMk (comparison l r h) = roof l r h := (representative l r h).choose_spec

end Masullo.Complete.EInfinity.AlgebraRoof.Family
