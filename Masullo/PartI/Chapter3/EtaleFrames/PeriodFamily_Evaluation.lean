module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Cylinder

/-!
# Evaluating a coherent diagram of chain algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation in the homotopy category recovers each original algebra and each leg of a span.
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

/-- An entire diagram as one vertex in the functor quasicategory. -/
@[expose] def point (A : C ⥤ ChainAlgebra R) : ((ihom (nerve C)).obj (TotalLoc.derivedAlgebras R).obj) _⦋0⦌ :=
  (ihomObj₀Equiv _ _).symm (nerveMap A ≫ OperatorRealization.algebras R)

/-- A map of diagrams as an edge in the functor quasicategory. -/
@[expose] def leg (f : U ⟶ A) : Edge (point U) (point A) :=
  mapTransformation (OperatorRealization.algebras R) f

theorem at_point (A : C ⥤ ChainAlgebra R) (c : C) :
    (mapHomotopyCategory (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)).obj (HomotopyCategory.mk (point A)) =
      (realize R).obj (A.obj c) := by
  erw [mapHomotopyCategory_obj_mk, point, evalAt_app_ihomObj₀Equiv_symm (nerveEquiv.symm c) (nerveMap A ≫ OperatorRealization.algebras R),
    NatTrans.comp_app_apply, nerveMap_app_nerveEquiv_symm]
  rfl

theorem at_leg (f : U ⟶ A) (c : C) :
    (mapHomotopyCategory (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)).map (homMk (leg f)) =
      eqToHom (at_point U c) ≫ (realize R).map (f.app c) ≫
        eqToHom (at_point A c).symm := by
  have he : Arrow.mk (homMk ((leg f).map (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj))) =
      Arrow.mk ((realize R).map (f.app c)) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((leg f).map (evalAt (K := nerve C) (nerveEquiv.symm c) (TotalLoc.derivedAlgebras R).obj)).toTruncated
      ((nerve.edgeMk (f.app c)).map (OperatorRealization.algebras R)).toTruncated
        (mapTransformation_at (OperatorRealization.algebras R) f c)
  obtain ⟨_,_,h⟩ := (Arrow.mk_eq_mk_iff _ _).mp he
  rw [mapHomotopyCategory_map_homMk]
  exact h

theorem leg_equiv (f : U ⟶ A)
    (h : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (f.app c))) :
    (leg f).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras R).property
  exact mapTransformation_equivalence _ f (fun c => inverts R _ (h c))

end Masullo.Complete.EInfinity.AlgebraRoof.Family
