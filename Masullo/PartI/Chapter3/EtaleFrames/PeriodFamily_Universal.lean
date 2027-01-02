module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Composition

/-!
# All compatible squares simultaneously

Paper: Complete I.3.5.3.1, pp. 102–103. The allowed inputs form a full subcategory of the arrow category, including every commutative square between such maps.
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

open Levels

variable {R : CommRingCat.{0}} (μ : R)

/-- Exactly the conditions on one arrow used to form its integral comparison. -/
@[expose] def allowed : ObjectProperty (Arrow (ChainAlgebra R)) := fun a =>
  Ready μ a.right ∧ ∃ hp : (source μ a.hom).Positive,
    QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ a.hom hp))

/-- The diagram of all sources. -/
@[expose] def sources : (allowed μ).FullSubcategory ⥤ ChainAlgebra R :=
  (allowed μ).ι ⋙ Arrow.leftFunc

/-- The diagram of all targets. -/
@[expose] def targets : (allowed μ).FullSubcategory ⥤ ChainAlgebra R :=
  (allowed μ).ι ⋙ Arrow.rightFunc

/-- The universal evaluation on allowed inputs. -/
@[expose] def universal : sources μ ⟶ targets μ :=
  Functor.whiskerLeft (allowed μ).ι Arrow.leftToRight

theorem positive (a : (allowed μ).FullSubcategory) :
    (source μ ((universal μ).app a)).Positive := a.property.2.choose

theorem ready (a : (allowed μ).FullSubcategory) :
    Ready μ ((targets μ).obj a) := a.property.1

theorem weak (a : (allowed μ).FullSubcategory) :
    QuasiIso ((ChainAlgebra.evaluation R).map
      (Levels.forget μ ((universal μ).app a) (positive μ a))) := a.property.2.choose_spec

/-- The coherent edge, on all inputs and all squares between them. -/
@[expose] def all :
    Edge (point (sources μ)) (point (divided μ (ready μ))) :=
  divide μ (universal μ) (positive μ) (ready μ) (weak μ)

theorem all_recovers :
    homMk (all μ) ≫ homMk (leg (back μ (ready μ))) = homMk (leg (universal μ)) :=
  recover μ (universal μ) (positive μ) (ready μ) (weak μ)

theorem all_at (a : (allowed μ).FullSubcategory) :
    homMk ((all μ).map (evalAt (K := nerve (allowed μ).FullSubcategory)
      (nerveEquiv.symm a) (TotalLoc.derivedAlgebras R).obj)) =
    eqToHom (at_point (sources μ) a) ≫
      span (Levels.forget μ a.obj.hom (positive μ a))
        (Levels.lift μ a.obj.hom (positive μ a) (ready μ a)) (weak μ a) ≫
      eqToHom (at_point (divided μ (ready μ)) a).symm :=
  at_comparison (left μ (universal μ) (positive μ))
    (right μ (universal μ) (positive μ) (ready μ)) (weak μ) a

end Masullo.Complete.EInfinity.AlgebraRoof.Family
