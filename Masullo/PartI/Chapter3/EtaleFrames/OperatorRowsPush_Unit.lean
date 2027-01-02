module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Derived
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedUnitComposite

/-!
# Computing both derived units on complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The total right derived functor unit and the comparison for an exact functor on a representative are both the units used in the composition law.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens FormalLeg.PushComposition
open StacksDraft.DerivedUnitSquare

local notation "R" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "φh" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Ch" C:max => CochainComplex C ℤ

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

theorem modelUnit_eq [IsGrothendieckAbelian.{1} X] (F : X ⥤ Y) [F.Additive] (K : Ch X) :
    (modelUnit F).app K = unitQ F (η F) K := by
  simp only [modelUnit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
  rfl

theorem exactUnit_eq (F : X ⥤ Y) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : Ch X) : unitQ F (φh F).inv K = (φ F).inv.app K := by
  let c := HomotopyCategory.quotient X (.up ℤ)
  have h : (D F).map ((quotientCompQhIso X).inv.app K) ≫ (φh F).hom.app (c.obj K) =
      (φ F).hom.app K ≫ (quotientCompQhIso Y).inv.app _ ≫
        Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) := by
    rw [F.mapDerivedCategoryFactorsh_hom_app, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
      F.mapDerivedCategory.map_id, Category.id_comp]
  rw [← cancel_epi ((φ F).hom.app K), Iso.hom_inv_id_app, unitQ,
    ← reassoc_of% h, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, F.mapDerivedCategory.map_id]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
