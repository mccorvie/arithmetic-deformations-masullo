module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Composition
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Restriction

/-!
# The derived composition comparison on a complex

Paper: Complete I.3.5.3.1, pp. 102–103. The equation for change of site is obtained by comparing the units on both sides of the square.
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

local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "φh" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Ch" C:max => CochainComplex C ℤ

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

variable [IsGrothendieckAbelian.{1} X]

theorem terminal_modelUnit (F : X ⥤ Z) (T : X ⥤ Y) (G : Y ⥤ Z)
    [F.Additive] [T.Additive] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ≅ T ⋙ G) (K : Ch X) :
    (modelUnit F).app K ≫ (terminalIso F T G a).hom.app (Q.obj K) =
      Q.map ((NatTrans.mapHomologicalComplex a.hom (.up ℤ)).app K) ≫
      (φ G).inv.app ((H T).obj K) ≫ (D G).map ((modelUnit T).app K) := by
  have e := unitQ_comp_map_unitQ a.symm (η T) (φh G).inv (η F)
    (terminalIso F T G a).hom (by
      intro L
      rw [terminalIso_unit]
      congr 2
      obtain ⟨W⟩ := L
      refine (((HomotopyCategory.quotient Z (.up ℤ)).map_comp _ _).symm).trans ?_
      refine congrArg (HomotopyCategory.quotient Z (.up ℤ)).map ?_
      ext n
      exact Category.comp_id _) K
  rw [exactUnit_eq, ← modelUnit_eq, ← modelUnit_eq] at e
  rw [e, ← Q.map_comp_assoc]
  have h : (NatTrans.mapHomologicalComplex a.hom (.up ℤ)).app K ≫
      (Functor.mapHomologicalComplexCompIso a.symm (.up ℤ)).hom.app K = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact a.hom_inv_id_app _
  rw [h, Q.map_id, Category.id_comp]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
