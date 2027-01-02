module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Derived
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Lift
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Comparing limits in the two coefficient universes
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (derivedByModel injectiveModel injectiveModel_injective
  toInjectiveModel exists_injectiveModel)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "der(" H ")" => Functor.rightDerivedFunctorPlus H
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
open Masullo.Foundations.ChartSite VerticalTotal DiagramRoof
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] ModuleCat.hasLimitsOfShape

variable {R : Type u} [CommRing R] {J : Type u} [SmallCategory J]

/-- Enough injectives for diagrams in the coefficient universe of the site. -/
theorem enoughLarge (R : Type u) [CommRing R] (J : Type u) [SmallCategory J] :
    EnoughInjectives (J ⥤ ModuleCat.{u+1} R) := by
  have : AB5 (ModuleCat.{u+1} R) := ⟨fun L _ _ ↦
    HasExactColimitsOfShape.domain_of_functor L (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} R) := {}
  have : IsGrothendieckAbelian.{u+1}
      (Sheaf (⊥ : GrothendieckTopology Jᵒᵖ) (ModuleCat.{u+1} R)) := {}
  exact EnoughInjectives.of_equivalence
    (((opOpEquivalence J).congrLeft).inverse ⋙ (sheafBotEquivalence _).inverse)

theorem limAdditive (R : Type u) [CommRing R] (J : Type u) [SmallCategory J] :
    (lim : (J ⥤ ModuleCat.{u+1} R) ⥤ ModuleCat.{u+1} R).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j ↦ ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- Lift a derived limit to the site universe, comparing with any injective
diagram model of the lifted complex. -/
@[expose] def liftLimit (K : J ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (P : CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ) (hp : ∀ n, Injective (P.X n))
    (e : Plus.Q.obj (extendPlus (degreewise.obj (K ⋙ ((ModuleCat.uliftFunctor.{u+1,u} R)).mapHomologicalComplex upN))) ≅
      Plus.Q.obj (extendPlus P)) :
    ((ModuleCat.uliftFunctor.{u+1,u} R)).mapDerivedCategoryPlus.obj (sections (plus K)) ≅
      Plus.Q.obj (extendPlus ((lim.mapHomologicalComplex upN).obj P)) := by
  letI := enoughLarge R J
  letI := limAdditive R J
  let G : (J ⥤ ModuleCat.{u+1} R) ⥤ ModuleCat.{u+1} R := lim
  letI : G.Additive := limAdditive R J
  let t : diagramLift J R ⋙ G ≅ (lim : (J ⥤ ModuleCat.{u} R) ⥤ _) ⋙ (ModuleCat.uliftFunctor.{u+1,u} R) :=
    (preservesLimitNatIso (ModuleCat.uliftFunctor.{u+1,u} R)).symm
  let b : extendPlus (degreewise.obj (K ⋙ ((ModuleCat.uliftFunctor.{u+1,u} R)).mapHomologicalComplex upN)) ≅
      cx(diagramLift J R).obj (plus K) := mapExtension (diagramLift J R) (degreewise.obj K)
  exact (exchange lim G (diagramLift J R) (ModuleCat.uliftFunctor.{u+1,u} R) t (plus K)).symm ≪≫
    der(G).mapIso ((Plus.Q.mapIso b).symm ≪≫ e) ≪≫ (computed G P hp).symm

/-- Restricting the derived sections when the restriction is invertible. -/
@[expose] def facesIso {L : Type (u+1)} [Category.{u} L] [EssentiallySmall.{u} L]
    (w : J ⥤ L) (K : L ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (hw : IsIso (pull w (plus K))) : sections (plus K) ≅ sections (plus (w ⋙ K)) :=
  asIso (pull w (plus K)) ≪≫ (derivedLimit R J).mapIso
    (Plus.Q.mapIso (mapExtension (pre w R) (degreewise.obj K))).symm

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
