module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAtTop
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSiteAtRow

/-!
# The sheafification map at a terminal open

Paper: Complete I.3.5.3.1, pp. 102–103. Pull the maps of sheaves along site morphisms and restrict them to small diagrams. The equality is in the derived category of diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]

open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

local notation "S" N:max => sheafToPresheaf N (ModuleCat A : Type 2)
local notation "T" N:max => totalRightDerived (S N)

open GlobalComparison
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
variable (J₁ : GrothendieckTopology C) (u : I ⥤ Cᵒᵖ) (i : I)
local notation "W" => D (ev i)
local notation "S₀" => sheafifiedEta J₁ A x
local notation "f" => moduleLEta x

theorem site_terminal (ht : IsTerminal (u.obj i).unop) (Y : DerivedCategory (Sheaf J₁ V)) :
    (W).map (siteUnit x J₁ u Y) ≫ (atTop J₁ A u i ht).hom.app ((S₀).obj Y) =
      (atRow x i).hom.app ((sectionsOn A J₁ u).obj Y) ≫
        (f).map ((atTop J₁ A u i ht).hom.app Y) ≫ (sheafEtaSections J₁ A x ht).app Y := by
  let Z := (T J₁).obj Y
  let m := (derivedSheafificationAdj J₁ A).unit.app ((presheafEta C A x).obj Z)
  have h := (cmp (ρ u) (ev i)).hom.naturality m
  have k := site_eval_app x u i Z
  rw [atTop_hom, atTop_hom, sheafEtaSections_app]
  unfold siteUnit
  erw [(W).map_comp, Category.assoc, ← Category.assoc _ ((cmp (ρ u) (ev i)).hom.app _), h,
    Category.assoc, ← Category.assoc _ ((cmp (ρ u) (ev i)).hom.app _), k,
    Category.assoc, Category.assoc, (f).map_comp, Category.assoc ((f).map _),
    ← (f).map_comp_assoc _ ((terminalProjection J₁ A ht).hom.app Y), Iso.inv_hom_id_app,
    (f).map_id, Category.id_comp]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
