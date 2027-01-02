module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_FlasqueLimit
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueModulesAreAcyclic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections with coefficients in the small module category

For a sheaf of modules on a ringed space keep the action of an arbitrary
ring mapping to the global ring. In particular this applies to the
inverse image of the base on a smooth lift.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite TopologicalSpace ChartCech
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {D : Type u} [CommRing D] (ρ : D →+* R.obj.obj (op ⊤))
  {J : Type u} [PartialOrder J] (U : J ⥤ (Opens X)ᵒᵖ)


/-- Sections on all opens with their action through the global ring. -/
@[expose] def presheaf :
    SheafOfModules.{u} R ⥤ (Opens X)ᵒᵖ ⥤ ModuleCat.{u} D :=
  SheafOfModules.forget R ⋙ PresheafOfModules.forgetToPresheafModuleCat
    (op ⊤) isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars ρ)

instance instPresheafAdditive : (presheaf ρ).Additive where
  map_add := by intros; rfl

/-- Restrict the diagram of sections to a diagram of opens. -/
@[expose] def diagram :
    SheafOfModules.{u} R ⥤ J ⥤ ModuleCat.{u} D :=
  presheaf ρ ⋙ (Functor.whiskeringLeft _ _ _).obj U

instance instDiagramAdditive : (diagram ρ U).Additive where
  map_add := by intros; rfl

/-- Evaluation with the indicated action of the base ring. -/
@[expose] def onOpen (W : Opens X) :
    SheafOfModules.{u} R ⥤ ModuleCat.{u} D :=
  presheaf ρ ⋙ (evaluation _ _).obj (op W)

instance instOnOpenAdditive (W : Opens X) : (onOpen ρ W).Additive where
  map_add := by intros; rfl

/-- Sections over the whole space restrict to each open. -/
@[expose] def cone (M : SheafOfModules.{u} R) : Cone ((diagram ρ U).obj M) where
  pt := (onOpen ρ ⊤).obj M
  π :=
    { app := fun i ↦ ((presheaf ρ).obj M).map (homOfLE (le_top : (U.obj i).unop ≤ ⊤)).op
      naturality := by
        intro i j t
        refine (Category.id_comp _).trans ?_
        exact (congrArg ((presheaf ρ).obj M).map (Subsingleton.elim _ _)).trans
          (((presheaf ρ).obj M).map_comp _ (U.map t)) }

/-- Factor global sections through the limit of sections on the cover. -/
@[expose] def augmentation : onOpen ρ ⊤ ⟶ diagram ρ U ⋙ lim where
  app M := limit.lift _ (cone ρ U M)
  naturality M N f := by
    refine limit.hom_ext fun j ↦ ?_
    have he : (diagram ρ U ⋙ lim).map f ≫ limit.π _ j =
        limit.π _ j ≫ ((diagram ρ U).map f).app j := limMap_π _ _
    let a := (onOpen ρ ⊤).map f
    let b := (diagram ρ U ⋙ lim).map f
    let t := ((diagram ρ U).map f).app j
    have l := (Category.assoc a (limit.lift _ (cone ρ U N)) (limit.π _ j)).trans
      (congrArg (a ≫ ·) (limit.lift_π (cone ρ U N) j))
    have r := (Category.assoc (limit.lift _ (cone ρ U M)) b (limit.π _ j)).trans
      (congrArg (limit.lift _ (cone ρ U M) ≫ ·) he)
    have k := (Category.assoc (limit.lift _ (cone ρ U M)) (limit.π _ j) t).symm.trans
      (congrArg (· ≫ t) (limit.lift_π (cone ρ U M) j))
    exact l.trans ((((presheaf ρ).map f).naturality
      (homOfLE (le_top : (U.obj j).unop ≤ ⊤)).op).symm.trans (r.trans k).symm)

/-- Binary intersections have a representative receiving the two arrows. -/
@[expose] def Intersections : Prop :=
  ∀ i j, ∃ k, i ≤ k ∧ j ≤ k ∧ (U.obj i).unop ⊓ (U.obj j).unop ≤ (U.obj k).unop

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
