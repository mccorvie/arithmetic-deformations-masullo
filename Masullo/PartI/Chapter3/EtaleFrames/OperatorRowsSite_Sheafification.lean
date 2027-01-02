module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Change
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_SelectedUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Decalage

/-!
# Naturality of the diagram of décalage maps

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
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

local notation "S" N:max => sheafToPresheaf N (ModuleCat A : Type 2)
local notation "T" N:max => totalRightDerived (S N)

variable (J₁ : GrothendieckTopology C) (J₂ : GrothendieckTopology B)

variable (A) in
/-- Sections on the whole small system of opens, derived as a diagram. -/
@[expose] def sectionsOn (v : I ⥤ Cᵒᵖ) :
    DerivedCategory (Sheaf J₁ (ModuleCat.{1} A)) ⥤ DerivedCategory (I ⥤ V) :=
  T J₁ ⋙ D (ρ v)

/-- Take the unit of derived sheafification on the restriction to the diagram. -/
@[expose] def siteUnit (v : I ⥤ Cᵒᵖ) (X : DerivedCategory (Sheaf J₁ (ModuleCat.{1} A))) :
    (derived x I).obj ((sectionsOn A J₁ v).obj X) ⟶
      (sectionsOn A J₁ v).obj ((sheafifiedEta J₁ A x).obj X) :=
  (onSite x v).inv.app ((T J₁).obj X) ≫
    (D (ρ v)).map ((derivedSheafificationAdj J₁ A).unit.app
      ((presheafEta C A x).obj ((T J₁).obj X)))

variable (u : C ⥤ B) [u.IsContinuous J₁ J₂] [RepresentablyFlat u]
    (v : I ⥤ Cᵒᵖ) (w : I ⥤ Bᵒᵖ) (e : v ⋙ u.op ⟶ w)
    {X : DerivedCategory (Sheaf J₁ (ModuleCat.{1} A))} {Y : DerivedCategory (Sheaf J₂ (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J₁ J₂ A u).obj Y)

/-- The map on sections retains the actual inclusions of opens along u. -/
@[expose] def sectionsAcross :
    (sectionsOn A J₁ v).obj X ⟶ (sectionsOn A J₂ w).obj Y :=
  across (sectionsReindex J₁ J₂ A u) (moveOpen A u v w e) f

private theorem select_open (Z : DerivedCategory (Bᵒᵖ ⥤ V)) :
    (onSite x v).hom.app ((D (ρ u.op)).obj Z) ≫ (derived x I).map ((moveOpen A u v w e).app Z) =
      (D (ρ v)).map ((presheafEtaReindex A x u).hom.app Z) ≫
        (moveOpen A u v w e).app ((presheafEta B A x).obj Z) ≫ (onSite x w).hom.app Z := by
  have h := NatTrans.congr_app (onSite_move x u v w e) Z
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp] at h
  exact h

theorem siteUnit_across :
    (derived x I).map (sectionsAcross J₁ J₂ u v w e f) ≫ siteUnit x J₂ w Y =
      siteUnit x J₁ v X ≫ sectionsAcross J₁ J₂ u v w e
        ((sheafifiedEta J₁ A x).map f ≫ (sheafifiedEtaPush J₁ J₂ A x u).app Y) := by
  have h := selected_unit_across (derivedSheafificationAdj J₁ A) (derivedSheafificationAdj J₂ A)
    (sectionsReindex J₁ J₂ A u) (presheafEtaReindex A x u) (moveOpen A u v w e)
    (onSite x v) (onSite x w) f (select_open x u v w e)
  rw [sheafifiedEtaPush_app]
  unfold siteUnit
  erw [Category.assoc]
  exact h

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
