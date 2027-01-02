module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Sheafification
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Detection

/-!
# Restriction and detection on a family of formal opens

Paper: Complete I.3.5.3.1, pp. 102–103. Retain the diagram in the derived category when the indexing family changes. Invertibility can then be tested on its objects.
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

variable (u : J ⥤ Cᵒᵖ) (v : I ⥤ J) (w : I ⥤ Cᵒᵖ) (e : v ⋙ u ⟶ w)

theorem select_refinement (Z : DerivedCategory (Cᵒᵖ ⥤ V)) :
    (reindex x v).hom.app ((D (ρ u)).obj Z) ≫
        (derived x I).map ((moveIndex A u v w e).app Z) ≫ (onSite x w).inv.app Z =
      (D (ρ v)).map ((onSite x u).inv.app Z) ≫
        (moveIndex A u v w e).app ((presheafEta C A x).obj Z) := by
  have h := NatTrans.congr_app (onSite_change x u v w e) Z
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp] at h
  erw [← Category.assoc, h, Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

section Formal

variable (X : DerivedCategory (Sheaf J₁ (ModuleCat.{1} A)))

theorem siteUnit_refinement :
    (reindex x v).hom.app ((sectionsOn A J₁ u).obj X) ≫
      (derived x I).map ((moveIndex A u v w e).app ((T J₁).obj X)) ≫ siteUnit x J₁ w X =
    (D (ρ v)).map (siteUnit x J₁ u X) ≫
      (moveIndex A u v w e).app ((T J₁).obj ((sheafifiedEta J₁ A x).obj X)) := by
  have hn := (moveIndex A u v w e).naturality ((derivedSheafificationAdj J₁ A).unit.app
    ((presheafEta C A x).obj ((T J₁).obj X)))
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hn
  have hg := select_refinement x u v w e ((T J₁).obj X)
  unfold siteUnit
  erw [reassoc_of% hg, (D (ρ v)).map_comp,
    Category.assoc ((D (ρ v)).map ((onSite x u).inv.app _)), hn]
  rfl

end Formal

theorem select_isIso {P Q : DerivedCategory (Cᵒᵖ ⥤ V)} (d : P ⟶ Q)
    (h : ∀ i, IsIso ((D (ev (w.obj i))).map d)) :
    IsIso ((D (ρ w)).map d) := by
  apply CoherentChange.isIso_of_evaluation
  intro i
  exact (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso (ρ w) (ev i)) d).2 (h i)

theorem siteUnit_isIso (X : DerivedCategory (Sheaf J₁ V))
    (h : ∀ i, IsIso ((D (ev (w.obj i))).map ((derivedSheafificationAdj J₁ A).unit.app
      ((presheafEta C A x).obj ((T J₁).obj X))))) :
    IsIso (siteUnit x J₁ w X) := by
  unfold siteUnit
  exact IsIso.comp_isIso' ((onSite x w).app ((T J₁).obj X)).isIso_inv (select_isIso w _ h)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
