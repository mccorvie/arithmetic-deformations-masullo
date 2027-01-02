module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenRestriction_Sections

/-!
# Sheafification and restriction to a chart

Paper: Complete I.3.5.3.1, pp. 102–103. The inverse image of an open commutes with sheafification. A map inverted by sheafification remains so over the chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {L : B ⥤ C} {U : C ⥤ B}

    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {A : Type 1} [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    [U.IsContinuous J K] [RepresentablyFlat U]

    {I : Type} [SmallCategory I]
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ V) u
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "T" N:max => totalRightDerived (sheafToPresheaf N V)

local notation "S" N:max => D (presheafToSheaf N V)
local notation "d" N:max => derivedSheafificationAdj N A

theorem counit_iso (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    IsIso ((d J).counit.app X) := by
  rw [derivedSheafificationAdj_eq]
  have h := retractionModel_eq_counit (presheafToSheaf J V)
    (sheafToPresheaf J V) (sheafificationAdjunction J V)
  exact (NatTrans.congr_app h X) ▸ inferInstanceAs (IsIso
    ((retractionModel (sheafToPresheaf J V) (presheafToSheaf J V)
      (asIso (sheafificationAdjunction J _).counit)).hom.app X))

theorem local_unit (P : DerivedCategory (Cᵒᵖ ⥤ V)) :
    IsIso ((S J).map ((d J).unit.app P)) := by
  have := counit_iso J ((S J).obj P)
  have : IsIso ((S J).map ((d J).unit.app P) ≫ (d J).counit.app ((S J).obj P)) := by
    erw [(d J).left_triangle_components P]
    exact IsIso.id ((S J).obj P)
  exact IsIso.of_isIso_comp_right _ ((d J).counit.app ((S J).obj P))

theorem sections_unit (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    IsIso ((d J).unit.app ((T J).obj X)) := by
  have := counit_iso J X
  have : IsIso ((d J).unit.app ((T J).obj X) ≫ (T J).map ((d J).counit.app X)) := by
    erw [(d J).right_triangle_components X]
    exact IsIso.id ((T J).obj X)
  exact IsIso.of_isIso_comp_right _ ((T J).map ((d J).counit.app X))

variable (A) in
/-- Restricting the sheafification is equivalent to sheafifying on the chart. -/
def localSheafify (a : L ⊣ U) :
    D (ρ L.op) ⋙ S K ≅ S J ⋙ derivedPull J K A U := by
  let b := a.sheafPushforwardContinuous (E := V) K J
  let c := (a.op.whiskerLeft V).comp (sheafificationAdjunction K V)
  let e := (sheafificationAdjunction J V).comp b
  have := b.isLeftAdjoint
  have := (L.sheafAdjunctionContinuous V K J).isRightAdjoint
  have := inverseImageLex J K A U
  let u := (U.sheafAdjunctionContinuous V J K).leftAdjointUniq b
  exact Functor.mapDerivedCategoryCompIso (ρ L.op) (presheafToSheaf K V) ≪≫
    derivedIso (c.leftAdjointUniq e) ≪≫
    (Functor.mapDerivedCategoryCompIso (presheafToSheaf J V)
      (L.sheafPushforwardContinuous V K J)).symm ≪≫
    Functor.isoWhiskerLeft _ (derivedPullExactIso J K A U ≪≫ derivedIso u).symm

theorem restricted_unit_local (a : L ⊣ U) (P : DerivedCategory (Cᵒᵖ ⥤ V)) :
    IsIso ((S K).map ((D (ρ L.op)).map ((d J).unit.app P))) := by
  have := local_unit J P
  apply (NatIso.isIso_map_iff (localSheafify J K A a) ((d J).unit.app P)).mpr
  exact (derivedPull J K A U).map_isIso ((S J).map ((d J).unit.app P))

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
