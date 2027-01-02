module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenRestriction_Unit

/-!
# Reading coefficients on an open site

Paper: Complete I.3.5.3.1, pp. 102–103. The map from the ambient coefficients to the direct image on a chart need only become invertible on the chart. This suffices to identify the restriction of all the derived sections.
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

/-- A chartwise isomorphism of the coefficient pullback gives a presheaf comparison. -/
def chartSections (a : L ⊣ U) (h : Supported a)
    {P : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Q : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : P ⟶ (derivedPush J K A U).obj Q) (hf : IsIso ((derivedPull J K A U).map f)) :
    (D (ρ L.op)).obj ((T J).obj P) ≅ (T K).obj Q := by
  have := restrict_map J K a h f hf
  let i : L.op ⋙ U.op ≅ 𝟭 Bᵒᵖ := asIso (NatTrans.op a.unit)
  let j : ρ U.op ⋙ ρ L.op ≅ 𝟭 _ := (Functor.whiskeringLeft _ _ V).mapIso i
  exact asIso ((D (ρ L.op)).map ((T J).map f)) ≪≫
    (D (ρ L.op)).mapIso ((sectionsReindex J K A U).app Q) ≪≫
    (Functor.mapDerivedCategoryCompIso (ρ U.op) (ρ L.op) ≪≫
      derivedIso j ≪≫ Functor.mapDerivedCategoryIdIso _).app ((T K).obj Q)

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
