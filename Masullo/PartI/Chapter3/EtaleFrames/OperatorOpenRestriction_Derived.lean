module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenRestriction_Exact

/-!
# Restriction of derived sections to an open subsite

Paper: Complete I.3.5.3.1, pp. 102–103. The same derived sections result by restricting first, even though the inclusion of the open subsite need not preserve a terminal object.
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
    (A : Type 1) [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    [U.IsContinuous J K] [RepresentablyFlat U]

private def exactDirect {M N : Type 2} [Category.{1} M] [Category.{1} N]
    [Abelian M] [Abelian N] [IsGrothendieckAbelian.{1} M]
    (H : M ⥤ N) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    H.mapDerivedCategory ≅ totalRightDerived H := by
  let W := HomotopyCategory.quasiIso M (.up ℤ)
  have := Functor.isRightDerivedFunctor_of_inverts W H.mapDerivedCategory
    H.mapDerivedCategoryFactorsh
  exact Functor.rightDerivedUnique H.mapDerivedCategory (totalRightDerived H)
    H.mapDerivedCategoryFactorsh.inv
    ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh W) W

/-- Restrict the full diagram of derived sections along the inclusion of an open. -/
def sectionsOnOpen (a : L ⊣ U) (h : Supported a) :
    derivedPull J K A U ⋙ totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A)) ≅
      totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
        ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj L.op).mapDerivedCategory := by
  let R := L.sheafPushforwardContinuous (ModuleCat.{1} A) K J
  let W := (Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (ModuleCat.{1} A)).obj L.op
  let T := sheafToPresheaf J (ModuleCat.{1} A)
  let S := sheafToPresheaf K (ModuleCat.{1} A)
  let e : R ⋙ S ≅ T ⋙ W := Iso.refl _
  have := extensionExact K J A a h
  let b := L.sheafAdjunctionContinuous (ModuleCat.{1} A) K J
  have := b.isLeftAdjoint
  have := b.isRightAdjoint
  have := b.left_adjoint_additive
  let d := a.sheafPushforwardContinuous (E := ModuleCat.{1} A) K J
  have := d.isLeftAdjoint
  have := inverseImageLex J K A U
  have := derivedComposite_isIso R S (T ⋙ W) e fun I hI =>
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ b I
  let u := (U.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).leftAdjointUniq d
  exact Functor.isoWhiskerRight (derivedPullExactIso J K A U ≪≫
    derivedIso u ≪≫ exactDirect R) _ ≪≫
    (asIso (derivedComposite R S (T ⋙ W) e)).symm ≪≫ derivedPostExactModel T W

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
