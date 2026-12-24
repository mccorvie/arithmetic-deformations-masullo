module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Colimits
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Tower
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Acyclic_Imports

/-!
# Acyclicity of localized injective sheaves

Paper: Complete, Theorem I.3.5.3.2, p. 103. In degree zero the filtered
colimit theorem shows that localization needs no further sheafification.
In positive degrees the same theorem proves acyclicity. The argument
takes place on the lifted site with the original coefficient universes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.ModuleSheaf
open TopologicalSpace
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

local instance abGroth {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (T : GrothendieckTopology D) [HasSheafify T AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf T AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T AddCommGrpCat.{1}

local instance modGroth {D : Type 1} [Category.{0} D] (T : GrothendieckTopology D)
    (A : Type 1) [CommRing A] :
    IsGrothendieckAbelian.{1} (Sheaf T (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T _

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X]
  {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local notation "J" => liftedTopology X

local instance lexAb (U : FormalOpens X) :
    PreservesFiniteLimits ((sheafSections J AddCommGrpCat.{1}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J AddCommGrpCat.{1}).symm

private def colimitUnderlying {I : Type 1} [SmallCategory I] [IsFiltered I]
    (D : I ⥤ Sheaf J AddCommGrpCat.{1}) :
    IsColimit ((sheafToPresheaf J _).mapCocone (colimit.cocone D)) := by
  apply evaluationJointlyReflectsColimits
  rintro ⟨U⟩
  let G := (sheafSections J AddCommGrpCat.{1}).obj (op U)
  have := colimitSections U 0 D
  have := preservesColimit_of_isIso_post (G.rightDerived 0) D
  have := preservesColimit_of_natIso D G.rightDerivedZeroIsoSelf
  exact isColimitOfPreserves G (colimit.isColimit D)

variable (F : Sheaf (liftedTopology X) (ModuleCat.{1} R))

private def fractionsIso :
    (F.obj ⋙ (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)) ⋙
      forget₂ (ModuleCat.{1} S) AddCommGrpCat.{1}) ≅
      (colimit (powers c F)).obj :=
  (fractionColimit c S F).coconePointUniqueUpToIso (colimitUnderlying (powers c F))

include c in
/-- Sectionwise extension of scalars to the localization already gives a sheaf. -/
theorem localizedIsSheaf :
    Presheaf.IsSheaf J (F.obj ⋙ (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget (ModuleCat.{1} S))).mpr
  have h := (Presheaf.isSheaf_of_iso_iff (fractionsIso c S F)).mpr (colimit (powers c F)).property
  exact (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{1})).mp h

/-- Natural in the sheaf, the underived comparison at an arbitrary open. -/
def sectionSquare (U : FormalOpens X) :
    (sheafSections J (ModuleCat.{1} R)).obj (op U) ⋙
      (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)) ≅
      Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)) ⋙
        (sheafSections J (ModuleCat.{1} S)).obj (op U) :=
  NatIso.ofComponents (fun M => (isoSheafify J (localizedIsSheaf c S M)).app (op U))
    (fun f => NatTrans.congr_app ((sheafificationAdjunction J (ModuleCat.{1} S)).unit.naturality
      (Functor.whiskerRight f.hom (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)))) (op U))

private def forgetIso :
    (moduleForget J S).obj
        ((Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).obj F) ≅
      colimit (powers c F) :=
  (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{1}).preimageIso
    (Functor.isoWhiskerRight (isoSheafify J (localizedIsSheaf c S F)).symm
      (forget₂ (ModuleCat.{1} S) AddCommGrpCat.{1}) ≪≫ fractionsIso c S F)

private theorem injectiveZero (U : FormalOpens X) (n : ℕ) (hn : 0 < n) [Injective F] :
    IsZero ((((sheafSections J AddCommGrpCat.{1}).obj (op U)).rightDerived n).obj
      ((moduleForget J R).obj F)) := by
  have : HasExt.{1} (Sheaf J AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
  exact isZero_rightDerived_sheafSections_of_injective.{1,1,0,1} R F U n hn

include c in
private theorem localizedZero (U : FormalOpens X) (n : ℕ) (hn : 0 < n) [Injective F] :
    IsZero ((((sheafSections J AddCommGrpCat.{1}).obj (op U)).rightDerived n).obj
      ((moduleForget J S).obj
        ((Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).obj F))) := by
  let H := ((sheafSections J AddCommGrpCat.{1}).obj (op U)).rightDerived n
  have := colimitSections U n (powers c F)
  have := preservesColimit_of_isIso_post H (powers c F)
  refine IsZero.of_iso ?_ (H.mapIso (forgetIso c S F))
  rw [IsZero.iff_id_eq_zero]
  apply (isColimitOfPreserves H (colimit.isColimit (powers c F))).hom_ext
  intro i
  exact (injectiveZero F U n hn).eq_of_src _ _

private theorem forgetAcyclic (U : FormalOpens X)
    (M : Sheaf J (ModuleCat.{1} S))
    (h : ((sheafSections J AddCommGrpCat.{1}).obj (op U)).rightAcyclic
      ((moduleForget J S).obj M)) :
    ((sheafSections J (ModuleCat.{1} S)).obj (op U)).rightAcyclic M := by
  let G := (sheafSections J AddCommGrpCat.{1}).obj (op U)
  let V := sheafCompose J (forget₂ (ModuleCat.{1} S) AddCommGrpCat.{1})
  let W := forget₂ (ModuleCat.{1} S) AddCommGrpCat.{1}
  have := preservesFiniteLimits_sheafCompose_forget₂.{1} J S
  have := preservesFiniteColimits_sheafCompose_forget₂.{1} J S
  refine ((sheafSections J (ModuleCat.{1} S)).obj (op U)).le_rightAcyclic
    (fun N => G.rightAcyclic (V.obj N)) (fun N => ⟨Injective.under N, ?_, Injective.ι N,
      inferInstance⟩) (fun T hT h₁ h₂ => ?_) M h
  · exact (rightAcyclic_iff_isZero_rightDerived G _).mpr (fun n hn => injectiveZero _ U n hn)
  · obtain ⟨h₃, hm⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (T.map V)
      (hT.map_of_exact V)).2.1 h₁ h₂
    exact ⟨h₃, CategoryTheory.ShortExact.reflects_shortExact_of_faithful W hm⟩

include c in
/-- Localized injectives are acyclic for sections over any formal open. -/
theorem localizedAcyclic (U : FormalOpens X) [Injective F] :
    ((sheafSections J (ModuleCat.{1} S)).obj (op U)).rightAcyclic
        ((Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))).obj F) :=
  forgetAcyclic S U _ ((rightAcyclic_iff_isZero_rightDerived _ _).mpr
    (fun n hn => localizedZero c S F U n hn))

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
