module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sheaf
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Acyclic
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Commute_Imports

/-!
# Derived sections and localization

Paper: Complete, Theorem I.3.5.3.2, p. 103. Apply the comparison of
right derived functors for an exact square to sections at the largest
open. We use the restriction theorem to express the result for the
unbounded functors evaluated on the bounded below category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {A A' B B' : Type 2} [Category.{1} A] [Category.{1} A']
  [Category.{1} B] [Category.{1} B'] [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [IsGrothendieckAbelian.{1} A] [IsGrothendieckAbelian.{1} A']
  (F : A ⥤ B) (G : A' ⥤ B') [F.Additive] [G.Additive]
  (U : A ⥤ A') (V : B ⥤ B') [U.Additive] [V.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private def exactSquare (e : F ⋙ V ≅ U ⋙ G) (h : ∀ I, Injective I → G.rightAcyclic (U.obj I)) :
    DerivedCategory.Plus.ι ⋙ totalRightDerived F ⋙ V.mapDerivedCategory ≅
      DerivedCategory.Plus.ι ⋙ U.mapDerivedCategory ⋙ totalRightDerived G :=
  Functor.isoWhiskerRight (rightDerivedFunctorPlusCompιIso F).symm V.mapDerivedCategory ≪≫
    Functor.isoWhiskerRight (Functor.rightDerivedFunctorPlusExactSquareIso e h)
      DerivedCategory.Plus.ι ≪≫
    Functor.isoWhiskerLeft U.mapDerivedCategoryPlus (rightDerivedFunctorPlusCompιIso G)

end

section

variable {X : Type} [TopologicalSpace X] {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local notation "J" => liftedTopology X

local instance sheavesGrothendieck (A : Type 1) [CommRing A] :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

private def terminalOpen : @IsTerminal (FormalOpens X) _ ⟨⊤⟩ :=
  IsTerminal.ofUniqueHom (fun U => homOfLE (show U.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

private def topSections (A : Type 1) [CommRing A] :
    globalSections J A ≅
      totalRightDerived ((sheafSections J (ModuleCat.{1} A)).obj (op ⟨⊤⟩)) := by
  letI : HasLimitsOfShape (FormalOpens X)ᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : ((FormalOpens X)ᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  apply totalRightDerivedIsoOfIso (sheafToPresheaf J _ ⋙ lim)
  refine NatIso.ofComponents (fun M => ?_) ?_
  · have : IsIso (limit.π M.obj (op ⟨⊤⟩)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op (FormalOpens X) terminalOpen)
    exact asIso (limit.π M.obj (op ⟨⊤⟩))
  · intro M N f
    exact limMap_π f.hom _

/-- Scalar extension in the same module universe as the analytic site. -/
@[expose] def localizeModules :
    DerivedCategory (ModuleCat.{1} R) ⥤ DerivedCategory (ModuleCat.{1} S) := by
  have := localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  exact (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapDerivedCategory

variable [NoetherianSpace X]

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. Localization commutes
with derived global sections on the bounded below category. -/
def commute :
    DerivedCategory.Plus.ι ⋙ globalSections J R ⋙ localizeModules c S ≅
      DerivedCategory.Plus.ι ⋙ localizeSheaf J c S ⋙ globalSections J S := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have := localizationLex c S
  have : PreservesFiniteLimits ((Functor.whiskeringRight (FormalOpens X)ᵒᵖ _ _).obj E) :=
    ⟨fun _ => by unfold E; infer_instance⟩
  let T : FormalOpens X := ⟨⊤⟩
  let F := (sheafSections J (ModuleCat.{1} R)).obj (op T)
  let G := (sheafSections J (ModuleCat.{1} S)).obj (op T)
  let U := Sheaf.composeAndSheafify J E
  exact Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (Functor.isoWhiskerRight (topSections R) (localizeModules c S)) ≪≫
    exactSquare F G U E (sectionSquare c S T) (fun I _ => localizedAcyclic c S I T) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.ι ⋙ localizeSheaf J c S) (topSections S).symm

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
