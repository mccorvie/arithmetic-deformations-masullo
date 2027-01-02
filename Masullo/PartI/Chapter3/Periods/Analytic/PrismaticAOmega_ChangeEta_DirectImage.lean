module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Terminal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Sheaf

/-!
# The section square for décalage

Paper: Complete I.3.5.3.1, p. 102. Prove compatibility with direct image for continuous representably flat functors, without requiring the functor to preserve the chosen terminal objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "χ" e:max => Iso.hom (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))

open PullbackClosure PullbackFinal GlobalComparison Masullo.ADI.Scholze Opposite
attribute [local instance 10000] directSheafify
variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    {s : C} {t : B}

attribute [local instance] pushModuleGrothendieck

attribute [local instance] terminalLimits terminalAdd

local notation "S" N:max => sheafToPresheaf N (ModuleCat A : Type 2)
local notation "Γ" N:max => (S N ⋙ lim)
local notation "E" w:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) (op w)
local notation "U" => Functor.sheafPushforwardContinuous u (ModuleCat A : Type 2) J K
local notation "V" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u.op

variable (x : A)

theorem sheafEtaSections_push (hs : IsTerminal s) (ht : IsTerminal t)
    (X : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (moduleLEta x).map ((sectionsPush J K A u).hom.app X) ≫
        (sheafEtaSections J A x hs).app ((derivedPush J K A u).obj X) ≫
        (RΓ J A).map ((sheafifiedEtaPush J K A x u).app X) =
      (sheafEtaSections K A x ht).app X ≫
        (sectionsPush J K A u).hom.app ((sheafifiedEta K A x).obj X) := by
  have h := global_push (derivedSheafificationAdj J A) (derivedSheafificationAdj K A)
    (sectionsReindex J K A u) (presheafEtaReindex A x u)
    (exactTransfer V (E s) (E t) (terminalArrow A u s ht))
    (presheafEtaEvaluation x (op s)) (presheafEtaEvaluation x (op t))
    (terminalProjection J A hs) (terminalProjection K A ht) (sectionsPush J K A u).hom
    (restrict_eta_app A u x s ht) (fun Y => (sectionsPush_terminal J K A u hs ht Y).symm) X
  rw [sheafEtaSections_app, sheafEtaSections_app, sheafifiedEtaPush_app]
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
