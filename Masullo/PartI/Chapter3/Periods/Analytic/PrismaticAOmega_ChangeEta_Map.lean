module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_DirectImage

/-!
# Naturality in a direct image coefficient map

Paper: Complete I.3.5.3.1, p. 102. Compare the actual maps on global sections for an arbitrary map to a direct image.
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

theorem sheafEtaSections_map (hs : IsTerminal s) (ht : IsTerminal t)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y) :
    (moduleLEta x).map (sectionsMap J K A u f) ≫ (sheafEtaSections K A x ht).app Y =
      (sheafEtaSections J A x hs).app X ≫ sectionsMap J K A u
        ((sheafifiedEta J A x).map f ≫ (sheafifiedEtaPush J K A x u).app Y) := by
  have h := sheafEtaSections_push J K A u x hs ht Y
  have k := (sheafEtaSections J A x hs).naturality f
  dsimp only [Functor.comp_map] at k
  unfold sectionsMap
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% k]
  apply (cancel_mono ((sectionsPush J K A u).hom.app ((sheafifiedEta K A x).obj Y))).mp
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [← h, ← Category.assoc ((moduleLEta x).map ((sectionsPush J K A u).inv.app Y)), ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
