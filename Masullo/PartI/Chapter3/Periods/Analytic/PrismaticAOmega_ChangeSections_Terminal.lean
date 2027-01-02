module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Push

/-!
# Restriction under the terminal projection

Paper: Complete I.3.5.3.1, p. 102. Taking the direct image and projecting onto the terminal object agrees with projecting on the source and restricting the derived presheaf.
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

theorem sectionsPush_terminal (hs : IsTerminal s) (ht : IsTerminal t)
    (X : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    (terminalProjection K A ht).hom.app X ≫
        (exactTransfer V (E s) (E t) (terminalArrow A u s ht)).app ((R (S K)).obj X) =
      (sectionsPush J K A u).hom.app X ≫
        (terminalProjection J A hs).hom.app ((derivedPush J K A u).obj X) ≫
        (D (E s)).map ((sectionsReindex J K A u).hom.app X) := by
  have := reindex_isIso J K A u
  have h := terminal_square (Γ J) (Γ K) U (S J) (S K) V (E s) (E t)
    (terminalMap J A hs) (terminalMap K A ht) (initialSections J K A u)
    (Iso.refl _) (terminalArrow A u s ht) (terminal_restriction J K A u hs ht) X
  rw [sectionsPush_composite, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    ← reindex_at] at h
  rw [terminalProjection_eq, terminalProjection_eq, Iso.trans_hom, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, h]
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc]
  conv_rhs => rw [Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
