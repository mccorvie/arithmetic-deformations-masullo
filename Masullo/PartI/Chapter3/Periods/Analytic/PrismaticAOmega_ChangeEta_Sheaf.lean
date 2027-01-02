module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Global

/-!
# Sheaf form of the section comparison

Paper: Complete I.3.5.3.1, p. 102. Keep the actual comparison before changing models of sheafified décalage.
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

@[expose] def sheafEtaSections (hs : IsTerminal s) :
    RΓ J A ⋙ moduleLEta x ⟶ sheafifiedEta J A x ⋙ RΓ J A :=
  etaSections J A x hs ≫ (Functor.isoWhiskerRight (LηIso A x J) (RΓ J A)).hom

theorem sheafEtaSections_app (hs : IsTerminal s)
    (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    let T := R (S J)
    let V' := D (E s)
    let P := presheafEta C A x
    let a := terminalProjection J A hs
    let b := (derivedSheafificationAdj J A).unit
    (sheafEtaSections J A x hs).app X =
      (moduleLEta x).map (a.hom.app X) ≫
      (presheafEtaEvaluation x (op s)).inv.app (T.obj X) ≫
      V'.map (b.app (P.obj (T.obj X))) ≫ a.inv.app ((sheafifiedEta J A x).obj X) := by
  intro T V' P a b
  rw [sheafEtaSections, etaSections_terminal]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

theorem restrict_eta_app (s : C) (ht : IsTerminal t)
    (Y : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} A)) :
    let p := exactTransfer V (E s) (E t) (terminalArrow A u s ht)
    (presheafEtaEvaluation x (op t)).hom.app Y ≫ (moduleLEta x).map (p.app Y) =
      p.app ((presheafEta B A x).obj Y) ≫ (D (E s)).map ((presheafEtaReindex A x u).inv.app Y) ≫
        (presheafEtaEvaluation x (op s)).hom.app ((D (V)).obj Y) := by
  have h := NatTrans.congr_app (restrict_eta x u s ht) Y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id] at h
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
