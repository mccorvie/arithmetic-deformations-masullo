module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePushTop
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSiteTerminal

/-!
# Evaluation of the full formal transfer

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluate the transfer from analytic cohomology to
formal sections at a terminal index, including the site décalage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable {C B T H : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T] [Category.{0} H]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (L : GrothendieckTopology H) (A : Type 1) [CommRing A]
    (u : C ⥤ B) (v : B ⥤ T) (r : C ⥤ H) (s : H ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K N] [r.IsContinuous J L] [s.IsContinuous L N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat r] [RepresentablyFlat s]
    (e : r ⋙ s ≅ u ⋙ v)

variable {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (t : I ⥤ Hᵒᵖ) (c : x ⋙ r.op ⟶ t)
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))} {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (g : Y ⟶ (derivedPush K N A v).obj Z)

open GlobalComparison
local notation "V" => (ModuleCat A : Type 2)
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ V) i
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "P₀" => derivedPush J K A u

variable (i : I) (μ : A)
local notation "E" => D (ev i)
local notation "z" => Opposite.unop (Functor.obj x i)
local notation "R" => sectionsOn A J x
local notation "S" => sectionsOn A K (x ⋙ u.op)
local notation "η" => derived μ I
local notation "L₀" => moduleLEta μ

theorem eta_terminal (hs : IsTerminal z) (X₁ : DerivedCategory (Sheaf J V)) :
    (E).map (siteUnit μ J x X₁ ≫ (R).map ((LηIso A μ J).inv.app X₁)) ≫
        (atTop J A x i hs).hom.app ((Lη J A μ).obj X₁) =
      (atRow μ i).hom.app ((R).obj X₁) ≫
        (L₀).map ((atTop J A x i hs).hom.app X₁) ≫ (etaSections J A μ hs).app X₁ := by
  let k := (LηIso A μ J).inv.app X₁
  have h := (atTop J A x i hs).hom.naturality k
  have e := site_terminal μ J x i hs X₁
  have b : (sheafEtaSections J A μ hs).app X₁ ≫ (RΓ J A).map k =
      (GlobalComparison.etaSections J A μ hs).app X₁ := by
    change ((GlobalComparison.etaSections J A μ hs).app X₁ ≫
      (RΓ J A).map ((LηIso A μ J).hom.app X₁)) ≫ _ = _
    unfold k
    erw [Category.assoc, ← (RΓ J A).map_comp, Iso.hom_inv_id_app,
      (RΓ J A).map_id, Category.comp_id]
  erw [(E).map_comp, Category.assoc, h, ← Category.assoc, e, Category.assoc,
    Category.assoc, b]

theorem transfer_terminal (hs : IsTerminal z) (ht : IsTerminal (u.obj z))
    (Y₁ : DerivedCategory (Sheaf K V)) :
    (E).map (((η).map (pushRows J K A u x Y₁).inv ≫ siteUnit μ J x ((P₀).obj Y₁)) ≫
        (R).map ((LηIso A μ J).inv.app ((P₀).obj Y₁))) ≫
        (atTop J A x i hs).hom.app ((Lη J A μ).obj ((P₀).obj Y₁)) =
      (atRow μ i).hom.app ((S).obj Y₁) ≫
        (L₀).map ((atTop K A (x ⋙ u.op) i ht).hom.app Y₁) ≫
        (L₀).map ((sectionsPush J K A u).hom.app Y₁) ≫
        (etaSections J A μ hs).app ((P₀).obj Y₁) := by
  have h := (atRow μ i).hom.naturality (pushRows J K A u x Y₁).inv
  erw [Category.assoc, (E).map_comp, Category.assoc, eta_terminal J A x i μ hs,
    ← Category.assoc, h, Category.assoc, ← (L₀).map_comp_assoc,
    push_terminal J K A u x i hs ht, (L₀).map_comp, Category.assoc]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
