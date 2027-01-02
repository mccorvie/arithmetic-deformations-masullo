module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeImage

/-!
# Transfer of the named formal coefficient pullback

Paper: Complete I.3.5.3.2, pp. 103–104. Apply the transpose identity
before taking sections, then evaluate on the full diagram of opens.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory DerivedCategory Opposite
open Masullo.Complete.EInfinity Stacks.DerivedFunctor
open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open GlobalComparison AnalyticSite Analytification PullbackFinal ConstantsAssembly
open FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace PointwiseEta
section
variable {D₁ D₂ P₁ P₂ M : Type*} [Category* D₁] [Category* D₂]
    [Category* P₁] [Category* P₂] [Category* M]
    {T₁ : D₁ ⥤ P₁} {T₂ : D₂ ⥤ P₂}
    {U : D₂ ⥤ D₁} {R : P₂ ⥤ P₁} (a : U ⋙ T₁ ≅ T₂ ⋙ R)
    {V : P₁ ⥤ M} {W : P₂ ⥤ M} (p : R ⋙ V ⟶ W)
    {X X₂ : D₁} {Y Y₂ : D₂} (f : X ⟶ U.obj Y) (g : X₂ ⟶ U.obj Y₂)

theorem across_change (i : X ⟶ X₂) (j : Y ⟶ Y₂) (h : f ≫ U.map j = i ≫ g) :
    across a p f ≫ W.map (T₂.map j) = V.map (T₁.map i) ≫ across a p g := by
  have e := a.hom.naturality j
  have l := p.naturality (T₂.map j)
  dsimp only [Functor.comp_map] at e l
  unfold across
  rw [Category.assoc, ← l, ← Category.assoc, ← V.map_comp, Category.assoc, ← e,
    ← Category.assoc, ← T₁.map_comp, h, T₁.map_comp, Category.assoc, V.map_comp, Category.assoc]

end

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] {I H : Type}
  [SmallCategory I] [SmallCategory H]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B)
  [u.IsContinuous J K] [RepresentablyFlat u]
  {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
  {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
  (k : H ⥤ I) (t : I ⥤ Cᵒᵖ) (y : H ⥤ Bᵒᵖ) (s : (k ⋙ t) ⋙ u.op ⟶ y)

local notation "V" => (ModuleCat A : Type 2)
local notation "ind" => Functor.mapDerivedCategory (Functor.obj (Functor.whiskeringLeft _ _ V) k)

theorem decalage_rows (a : (derivedPull J K A u).obj M ⟶ N) :
    (refineRows A J k t (k ⋙ t) (𝟙 _) ((Lη J A x).obj M) ≫
      sectionsAcross J K u (k ⋙ t) y s ((siteAdjunction J K A u).homEquiv _ _
        ((LηPull J K A x u).app M ≫ (Lη K A x).map a))) ≫
        (sectionsOn A K y).map ((LηIso A x K).hom.app N) =
    (ind).map ((sectionsOn A J t).map ((LηIso A x J).hom.app M)) ≫
      refineRows A J k t (k ⋙ t) (𝟙 _) ((sheafifiedEta J A x).obj M) ≫
        sectionsAcross J K u (k ⋙ t) y s
          ((sheafifiedEta J A x).map ((siteAdjunction J K A u).homEquiv _ _ a) ≫
            (sheafifiedEtaPush J K A x u).app N) := by
  have h := across_change (sectionsReindex J K A u) (moveOpen A u (k ⋙ t) y s)
    ((siteAdjunction J K A u).homEquiv _ _ ((LηPull J K A x u).app M ≫ (Lη K A x).map a))
    ((sheafifiedEta J A x).map ((siteAdjunction J K A u).homEquiv _ _ a) ≫
      (sheafifiedEtaPush J K A x u).app N)
    ((LηIso A x J).hom.app M) ((LηIso A x K).hom.app N) (by
      erw [decalage_transpose, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id])
  have g := (moveIndex A t k (k ⋙ t) (𝟙 _)).naturality
    ((totalRightDerived (sheafToPresheaf J V)).map ((LηIso A x J).hom.app M))
  unfold sectionsAcross refineRows
  erw [Category.assoc, h, ← Category.assoc, ← g]
  exact Category.assoc _ _ _

end PointwiseEta
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
