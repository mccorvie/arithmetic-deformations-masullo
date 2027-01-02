module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Index
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Derived

/-!
# First restricting the large family

Paper: Complete I.3.5.3.1, pp. 102–103. Selecting after restriction to a new large family gives the same sections as selecting directly along the composite.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable {C B L : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} L]
    {I : Type} [SmallCategory I] {A : Type 1} [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" J:max => totalRightDerived (sheafToPresheaf J V)

open CoverRows

variable {L' : Type 1} [Category.{0} L'] {J : GrothendieckTopology C}
    (r : L' ⥤ L) (v : I ⥤ L'ᵒᵖ)
    (T : L ⥤ C) (x : I ⥤ Cᵒᵖ)
    (a : v ⋙ (r ⋙ T).op ⟶ x)
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}


private theorem derive_identity {B H : Type 2} [Category.{1} B] [Category.{1} H]
    [Abelian B] [Abelian H] (F : B ⥤ H) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 (D F) := by
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso B (.up ℤ))
  intro Z
  have e : (NatTrans.mapHomologicalComplex (𝟙 F) (.up ℤ)).app Z = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    rfl
  erw [NatTrans.mapDerivedCategory_app_Q_obj, e, Q.map_id, Category.id_comp,
    Iso.hom_inv_id_app, NatTrans.id_app]
  rfl

theorem selectSections_reindex (X : DerivedCategory (Sheaf J V)) :
    (D (ρ v)).map (reindexTarget T r X).hom ≫ selectSections v (r ⋙ T) x a X =
      (Functor.mapDerivedCategoryCompIso (ρ r.op) (ρ v)).hom.app (sectionsOver J A T X) ≫
        selectSections (v ⋙ r.op) T x a X := by
  have h := forward_paste (ρ T.op) (ρ r.op) (ρ (r ⋙ T).op) (ρ v) (ρ (v ⋙ r.op)) (ρ x)
    (𝟙 _) (𝟙 _) ((Functor.whiskeringLeft _ _ V).map a)
    ((Functor.whiskeringLeft _ _ V).map a)
    (by
      intro F
      dsimp only [NatTrans.id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]) ((S J).obj X)
  erw [forward_eq (ρ T.op) (ρ r.op) _ (𝟙 _), forward_eq (ρ r.op) (ρ v) _ (𝟙 _),
    derive_identity, derive_identity, Category.comp_id,
    Category.comp_id] at h
  exact h

theorem selected_reindex {M : DerivedCategory (Lᵒᵖ ⥤ V)}
    (m : M ⟶ sectionsOver J A T X) :
    selected v (r ⋙ T) x a ((D (ρ r.op)).map m ≫ (reindexTarget T r X).hom) =
      (Functor.mapDerivedCategoryCompIso (ρ r.op) (ρ v)).hom.app M ≫
        selected (v ⋙ r.op) T x a m := by
  have hn := (Functor.mapDerivedCategoryCompIso (ρ r.op) (ρ v)).hom.naturality m
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  unfold selected
  erw [Functor.map_comp, Category.assoc, selectSections_reindex r v T x a,
    ← Category.assoc, hn, Category.assoc]
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
