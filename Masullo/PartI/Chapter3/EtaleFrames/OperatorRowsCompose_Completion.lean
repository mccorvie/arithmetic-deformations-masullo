module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Composition
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Push

/-!
# Compatibility of the completed diagram with composition

Paper: Complete I.3.5.3.1, pp. 102–103. We keep both presentations of completion and transport the Koszul
comparison to the objects used in sections on the analytic site.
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

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)

/-- Restriction of diagrams of modules along a functor. -/
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X

variable [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] (e : u ⋙ v ≅ w)


variable {I : Type} [SmallCategory I]
  (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ) (z : I ⥤ Tᵒᵖ)
  (a : x ⋙ u.op ⟶ y) (b : y ⋙ v.op ⟶ z) (c : x ⋙ w.op ⟶ z)
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F

open FixedCech ConstantsArrow CoverRows
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive


private theorem changeObjects {R S U : Type*} [Category* R] [Category* S] [Category* U]
    (F : S ⥤ R) (G : U ⥤ S) (H : U ⥤ R) (q : H ⟶ G ⋙ F)
    {r r' : R} {s s' : S} {t t' : U} (i : r' = r) (j : s' = s) (k : t' = t)
    {f : r ⟶ F.obj s} {g : s ⟶ G.obj t} {h : r ⟶ H.obj t}
    (e : h ≫ q.app t = f ≫ F.map g) :
    (eqToHom i ≫ h ≫ H.map (eqToHom k.symm)) ≫ q.app t' =
      (eqToHom i ≫ f ≫ F.map (eqToHom j.symm)) ≫
        F.map (eqToHom j ≫ g ≫ G.map (eqToHom k.symm)) := by
  subst i j k
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, e]

theorem sectionsAcross_completion
    (hc : ∀ i, (e.hom.app (x.obj i).unop).op ≫ v.op.map (a.app i) ≫ b.app i = c.app i)
    (p : ℕ) {X : Sheaf J V} {Y : Sheaf K V} {Z : Sheaf N V}
    (d : X ⟶ (u.sheafPushforwardContinuous V J K).obj Y)
    (g : Y ⟶ (v.sheafPushforwardContinuous V K N).obj Z)
    (h : X ⟶ (w.sheafPushforwardContinuous V J N).obj Z)
    (hg : h ≫ (Functor.sheafPushforwardContinuousComp' e V J K N).inv.app Z =
      d ≫ (u.sheafPushforwardContinuous V J K).map g) :
    sectionsAcross J K u x y a (completionAcross u d p) ≫
        sectionsAcross K N v y z b (completionAcross v g p) =
      sectionsAcross J N w x z c (completionAcross w h p) := by
  refine sectionsAcross_triangle J K N A u v w e x y z a b c _ _ _ hc ?_
  have := inverseImageLex J K A u
  have := inverseImageLex K N A v
  have := inverseImageLex J N A w
  have := completeTowerInjectives J A
  have := completeTowerInjectives K A
  have := completeTowerInjectives N A
  have ht := koszulCompletionPush_comp J K N A u v w e p d g h hg
  exact changeObjects (derivedPush J K A u) (derivedPush K N A v) (derivedPush J N A w)
    (derivedPushComparison J K N A u v w e) (completeDerived_eq J A p X)
    (completeDerived_eq K A p Y) (completeDerived_eq N A p Z) ht

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
