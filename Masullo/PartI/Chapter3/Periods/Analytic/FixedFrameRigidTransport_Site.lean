module
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Stages
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms

/-!
# Rigid isomorphisms on the analytic pro-étale site

The projections from the two successive pullbacks give the unit and counit
up to natural isomorphism. Pass to the actual full subcategory of towers,
then to its sheaves for both coefficient categories.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale


section

variable {X Y : AdicSpace.{0}} (e : Y ≅ X)

private def chartComponent (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale X) :
    (baseChange e.inv hX).obj ((baseChange e.hom hY).obj U) ≅ U := by
  let V := changeObj e.hom hY U
  let W := changeObj e.inv hX V
  let f := proj e.inv hX V ≫ proj e.hom hY U
  have := (changeSquare e.hom hY U).isIso_snd_of_isIso
  have := (changeSquare e.inv hX V).isIso_snd_of_isIso
  have hf : f ≫ U.π = W.π := by
    unfold f
    rw [Category.assoc, ← (changeSquare e.hom hY U).w,
      ← Category.assoc, ← (changeSquare e.inv hX V).w, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have : IsIso f := by unfold f; infer_instance
  have hg : inv f ≫ W.π = U.π := by rw [← hf, IsIso.inv_hom_id_assoc]
  change W ≅ U
  refine ⟨homMk f hf, homMk (inv f) hg, ?_, ?_⟩
  · apply (toAdic X).map_injective
    erw [Functor.map_comp, map_homMk, map_homMk, (toAdic X).map_id, IsIso.hom_inv_id]
  · apply (toAdic X).map_injective
    erw [Functor.map_comp, map_homMk, map_homMk, (toAdic X).map_id, IsIso.inv_hom_id]

/-- The composite pullback on étale charts is naturally the identity. -/
def chartComposite (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    baseChange e.hom hY ⋙ baseChange e.inv hX ≅ 𝟭 (AnalyticEtale X) :=
  NatIso.ofComponents (chartComponent e hX hY) (by
    intro U V a
    apply (toAdic X).map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.comp_map, Functor.id_map]
    change (toAdic X).map ((baseChange e.inv hX).map ((baseChange e.hom hY).map a)) ≫
        proj e.inv hX ((baseChange e.hom hY).obj V) ≫ proj e.hom hY V =
      (proj e.inv hX ((baseChange e.hom hY).obj U) ≫ proj e.hom hY U) ≫ (toAdic X).map a
    erw [← Category.assoc, baseChange_proj e.inv hX, Category.assoc, baseChange_proj e.hom hY,
      Category.assoc]
    rfl)

/-- The comparison lifts to all the pro-étale objects in the site. -/
def proComposite (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    proChange e.hom hX hY ⋙ proChange e.inv hY hX ≅ 𝟭 (AnalyticProEtale X hX) :=
  let i := mapComposite _ _ (chartComposite e hX hY)
  NatIso.ofComponents (fun U => ObjectProperty.isoMk _ (i.app U.obj))
    (by
      intro U V f
      apply InducedCategory.hom_ext
      exact i.hom.naturality f.hom)

end

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (u : C ⥤ B) (v : B ⥤ C) [u.IsContinuous J K] [v.IsContinuous K J]

/-- Pushforward on sheaves respects inverse functors of continuous sites. -/
def pushComposite (e : u ⋙ v ≅ 𝟭 C) :
    v.sheafPushforwardContinuous A K J ⋙ u.sheafPushforwardContinuous A J K ≅
      𝟭 (Sheaf J A) :=
  have := Functor.isContinuous_comp u v J K J
  Functor.sheafPushforwardContinuousComp u v A J K J ≪≫
    Functor.sheafPushforwardContinuousIso e A J J ≪≫
    Functor.sheafPushforwardContinuousId A J

/-- An equivalence of sites induces an equivalence on sheaves by pushforward. -/
theorem pushEquivalence (i : u ⋙ v ≅ 𝟭 C) (j : v ⋙ u ≅ 𝟭 B) :
    (u.sheafPushforwardContinuous A J K).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ _ (pushComposite A K J v u j).symm
    (pushComposite A J K u v i)).isEquivalence_functor

end

/-- Change of site along a rigid isomorphism is an equivalence. -/
theorem proEquivalence {X Y : AdicSpace.{0}} (m : Y ⟶ X) [IsIso m]
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    (proChange m hX hY).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ _ (proComposite (asIso m) hX hY).symm
    (proComposite (asIso m).symm hY hX)).isEquivalence_functor

/-- On an isomorphism, the actual continuous pushforward is an equivalence. -/
theorem proPushEquivalence {X Y : AdicSpace.{0}} (m : Y ⟶ X) [IsIso m]
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (A : Type*) [Category* A] :
    ((proChange m hX hY).sheafPushforwardContinuous A
      (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)).IsEquivalence :=
  pushEquivalence A _ _ _ _ (proComposite (asIso m) hX hY)
    (proComposite (asIso m).symm hY hX)

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid
