module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Global

/-!
# Changing coefficient universe with two presentations of the ring
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (derivedByModel injectiveModel injectiveModel_injective
  toInjectiveModel exists_injectiveModel)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "der(" H ")" => Functor.rightDerivedFunctorPlus H
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

open VerticalTotal DiagramRoof Masullo.Foundations.ChartSite
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] ModuleCat.hasLimitsOfShape

variable {R S : Type u} [CommRing R] [CommRing S] {J : Type u} [SmallCategory J]
  (V : ModuleCat.{u} R ⥤ ModuleCat.{u+1} S)
  [V.Additive] [PreservesLimitsOfSize.{u,u} V] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- Apply the same exact functor to each term. -/
@[expose] def liftAt (J : Type u) [SmallCategory J] (V : ModuleCat.{u} R ⥤ ModuleCat.{u+1} S) :
    (J ⥤ ModuleCat.{u} R) ⥤ J ⥤ ModuleCat.{u+1} S :=
  (Functor.whiskeringRight J _ _).obj V

instance instLiftAtAdditive : (liftAt J V).Additive where
  map_add := NatTrans.ext (funext fun _ ↦ V.map_add)

instance instLiftAtLimits : PreservesFiniteLimits (liftAt J V) :=
  ⟨fun I _ _ ↦ inferInstanceAs (PreservesLimitsOfShape I ((Functor.whiskeringRight J _ _).obj V))⟩

instance instLiftAtColimits : PreservesFiniteColimits (liftAt J V) :=
  ⟨fun I _ _ ↦ inferInstanceAs (PreservesColimitsOfShape I ((Functor.whiskeringRight J _ _).obj V))⟩

/-- Preserve derived limits of bounded below diagrams by an exact lift. -/
@[expose] def mixedLimit (hv : (liftAt J V).PreservesInjectiveObjects)
    (K : J ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (P : CochainComplex (J ⥤ ModuleCat.{u+1} S) ℕ) (hp : ∀ n, Injective (P.X n))
    (e : Plus.Q.obj (extendPlus (degreewise.obj (K ⋙ V.mapHomologicalComplex upN))) ≅
      Plus.Q.obj (extendPlus P)) :
    V.mapDerivedCategoryPlus.obj (sections (plus K)) ≅
      Plus.Q.obj (extendPlus ((lim.mapHomologicalComplex upN).obj P)) := by
  letI := enoughLarge S J
  letI := limAdditive S J
  let G : (J ⥤ ModuleCat.{u+1} S) ⥤ ModuleCat.{u+1} S := lim
  letI : G.Additive := limAdditive S J
  let t : liftAt J V ⋙ G ≅ (lim : (J ⥤ ModuleCat.{u} R) ⥤ _) ⋙ V := (preservesLimitNatIso V).symm
  let b : extendPlus (degreewise.obj (K ⋙ V.mapHomologicalComplex upN)) ≅
      cx(liftAt J V).obj (plus K) := mapExtension (liftAt J V) (degreewise.obj K)
  exact (exchange lim G (liftAt J V) V t (plus K)).symm ≪≫
    der(G).mapIso ((Plus.Q.mapIso b).symm ≪≫ e) ≪≫ (computed G P hp).symm

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
