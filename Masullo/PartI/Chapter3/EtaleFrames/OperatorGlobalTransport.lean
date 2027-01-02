module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalCharts
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalFormal
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalOpen
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenKummer_Atlas

/-!
# Décalage and transport on the Kummer rows

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the comparison on marked
covers to the actual atlas family. Its change law is a square in the derived
category of the entire receiving diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity Stacks.DerivedFunctor
open AnalyticSite ProEtale DerivedCech PointwiseEta CoverRows
open FormalLeg ProperPullback GlobalComparison FixedCech OpenRows
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard uliftCategory
attribute [local instance 10000] directSheafify
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "μ" => periodMu c

/-- Selecting the augmentation objects recovers the analytic opens. -/
@[expose] def rowBase (A : Atlas) :
    chooseRow A ⋙ (chartBases c A).op ≅ xA c A :=
  NatIso.ofComponents (fun i => Iso.refl ((xA c A).obj i)) (by
    intro i j u
    apply Quiver.Hom.unop_inj
    exact (X A i).analyticProObject_unique c _ _)

/-- Selecting the parent row agrees with pulling back the index. -/
@[expose] def rowIndex {A B : Atlas} (f : A ⟶ B) :
    pull f ⋙ chooseRow A ⟶ chooseRow B ⋙ (parentRow f).op where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The parent augmentation on the receiving index. -/
@[expose] def parentBase {A B : Atlas} (f : A ⟶ B) :
    chooseRow B ⋙ (parentRow f ⋙ chartBases c A).op ⟶ pull f ⋙ xA c A where
  app _ := 𝟙 _
  naturality i _ _ := Quiver.Hom.unop_inj ((X A ((pull f).obj i)).analyticProObject_unique c _ _)

/-- The unmodified complex of Witt sections of the ambient nerves. -/
@[expose] def raw (A : Atlas) : DerivedCategory (Idx A ⥤ V) :=
  pickedCochains c A.base (chooseRow A) (chartFamily c A)

/-- Simultaneously reindex the family, change the Witt sheaf and change the nerves. -/
@[expose] def rawChange {A B : Atlas} (f : A ⟶ B) :
    (D (ρ (pull f))).obj (raw c A) ⟶ raw c B :=
  pickedTransport c f.ring (parentRow f) (chooseRow A) (pull f) (chooseRow B)
    (rowIndex f) (chartFamilyChange c f)

/-- The geometric comparison before restriction of scalars. -/
@[expose] def toFormal (A : Atlas) :
    (derived μ (Idx A)).obj (raw c A) ⟶ etaRows c A.base (tA c A) :=
  coverToEta c A.base (chooseRow A) (xA c A) (atlasCover c A).1 (atlasCover c A).2
    (rowBase c A).hom (tA c A) (comparison c A).hom

theorem toFormal_iso (h : ∀ M, Marked.CoverCriterion c M) (A : Atlas) :
    IsIso (toFormal c A) := by
  refine chart_coverToEta c A ?_ ?_ h (chooseRow A) (atlasCover c A).1 (atlasCover c A).2
    (rowBase c A).hom (fun _ => Iso.refl _)
  · intro Z
    exact wittOnOpen _ _ _ c _ _ _
  · intro Z
    have : TauCeti.PreAdicSpace.IsOpenImmersion (affineGenericMap c Z.base).hom :=
      affineGeneric.isOpenImmersion_toAway c A.base Z.a
    exact wittOnOpen _ _ _ c _ _ _

theorem toFormal_change {A B : Atlas} (f : A ⟶ B) :
    (PointwiseEta.reindex μ (pull f)).hom.app (raw c A) ≫
      (derived μ (Idx B)).map (rawChange c f) ≫ toFormal c B =
    (D (ρ (pull f))).map (toFormal c A) ≫ etaChange c f := by
  refine coverToEta_transport c f.ring (parentRow f) (chooseRow A) (pull f) (chooseRow B)
    (rowIndex f) (xA c A) (pull f ⋙ xA c A) (atlasCover c A).1
    (atlasCover c A).2 (rowBase c A).hom (parentBase c f) (𝟙 _) ?_
    (tA c A) (pull f ⋙ tA c A) (comparison c A).hom
    ((Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft (pull f) (comparison c A) ≪≫
      (Functor.associator _ _ _).symm).hom (𝟙 _) ?_
    (xA c B) (atlasCover c B).1 (atlasCover c B).2 (chartFamilyChange c f)
    (chartBaseChange c f) (chartFamily_augment c f) (rowBase c B).hom (xChange c f) ?_
    (tA c B) (comparison c B).hom (tChange c f) ?_
  · intro i
    apply Quiver.Hom.unop_inj
    exact (X A ((pull f).obj i)).analyticProObject_unique c _ _
  · exact fun i _ a b => (X A i).analyticProObject_unique c a b
  · intro i
    apply Quiver.Hom.unop_inj
    exact push_unique (proChange (affineGenericMap c f.ring)
      (affineGeneric_isLocallyNoetherianAnalytic c A.base)
      (affineGeneric_isLocallyNoetherianAnalytic c B.base))
      (fun _ => (X A ((pull f).obj i)).analyticProObject_unique c) _ _ _
  · exact fun i _ a b => (X A ((pull f).obj i)).analyticProObject_unique c a b

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
