module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_AtIndex

/-!
# Restriction to each framed nerve

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the small-envelope theorem at the
polynomial presentation of the chosen frame.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)


open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

attribute [local instance] limAllAdditive limTestAdditive

theorem restrict_quasiIso (i : I) :
    QuasiIso (((qLower b).mapHomologicalComplex upZ).map (((P.restrictMap c).app i).hom ≫
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((CategoryTheory.evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom))) := by
  let G := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((CategoryTheory.evaluation I M).obj i)
  let w : (P.restricted c).obj i ⟶ G.mapCochainComplexPlus.obj (P.injectiveAll c) :=
    G.mapCochainComplexPlus.map (P.resolveAll c)
  have hw : QuasiIso w.hom := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    have h := (HomologicalComplex.quasiIso_iff_evaluation (P.replacementAll c).ι).mp
      (P.replacementAll c).quasiIso n
    have h' := (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    exact h'
  have hT (n : ℤ) : Injective ((G.mapCochainComplexPlus.obj (P.injectiveAll c)).obj.X n) := by
    have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
    have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
    have := whiskerEvaluation_injective (D := AsSmall.{1} SimplexCategory) (B := M) i
    exact G.injective_obj_of_injective ((P.replacementAll c).injective n)
  obtain ⟨e, he⟩ := submap_transfer F(i) N (P.index c i) w hw hT
  have hi : IsIso ((lowerSections W).map
      (diagramRestriction (qO b (P.rings.obj i)).obj (P.index c i))) :=
    smallRes_isIso b (P.rings.obj i) (framePolynomial b (P.frame i))
  have hq : Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w) =
      (((sectionsIso N).app (op F(i))).hom ≫
        diagramRestriction ((forgetPoint F(i)).leftOp ⋙ N) (P.index c i)) ≫ e.inv :=
    (Iso.eq_comp_inv e).mpr he
  have e₁ : (lowerSections W).map
      (Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w)) =
      ((lowerSections W).map ((sectionsIso N).app (op F(i))).hom ≫
        (lowerSections W).map (diagramRestriction ((forgetPoint F(i)).leftOp ⋙ N) (P.index c i))) ≫
          (lowerSections W).map e.inv :=
    (congrArg (lowerSections W).map hq).trans (((lowerSections W).map_comp _ _).trans
      (congrArg (· ≫ _) ((lowerSections W).map_comp _ _)))
  have hl : IsIso ((lowerSections W).map
      (Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w))) :=
    (congrArg IsIso e₁).mpr (IsIso.comp_isIso' (IsIso.comp_isIso'
      ((lowerSections W).mapIso ((sectionsIso N).app (op F(i)))).isIso_hom hi)
      ((lowerSections W).mapIso e.symm).isIso_hom)
  have hQ : IsIso (Q.map ((lowerChains b).map
      (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w))) :=
    (NatIso.isIso_map_iff (lowerChainsIso b) _).mpr hl
  exact (isIso_Q_map_iff_quasiIso _ _).mp hQ


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
