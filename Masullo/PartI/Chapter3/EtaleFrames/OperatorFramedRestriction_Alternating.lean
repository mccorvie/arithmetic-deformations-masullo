module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Comparison

/-!
# Alternating cochains of the diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Normalize the full family of tests in one
step, retaining its maps along the incidence category.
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

attribute [local instance] enoughAll

private theorem plusQ_iso {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Limits over Δ₁ of the single
replacement compute the derived limit of the raised nerve modules, hence the
alternating cochains of the diagram of nerves. -/
def derivedAll : Q.obj ((lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj) ≅
    (positive (I ⥤ M)).obj ((alternatingCofaceMapComplex (I ⥤ M)).obj
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))) := by
  haveI := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (P.injectiveAll c)
    (P.replacementAll c).injective
  haveI := plusQ_iso c (P.resolveAll c) (P.replacementAll c).quasiIso
  haveI := plusQ_iso c (P.augmentAll c) (P.augmentAll_quasiIso c)
  exact asIso (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c))) ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.resolveAll c))))).symm ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).symm ≪≫
    (genericCompare (P.raisedNerves c)).symm


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
