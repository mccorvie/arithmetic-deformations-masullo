module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Alternating

/-!
# Computing the simultaneous q-complex

Paper: Complete I.3.5.3.1, pp. 102–103. The alternating cochains of the lifted
diagram compute the q-site complex in the derived category of diagrams.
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

theorem lowerAllLimits :
    PreservesFiniteLimits ((Functor.whiskeringRight I M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩

theorem lowerAllColimits :
    PreservesFiniteColimits ((Functor.whiskeringRight I M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩

local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

attribute [local instance] lowerAllLimits lowerAllColimits

/-- The alternating cochains of the raised diagram of nerves. -/
@[expose] def alternatingAll : CochainComplex (I ⥤ M) ℕ :=
  (alternatingCofaceMapComplex (I ⥤ M)).obj ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))

/-- Paper: BS Remark 16.16, p. 113. The alternating cochains of the diagram
of small nerves compute the coherent q-crystalline complex of the diagram. -/
def alternatingSite : (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≅
    Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) := by
  haveI : IsIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  exact (Lw).mapDerivedCategory.mapIso (P.derivedAll c).symm ≪≫
    (Lw).mapDerivedCategoryFactors.app _ ≪≫
    (asIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)))).symm


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
