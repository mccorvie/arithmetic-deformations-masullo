module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFrameNormalization_Realization

/-!
# The q-site computes the actual factors

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison survives restriction to
every small family of intersections, with its repeated indices, empty objects and changes
of framing.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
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


open Masullo.ADIV.PrimeComparison
attribute [local instance] lowerAllLimits lowerAllColimits
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

variable (F : I ⥤ Tuple.Factor)

/-- Restrict the full incidence diagram before resolving its q-crystalline tests. -/
@[expose] def selected : Frames I :=
  ⟨F ⋙ Tuple.Factor.rings, fun i => Tuple.Factor.frames (F.obj i),
    fun f => Tuple.Factor.images (F.map f)⟩

/-- The map from uncollapsed framed complexes to the actual factors. -/
@[expose] def toSelected : (selected F).complexes c ⟶
    F ⋙ Tuple.Factor.charts c ⋙ Marked.Boundary.source c ⋙
      ChainAlgebra.evaluation (CommRingCat.of (Ainf c)) :=
  Functor.whiskerLeft F (Tuple.Factor.toFactors c)

/-- The q-site comparison in the derived category of diagrams of modules. -/
def factorIso :
    (realize c).obj (F ⋙ Tuple.Factor.charts c ⋙ Marked.Boundary.source c ⋙
      ChainAlgebra.evaluation (CommRingCat.of (Ainf c))) ≅
    Q.obj (collectQ.obj (F ⋙ Tuple.Factor.rings ⋙ qLowerComplex b)) :=
  (@asIso _ _ _ _ _ (realize_inverts c (toSelected c F)
    (fun i => Tuple.Factor.toFactors_quasiIso c (F.obj i)))).symm ≪≫
    (selected F).complexesIso c


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
