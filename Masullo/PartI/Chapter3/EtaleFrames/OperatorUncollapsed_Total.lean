module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Sources
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# Comparison with q-crystalline sections at every vertex

Paper: Complete I.3.5.3.1, pp. 102–103. Use the map from q-sections
to the specified q-PD envelope. This applies also when the completed intersection
is empty.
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

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u
namespace Frames

variable {J : Type u} [Category.{v} J] (P : Frames J)
open NormalizedLimit BEDecalage.Residue
local notation "W" => Ainf c
local notation "L" => CategoryTheory.Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor (Ainf c) : (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Q₀" => DerivedCategory.Q

/-- The ordinary natural restriction along the chosen q-PD envelopes. -/
def restriction : P.rings ⋙ qSections Qb ≅ P.nerves c ⋙ nerveTotalFunctor W :=
  NatIso.ofComponents
    (fun i =>
      @asIso _ _ _ _ _ (smallRes_isIso Qb (P.rings.obj i) (framePolynomial Qb (P.frame i))))
    (fun f => smallRes_slotMap c (P.rings.map f) _ _ (P.images f))

/-- The actual underlying complexes in the universe of the site. -/
@[expose] def onSite : J ⥤ DerivedCategory (ModuleCat.{1} W) :=
  P.complexes c ⋙ Q₀ ⋙ (L)

/-- The q-site comparison on all vertices and all substitutions. -/
def onModules : P.rings ⋙ qSections Qb ≅ P.onSite c :=
  P.restriction c ≪≫ Functor.isoWhiskerLeft (P.nerves c) (normalizationLimitIso W).symm ≪≫
    P.mark c

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
