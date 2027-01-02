module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Normalized

/-!
# Agreement with the marked normalization comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The two strict maps to
alternating cochains recover the chosen comparison on modules in the universe
of the site. This records the map used by the normalized totalization.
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

theorem mark_factorization (j : J) :
    (P.mark c).hom.app j ≫ (L).map ((Q₀).map ((P.toAlternating c).app j)) =
      (L).map ((Q₀).map ((P.fromNormalized c).app j)) := by
  let Z := (P.nerves c).obj j
  have h := OperatorOrdinal.cochainMark_hom W Z
  erw [← Category.assoc] at h
  exact ((L).map_comp _ _).symm.trans (congrArg (L).map h)

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
