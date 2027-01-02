module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Diagrams

/-!
# The actual complexes of the envelope diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Use arity one and the natural
comparison with normalized cochains. The identification is a single natural
isomorphism before passing to a particular diagram of covers.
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

/-- The chain algebra attached to the uncollapsed diagram. -/
@[expose] def algebra : J ⥤ ChainAlgebra RW :=
  P.nerves c ⋙ (Rel)

/-- Its arity-one cochain complex. -/
@[expose] def complexes : J ⥤ CochainComplex (ModuleCat.{0} W) ℤ :=
  P.algebra c ⋙ (Ev)

/-- Normalization, extension and passage to the underlying modules of the chain algebras. -/
@[expose] def mark : P.nerves c ⋙ liftNormalizedFunctor W ≅
    P.complexes c ⋙ Q₀ ⋙ (L) :=
  Functor.isoWhiskerLeft (P.nerves c)
    (Functor.isoWhiskerRight (OperatorOrdinal.cochainMark W ≪≫
      Functor.isoWhiskerLeft (Rel) (OperatorSingleton.forgetIso RW)) (L))

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
