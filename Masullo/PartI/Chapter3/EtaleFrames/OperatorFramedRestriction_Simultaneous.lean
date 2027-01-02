module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Spread

/-!
# Injective replacement of the diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Use a single replacement over all the
arrows as well as all the vertices of the diagram.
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

attribute [local instance] spreadAdditive

theorem enoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

attribute [local instance] enoughAll

theorem existsReplacement : Nonempty (P.restrictedAll c).obj.InjectiveResolution := by
  have : (P.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (P.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (PointResolution.model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (P.restrictedAll c).obj
  exact ⟨R⟩

/-- A single injective replacement of the restricted resolution, simultaneously
for all indices of the diagram. -/
@[expose] def replacementAll : (P.restrictedAll c).obj.InjectiveResolution := (P.existsReplacement c).some

/-- The replacement as a bounded below complex. -/
@[expose] def injectiveAll : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  ⟨(P.replacementAll c).cocomplex, (P.replacementAll c).boundedBelow⟩

/-- The resolving quasi-isomorphism. -/
@[expose] def resolveAll : P.restrictedAll c ⟶ P.injectiveAll c :=
  ObjectProperty.homMk (P.replacementAll c).ι


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
