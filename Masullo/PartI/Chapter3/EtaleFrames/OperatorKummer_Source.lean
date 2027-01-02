module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Detection
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# Changes over the identity on the source

Paper: Complete I.3.5.3.1, pp. 102–103. Restriction to the pointed envelope is invertible. The square for the named restriction verifies that each vertical map is a weak equivalence on the actual chain algebras.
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

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed

open OperatorDescent NormalizedLimit

variable {X Y : Marked c}

theorem over_iso (a : X ⟶ Y) (ha : OverId (forgetLists c) a) : IsIso a.ring := by
  obtain ⟨e,he⟩ := ha
  have hi : IsIso ((forgetLists c).map a) := by rw [he]; infer_instance
  exact (Unmarked.baseFunctor c).map_isIso ((forgetLists c).map a)

theorem total_iso (a : X ⟶ Y) (ha : OverId (forgetLists c) a) :
    IsIso (nerveTotalMap (slotMap c a.ring X.frame Y.frame a.integral)) := by
  have hi := over_iso c a ha
  let P := framePolynomial Qb X.frame
  let L := framePolynomial Qb Y.frame
  have hx := smallRes_isIso Qb X.base P
  have hy := smallRes_isIso Qb Y.base L
  have hu : IsIso ((qSections Qb).map a.ring ≫ smallRes Qb Y.base L) := inferInstance
  rw [smallRes_slotMap c a.ring X.frame Y.frame a.integral] at hu
  exact (isIso_comp_left_iff _ _).mp hu

theorem envelopes_weak (a : X ⟶ Y) (ha : OverId (forgetLists c) a) :
    QuasiIso ((ChainAlgebra.evaluation RW).map ((envelopes c).map a)) :=
  OperatorOrdinal.weak_of_total _ (total_iso c a ha)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
