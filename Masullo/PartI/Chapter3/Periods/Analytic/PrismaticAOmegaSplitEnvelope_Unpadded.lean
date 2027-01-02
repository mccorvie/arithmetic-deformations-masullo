module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Period
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Slots
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence

/-!
# Pointed envelopes for every very small frame

Paper: Complete I.3.5.3.1–2, pp. 102–104. For each simplex split the redundant-slot idempotent on the completed period chart. This gives the original polynomial presentation, with no extra generators and no regular lift hypothesis.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open Masullo.ADII Masullo.ADII.Scholze
open scoped Classical

open CategoryTheory Opposite TauCeti
open scoped TensorProduct NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "B" => QBase.period c

open DirectComparison.Starred.Frame
variable {E : smoothZ.FullSubcategory} {F : VerySmallFrame E.obj} (D : Stabilized F)
local notation "r" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "P" => framePolynomial B F
local notation "Q" => present c D.q E (JacksonLog.fibre E)

open Masullo.ADII.Scholze.ToricNerve

theorem exact_nonempty (m : SimplexCategory) (F : VerySmallFrame E.obj) :
    Nonempty (SmallEnvelope (QBase.period c) E (framePolynomial (.period c) F) m) := by
  let Z := stabilize F
  let e := periodEnvelope c Z.q E (JacksonLog.fibre E) m
  exact (stabilizedPadding c Z).envelope_nonempty e
    (supports_chart c ((cech Z.q).obj m) E (JacksonLog.fibre E))

/-- Pointed envelopes for the actual frame polynomial of an arbitrary
very small smooth chart over the integral period base. -/
@[expose, instance_reducible] def frameEnvelopes (F : VerySmallFrame E.obj) :
    SmallEnvelopes (QBase.period c) E (framePolynomial (.period c) F) where
  env m := (exact_nonempty c m F).some

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
