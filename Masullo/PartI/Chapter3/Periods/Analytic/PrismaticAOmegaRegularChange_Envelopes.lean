module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRegularChange_Regular
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Arbitrary
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence

/-!
# Regular equations on the common frame

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the proved envelopes of the labelled toric lift for each simplex of the target and the common refinement.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

open CategoryTheory Masullo.Complete.EInfinity.BEPeriods
open TauCeti EnlargedKummer IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
local notation "B" => QBase.period c

theorem regular_present (L : FrameLiftData F) :
    present c L.equations E L.fibre = framePolynomial B F := by
  have ha : periodLabel L.equations E L.fibre = fun j => (F.units.equivFin.symm j).val.val :=
    funext L.labels
  unfold present framePolynomial
  simp only [ha]

/-- The envelope family built on the given regular lift of the integral generators. -/
@[expose, instance_reducible] def regularEnvelopes (L : FrameLiftData F) :
    SmallEnvelopes B E (framePolynomial B F) :=
  (regular_present c F L) ▸ periodEnvelopes c L.equations E L.fibre

/-- Adding the images of all the source generators preserves existence of a regular lift. -/
theorem joint_regular (L : FrameLiftData G) :
    Nonempty (FrameLiftData (jointFrame f F G)) :=
  regular_enlargement G (jointFrame f F G) L (fun _ h => Finset.mem_union_left _ h)

/-- The additional envelopes used for comparing arbitrary frames are built
over the same lift as the target. -/
@[expose, instance_reducible] def jointEnvelopes (L : FrameLiftData G) :
    SmallEnvelopes B E' (framePolynomial B (jointFrame f F G)) :=
  regularEnvelopes c (jointFrame f F G) (joint_regular f F G L).some

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
