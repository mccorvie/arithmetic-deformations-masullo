module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalAdmissible
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Evaluation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Constants
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The period sheaf on the localized Čech powers, up to almost isomorphism

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5 and Lemma 5.6, pp. 46–47, and
Proposition 9.14, pp. 77–80. Let `F` be a very small frame of `E` and let `f` be an arbitrary element
of `𝒪_C ⊗ E`. We apply the evaluation of the period sheaf at admissibly affinoid perfectoid objects
to the Čech powers `cechObject c F f k`.

The analytic input is always an explicit premise. It is either `AdmissibleTiltedAcyclicity` or the
statement `PerfectoidCechObligation` on integral functions modulo `p`. The scalar action on the
period sheaf is the one of `affineGenericScalars c E`.

* `cechObject_evaluation`: sections of the tilted sheaf, for nonempty `D(f)`.
* `cechObject_higher`: nonunits of the tilt of `𝒪_C` kill the higher cohomology.
* `almostAt_cechObject`, `almostAt_cechDiagram`: the period sheaf.
* `almostAt_cechObject_of_obligation`, `almostAt_cechDiagram_of_obligation`: the same conclusions
  from the obligation modulo `p`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open Masullo.ADI.Scholze AOmega.FormalLeg AlmostCech FixedCech ModMuBypass LocalizedTower
open TauCeti TauCeti.AdicSpace KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "T" => PreTilt 𝒪[Cyclo.C c] q
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q T))
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "M" => analyticPeriodModule c (affineGenericScalars c E) hn
local notation "J" => ProEtale.analyticTopology (affineGeneric c E) hn

section Object

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (k : ℕ)

/-- Paper: BMS Lemma 5.5(i), p. 46. On a Čech power over a nonempty principal open the sections of the
tilted sheaf are the tilt of the completed integral functions, given tilted acyclicity. -/
theorem cechObject_evaluation (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (h : principalOpen ψ f ≠ ⊥) :
    letI : Fact ¬IsUnit (p.val : analyticPlusRing hn p.val (cechObject c F f k)) :=
      cechCompleted_nonunit c F f k h
    Function.Bijective (analyticTiltEvaluation hn p (cechObject c F f k)) :=
  ha.evaluation _ (cechObject_admissible c F f k) (cechCompleted_nonunit c F f k h).out

/-- Paper: BMS Lemma 5.5(ii), p. 46. Nonunits of the tilt of `𝒪_C` kill the higher cohomology of the
tilted sheaf on the Čech powers, for every `f`, given the obligation modulo `p`. -/
theorem cechObject_higher (h : PerfectoidCechObligation c hn (affineGenericBase c E))
    (i : ℕ) (hi : 0 < i) (r : T) (hr : ¬IsUnit r) :
    (objectCohomology J (cechObject c F f k) i).map
      (scalarAction (F := analyticTilted hn p.val)
        (analyticTiltScalars c (geometricScalars c (affineGenericBase c E)) hn) r) = 0 :=
  higher_of_obligation h _ (cechObject_admissible c F f k) i hi r hr

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. Given
tilted acyclicity the derived evaluation of the period sheaf at the Čech power of the localized
tower is almost its evaluation, for every `f` and every degree. The period sheaf has the scalar
action of `affineGenericScalars c E`. -/
theorem almostAt_cechObject (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E)) :
    AlmostAt q α J M (op (cechObject c F f k)) := by
  rw [affineGenericScalars_eq]
  exact almostAt_period c hn (affineGenericBase c E) ha _ (cechObject_admissible c F f k)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47. The same conclusion from
almost exactness modulo `p` of coverings by affinoid perfectoid objects. -/
theorem almostAt_cechObject_of_obligation
    (h : PerfectoidCechObligation c hn (affineGenericBase c E)) :
    AlmostAt q α J M (op (cechObject c F f k)) :=
  almostAt_cechObject c F f k (DirectComparison.FrameMap.tilted c h)

end Object

section Diagram

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The almost evaluation of the period sheaf at all
terms of the diagram of the localized Čech powers, given tilted acyclicity. -/
theorem almostAt_cechDiagram (ha : AdmissibleTiltedAcyclicity c hn (affineGenericBase c E))
    (x : BasisOpens 𝓑 × SimplexCategoryᵒᵖ) : AlmostAt q α J M (op ((cechDiagram c F).obj x)) :=
  almostAt_cechObject c F (equation c x.1) x.2.unop.len ha

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The same conclusion from the obligation modulo
`p`. -/
theorem almostAt_cechDiagram_of_obligation
    (h : PerfectoidCechObligation c hn (affineGenericBase c E))
    (x : BasisOpens 𝓑 × SimplexCategoryᵒᵖ) : AlmostAt q α J M (op ((cechDiagram c F).obj x)) :=
  almostAt_cechObject_of_obligation c F (equation c x.1) x.2.unop.len h

end Diagram

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
