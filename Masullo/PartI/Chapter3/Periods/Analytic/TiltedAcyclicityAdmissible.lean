module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Scalars

/-!
# Admissible affinoid perfectoid predicate and geometric tilted acyclicity

Paper: Complete I.3.5.3.1, p. 102, via BMS §5.1 (pp. 44–46, TeX lines 2079–2137)
and Scholze1 Definition 4.3. Tightens `AffinoidPerfectoid` and `TiltedAcyclicity`
to require (1) a single simultaneous affinoid cofiltered presentation whose own
transition maps are finite étale surjective in `analyticData X hX`, and (2) an
actual geometric morphism `u : X ⟶ (Analytification.ground c.C).space` inducing
the canonical scalar map `geometricScalars c u`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite ProEtale
open TauCeti TauCeti.AdicSpace
open AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: BMS §5.1 (TeX 2079–2084), Scholze1 Def. 4.3. An object `Y` of
`AnalyticProEtale X hX` is admissibly affinoid perfectoid if it admits a single
cofiltered presentation `W : Stages Y.obj I` whose transition maps are finite
étale surjective (`(ProEtale.analyticData X hX).transition`) and whose stages are affinoid,
together with a perfectoid completed plus ring model `PerfectoidPlus l R`. -/
@[expose] def AdmissibleAffinoidPerfectoid {X : AdicSpace.{0}}
    (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) [Fact l.Prime]
    (Y : AnalyticProEtale X hX) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  (∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (W : Stages Y.obj I),
    (∀ {i j : I} (f : i ⟶ j), (ProEtale.analyticData X hX).transition (W.F.map f)) ∧
    (∀ i, ∃ A : TateChart.{0},
      Nonempty (A.space ≅ (AnalyticEtale.toAdic X).obj (W.F.obj i)))) ∧
  ∃ (R : CommRingCat.{0}), Nonempty
    (((completedColimit (ProEtale.analyticData X hX) (analyticPlus X) l).obj (op Y)) ≅ R) ∧
    PerfectoidPlus l R

/-- Every admissibly affinoid perfectoid object satisfies the weaker `AffinoidPerfectoid`. -/
theorem AdmissibleAffinoidPerfectoid.toAffinoidPerfectoid {X : AdicSpace.{0}}
    {hX : X.IsLocallyNoetherianAnalytic} {l : ℕ} [Fact l.Prime]
    {Y : AnalyticProEtale X hX} (h : AdmissibleAffinoidPerfectoid hX l Y) :
    AffinoidPerfectoid hX l Y :=
  ⟨let ⟨I, hC, hF, W, _, hA⟩ := h.1; ⟨I, hC, hF, W, hA⟩, h.2⟩

/-- The canonical integral scalar map on an adic space over `Spa(c.C, 𝒪[c.C])`. -/
@[expose] def geometricScalars {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (u : X ⟶ (Analytification.ground c.C).space) :
    𝒪[c.C] →+* adicPlus.obj (op X) :=
  (adicPlus.map u.op).hom.comp (Specialization.groundScalars c.C)

/-- Paper: BMS Lemma 5.5 (`lem:descrperiodsheaves`, TeX 2123–2137). The two
tilted structure-sheaf assertions restricted strictly to admissibly affinoid
perfectoid objects over a geometric adic space `u : X ⟶ Spa(c.C, 𝒪[c.C])`. -/
structure AdmissibleTiltedAcyclicity {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : Prop where
  evaluation (Y : AnalyticProEtale X hX) (hY : AdmissibleAffinoidPerfectoid hX p.val Y)
      (h : ¬IsUnit (p.val : analyticPlusRing hX p.val Y)) :
    letI : Fact (¬IsUnit (p.val : analyticPlusRing hX p.val Y)) := ⟨h⟩
    Function.Bijective (analyticTiltEvaluation hX p Y)
  higher (Y : AnalyticProEtale X hX) (hY : AdmissibleAffinoidPerfectoid hX p.val Y)
      (i : ℕ) (hi : 0 < i) (a : PreTilt 𝒪[Cyclo.C c] p.val) (ha : ¬IsUnit a) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map
      (scalarAction (F := analyticTilted hX p.val)
        (analyticTiltScalars c (geometricScalars c u) hX) a) = 0

end Masullo.Foundations.PrismaticSite.AOmega
