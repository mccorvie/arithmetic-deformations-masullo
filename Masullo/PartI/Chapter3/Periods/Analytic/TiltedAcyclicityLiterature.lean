module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
import Masullo.Meta.StandardResult

/-!
# Cited literature result for tilted structure-sheaf acyclicity on affinoid perfectoids

Holds the owner-signed external literature theorem from B. Bhatt, M. Morrow,
and P. Scholze, *Integral p-adic Hodge theory* (Publ. Math. IHÉS 128, 2018),
Lemma 5.6 (`lem:descrperiodsheaves`, PDF p. 47 following Remark 5.5; local TeX lines 2123–2137), declared via
`public standard_result` so kernel checks and `#print axioms` track it
separately from open proof obligations.

No other declaration belongs in this module.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open TauCeti

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Standard result: B. Bhatt, M. Morrow, and P. Scholze, *Integral p-adic Hodge theory*
(Publ. Math. IHÉS 128, 2018), Lemma 5.6 (`lem:descrperiodsheaves`, printed/PDF p. 47 following Remark 5.5; identifier retains `bms_5_5` from earlier draft numbering;
local `papers/bhatt-scholze/BMS/integralpadicHodge.tex`, lines 2123–2137).
For any locally Noetherian analytic adic space `X` equipped with a geometric morphism
`u : X ⟶ Spa(c.C, 𝒪[c.C])` over the mixed-characteristic perfectoid field `c.C`,
every admissibly affinoid perfectoid object `Y ∈ X_proet` (having a single cofiltered
affinoid presentation with finite étale surjective transitions and perfectoid completed
plus ring `R^+`) satisfies `R^{+♭} ≃ 𝒪̂_{X^♭}^+(Y)` via `analyticTiltEvaluation` and
`𝔪^♭ · H^i(Y, 𝒪̂_{X^♭}^+) = 0` for all `i > 0` with respect to the full maximal ideal
`{a : PreTilt 𝒪[c.C] p | ¬IsUnit a}`. -/
public standard_result bms_5_5_tilted_acyclicity
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Masullo.Foundations.PrismaticSite.Analytification.ground c.C).space) :
    AdmissibleTiltedAcyclicity c hX u

end Masullo.Foundations.PrismaticSite.AOmega
