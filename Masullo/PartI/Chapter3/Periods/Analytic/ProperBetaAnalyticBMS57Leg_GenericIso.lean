module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_FiniteMap

import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedProperFinal
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover

/-!
# Invertibility on smooth proper generic fibres

Paper: Complete I.3.5.3.2, pp. 103–104. Apply ordered descent and the marked
covering criterion to the algebraic generic fibre of the smooth proper
integral model over the valuation ring. Its cover is obtained
by localizing the affine opens of the model.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open IntegralEtale ProperBeta AnalyticSite
attribute [local instance] HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
local notation "F(" g "," n ")" => etaleFunctor (padicFiber p g) n
local notation "A(" g "," s "," n ")" => siteH
  (AnalyticEtale.topology (SchemeCover.space (ModelCover.genericCover (model d g s)))) n
local notation "J(" g "," s "," k "," n ")" =>
  (Functor.obj (A(g,s,n)) (coefficients p k) : (AddCommGrpCat : Type 3))

/-- Paper: Complete I.3.5.3.2, pp. 103–104 and Sch1 Theorem 9.3, p. 75.
The actual analytification arrow is an isomorphism on the generic cover
of the smooth proper model. -/
theorem modelGeneric_isIso (h : IsProper g) (k n : ℕ) :
    IsIso (algToAnEtale (model d g s).genericCover k n) := by
  have : IsProper (structureMap d g) := modelProper d g
  let D := (model d g s).genericCover
  let E := ProperBeta.schemeCover (CategoryTheory.Limits.pullback.snd g (EtaleComparison.padicSpec p N))
  have hm : IsIso (finiteMap d g s k n) :=
    (FormalGluing.AnalyticModel.finiteMap_iff g d s E k n).mpr
      (FormalGluing.OrderedProperModel.finiteComparison_of_covers g d s E n
        (AOmega.IntegralQPeriod.Marked.coverCriterion (cyclo d)) k)
  let e := (finiteEtaleMap (fibreIso d g).hom n).app (coefficients p k)
  have : IsIso (e ≫ algToAnEtale D k n) := hm
  have : IsIso e := by
    let u : etaleFunctor (padicFiber p g) n ≅ etaleFunctor _ n :=
      { hom := finiteEtaleMap (fibreIso d g).hom n
        inv := finiteEtaleMap (fibreIso d g).inv n
        hom_inv_id := by rw [← finiteEtaleMap_comp, Iso.inv_hom_id, finiteEtaleMap_id]
        inv_hom_id := by rw [← finiteEtaleMap_comp, Iso.hom_inv_id, finiteEtaleMap_id] }
    exact (u.app (coefficients p k)).isIso_hom
  exact IsIso.of_isIso_comp_left e (algToAnEtale D k n)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
