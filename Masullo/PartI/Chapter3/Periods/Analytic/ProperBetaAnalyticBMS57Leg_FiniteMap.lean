module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Model

/-!
# The finite comparison map on the generic cover

Paper: Complete I.3.5.3.2, pp. 103–104. This map is used in the proof
of its invertibility on smooth proper arithmetic models.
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

/-- Transfer along the iterated pullback, then analytify. -/
@[expose] def finiteMap (k n : ℕ) :
    (F(g,n)).obj (coefficients p k) ⟶ J(g,s,k,n) :=
  (finiteEtaleMap (fibreIso d g).hom n).app (coefficients p k) ≫
    algToAnEtale (model d g s).genericCover k n

end Masullo.Complete.BettiLattices.ProperBetaBMS57
