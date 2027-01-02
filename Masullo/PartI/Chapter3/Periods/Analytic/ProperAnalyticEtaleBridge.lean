module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Limit
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Reduction

/-!
# Étale comparison and the proper period reduction

Paper: Complete Theorems I.3.5.3.2–3, pp. 102–105. For any cover over ℂₚ,
`padicGeometry` supplies the local étale description used by `anEtale`.
The map `algToAnEtale` compares finite coefficients on the two sites.

`derivedLimitEquiv` identifies continuous cohomology with the integral
module given finite Artin comparison. The reductions `crystalline_etale_periods`
and `crystalline_etale_cokernel` each use just the same family `Comparison`
of natural period isomorphisms.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory AlgebraicGeometry IntegralEtale
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite

attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of ℂ_[p])} {t : Y ⟶ Spec (CommRingCat.of ℂ_[p])}
  (D : SchemeCover s) (E : SchemeCover t)

local notation "q" => (Subtype.mk p Fact.out : Nat.Primes)
local notation "A(" D ")" => AnalyticEtale.topology (SchemeCover.space D)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The canonical morphism
from algebraic to analytic étale cohomology with coefficients in ℤ/pᵏ. -/
def algToAnEtale (k n : ℕ) :
    (etaleFunctor X n).obj (coefficients q k) ⟶ (siteH A(D) n).obj (coefficients q k) :=
  (algToAn D n).app (coefficients q k)

/-- Compatibility with the transition maps in the coefficient tower. -/
theorem algToAnEtale_reduce (k n : ℕ) :
    (etaleFunctor X n).map (reduce q k) ≫ algToAnEtale D k n =
      algToAnEtale D (k + 1) n ≫ (siteH A(D) n).map (reduce q k) :=
  (algToAn D n).naturality (reduce q k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Naturality for every morphism
over the p-adic complex numbers, including morphisms of proper schemes. -/
theorem algToAnEtale_natural (f : X ⟶ Y) (hf : f ≫ t = s) (k n : ℕ) :
    (finiteEtaleMap f n).app (coefficients q k) ≫ algToAnEtale D k n =
      algToAnEtale E k n ≫ (analyticPullback D E f hf n).app (coefficients q k) :=
  congrArg (fun r => r.app (coefficients q k)) (algToAn_natural D E f hf n)

/-- Evaluate the finite comparison as a component of the coefficient transformation. -/
theorem algToAnEtale_app (k n : ℕ) :
    algToAnEtale D k n = (algToAn D n).app (coefficients q k) := by rfl

end Masullo.Complete.BettiLattices.ProperBeta
