module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Fibre

/-!
# Unconditional S1 comparison squares for `ProperBeta.algToAn`

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Discharges the temporary
`algToAn D n = globalComparison D n` hypothesis on both S1 squares (`algToAn_square` and
`algToAn_chart_square`) via `ProperBeta.algToAn_def`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing

open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale Stacks.EtaleCohomology
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] cycloGeometry

section General
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. `ProperBeta.algToAn` equals `globalComparison`. -/
theorem algToAn_eq_globalComparison [Geometry D] (n : ℕ) :
    algToAn D n = globalComparison D n :=
  (algToAn_def D n (etaleSiteTerminalIsTerminal X)).trans (globalComparison_def D n).symm

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Unconditional S1 comparison square for
`ProperBeta.algToAn` along any morphism from the spectrum of a strongly noetherian Tate ring. -/
theorem algToAn_square_unconditional {p : ℕ} [Fact p.Prime] {B : Test} [IsTateRing B.R]
    [IsStronglyNoetherian B.R] [Geometry D] (hp : IsPseudoUniformizer (p : B.R))
    (a : Spec (CommRingCat.of B.R) ⟶ X)
    (h : ∃ c : Pair.Hom (base K) B.pair, a ≫ s = sp c.toRingHom) (n : ℕ) :
    finiteEtaleMap a n ≫ affinoidComparison B hp n =
      algToAn D n ≫
        analyticRestriction (locallyNoetherian D) (test_noetherian B) (analyticChart D a h) n :=
  algToAn_square D hp a h n (algToAn_eq_globalComparison D n)

end General

section Fibre
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (A : smoothZ.FullSubcategory) (D : SchemeCover (genericStructure c A))
  {Y : Scheme.{0}} {t : Y ⟶ Spec (CommRingCat.of c.C)} (E : SchemeCover t)
  (f : Spec (CommRingCat.of (Period.coordinates c A).D) ⟶ Y)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Unconditional S1 chart comparison square for
`ProperBeta.algToAn` on the affine generic fibre of a smooth integral algebra. -/
theorem algToAn_chart_square_unconditional (hf : f ≫ t = genericStructure c A) (n : ℕ) :
    finiteEtaleMap f n ≫ finiteEtaleMap (sp (fibrePoint c A)) n ≫ fibreComparison c A n =
      algToAn E n ≫
        analyticRestriction (locallyNoetherian E) (fibre_noetherian c A)
          (fibreChart c A D ≫ D.map E f hf) n :=
  algToAn_chart_square c A D E f hf n (algToAn_eq_globalComparison E n)

end Fibre

end Masullo.Complete.BettiLattices.FormalGluing
