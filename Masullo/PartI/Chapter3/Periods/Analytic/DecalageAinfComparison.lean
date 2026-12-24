module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Expansion
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Divisors
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Triangle
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Tensor
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower

/-!
# Décalage and the almost comparison on a Kummer tower

Paper: Complete I.3.5.3.1, p. 102. BhattBMS Lemmas 5.9 and 5.14, BMS §9.

* `bmsDecalageQuotientNatIso` computes the reduction of décalage naturally.
* `moduleLEta_triangle` tests the comparison cone after inverting f and modulo f.
* `isIso_moduleLEta_of_wittIntersection` uses the full BMS intersection.
* `niceIntersection` and `towerNiceIntersection` establish the stronger countable
  criterion from the coefficient expansion. The factors here are the ξᵣ of BMS §3.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart

section Tower

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]
  {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

local notation "C₀" =>
  Q.obj (HomologicalComplex.extend (continuousCochains c b U) ComplexShape.embeddingUpNat)

/-- Paper: BMS §9, lem:niceintersection, for the continuous cochains
of the tower with the given expansion over the integral coefficients M.
The common denominator can vary with the monomial. -/
public theorem towerNiceIntersection
    (I : Ideal W) [IsAdicComplete I M] (hpI : (q : W) ∈ I) (hI : cyclotomicQuotient c ∈ I)
    (hd : ∃ k : ℕ, I^k ≤ span {(q : W)} ⊔ span {μ}) :
    letI := (towerScalars c b U).toAlgebra
    ∀ (_ : RestrictedKoszulExpansion c I M (towerDiff c b U)) (i : ℤ),
      DividedIntersection c ((homologyFunctor (ModuleCat.{0} W) i).obj C₀) := by
  let := (towerScalars c b U).toAlgebra
  intro X i
  have := (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (towerCochainMap_quasiIso c b U)
  let e := asIso (Q.map (HomologicalComplex.extendMap (towerCochainMap c b U)
    ComplexShape.embeddingUpNat))
  exact niceIntersection c C₀ I hpI hI hd (towerDiff_commute c b U) X e i

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf applied to continuous cochains.
The expansion discharges hypothesis (iii), leaving derived completeness,
the almost comparison modulo p, and injectivity on décalaged cohomology. -/
public theorem towerLEtaComparison
    (I : Ideal W) [IsAdicComplete I M] (hpI : (q : W) ∈ I) (hI : cyclotomicQuotient c ∈ I)
    (hd : ∃ k : ℕ, I^k ≤ span {(q : W)} ⊔ span {μ})
    {E : DerivedCategory (ModuleCat.{0} W)} (g : C₀ ⟶ E)
    (hC : completeCohomology (q : W) C₀) (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g)
    (hi : ∀ i, Function.Injective ((homologyFunctor (ModuleCat.{0} W) i).map ((moduleLEta μ).map g))) :
    letI := (towerScalars c b U).toAlgebra
    RestrictedKoszulExpansion c I M (towerDiff c b U) → IsIso ((moduleLEta μ).map g) := by
  let := (towerScalars c b U).toAlgebra
  intro X
  exact isIso_moduleLEta_of_almost c g hC hE ha hi (towerNiceIntersection c b U I hpI hI hd X)

end Tower

end Masullo.Foundations.PrismaticSite.AOmega
