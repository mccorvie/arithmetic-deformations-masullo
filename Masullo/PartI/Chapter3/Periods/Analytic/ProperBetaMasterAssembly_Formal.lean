module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
public import Masullo.Foundations.PrismaticSite.QCrystallinePeriod

/-!
# Formal and generic sections with the same period data

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Both the décalage and
the constants map use the derived completion of the ordinary Witt sheaf.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite AOmega InvertMu Analytification ProEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (A : Type 1) [CommRing A]

private theorem completion (p : ℕ) (M : Sheaf J (ModuleCat.{1} A)) :
    completeDerived J A p M = (completed J p M).obj := by
  let := InvertMu.enoughTowers J A
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact completeDerived_eq J A p M

end

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Y : Scheme.{0}} {g : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover g)

local notation "W₁" => (ULift (Ainf (cyclo d)) : Type 1)
local notation "J" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "b" => Specialization.scalars D
local notation "M" => analyticPeriodModule (cyclo d) b (rigid_analytic D)

/-- The Koszul tower used by the constants map computes the original generic-fibre complex. -/
theorem periodComplex_eq :
    formalPeriodComplex (cyclo d) D =
      (ConstantsArrow.RlimSheaves J W₁).obj (pKoszulTower p.val M) :=
  (analyticPeriodComplex_eq (cyclo d) b (rigid_analytic D)).trans (completion J W₁ p.val M)

section
variable [AlgebraicGeometry.IsProper g]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The μ-inverted formal comparison
on the given model, with all four defining equations discharged. -/
def formalIso :
    (invertMuLarge d).obj (formalSections (cyclo d) D) ≅
      (invertMuLarge d).obj (genericSections d D) :=
  comparisonAtPeriodData d D (Lη_eq _ _ _) (RΓ_def _ _) (RΓ_def _ _)
    ((analyticPeriodComplex_eq (cyclo d) b (rigid_analytic D)).trans (completion J W₁ p.val M))

end

/-- Derived sections of the derived p-completed constant Witt ring. -/
@[expose] def constantSections : DerivedCategory (ModuleCat.{1} d.W) :=
  (RΓ J W₁ ⋙ (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := d.W)).symm.toRingHom).mapDerivedCategory).obj
    ((ConstantsArrow.RlimSheaves J W₁).obj
      (pKoszulTower p.val ((constantSheaf J (ModuleCat.{1} W₁)).obj (ModuleCat.of W₁ W₁))))

/-- Paper: BMS Theorem 5.7. The localized map from completed constants to
the generic sections occurring in the formal comparison. -/
def constantsMap : (invertMuLarge d).obj (constantSections d D) ⟶
    (invertMuLarge d).obj (genericSections d D) :=
  (invertMuLarge d).map ((ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := d.W)).symm.toRingHom).mapDerivedCategory.map
    (ConstantsArrow.completedPeriodArrow (cyclo d) b (rigid_analytic D) ≫
      (RΓ J W₁).map (eqToHom (periodComplex_eq d D).symm)))

end Masullo.Complete.BettiLattices.ProperBetaMaster
