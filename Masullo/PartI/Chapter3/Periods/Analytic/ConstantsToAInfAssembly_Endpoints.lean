module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback

/-!
# The named formal and generic period complexes after inverting μ
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open InvertMu Masullo.Complete.BettiLattices

section

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
  (R : Type 1) [CommRing R]

/-- The named derived sections functor computes the same limit of sections. -/
theorem sections_eq : RΓ J R = globalSections J R := RΓ_def J R

/-- The named décalage is the one used in the localization comparison. -/
theorem decalage_eq (x : R) : Lη J R x = sheafDecalage J x := Lη_eq J R x

/-- The bounded below completion recovers the named derived completion. -/
theorem completion_eq (n : ℕ) (M : Sheaf J (ModuleCat.{1} R)) :
    completeDerived J R n M = (completed J n M).obj := by
  let := InvertMu.enoughTowers J R
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact completeDerived_eq J R n M

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "R" => ULift (Ainf c)

/-- Paper: BMS Definition 5.4(vi), p. 46. Keep the bounded below witness
for the named period complex. -/
theorem period_eq : formalPeriodComplex c D = (completedPeriod c D).obj :=
  (formalPeriodComplex_eq c D).trans (completion_eq T R l.val (formalPeriodModule c D))

/-- Paper: Complete I.3.5.3.2, p. 103. Specialize the natural comparison
to the completed period complex, with the lifted period coefficients. -/
def formalGeneric [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    (invertMu (periodMu c)).obj (formalSections c D) ≅
      (localizeModules (periodMu c) (Localization.Away (periodMu c))).obj
        ((RΓ T R).obj (formalPeriodComplex c D)) :=
  formalSectionsComparison c D (decalage_eq _ _ _) (sections_eq _ _) (sections_eq _ _)
    (period_eq c D)

end

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorem 14.3(iv), p. 120.
The specified period data give the comparison over the original localized
Witt ring without any additional equations. -/
def formalGenericLarge {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p) [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    (invertMuLarge d).obj (formalSections (cyclo d) D) ≅
      (invertMuLarge d).obj (genericSections d D) :=
  comparisonAtPeriodData d D (decalage_eq _ _ _) (sections_eq _ _) (sections_eq _ _)
    (period_eq _ D)

section

/-- Defining formula for `formalGeneric`. -/
theorem formalGeneric_eq {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    formalGeneric c D =
      formalSectionsComparison c D (decalage_eq _ _ _) (sections_eq _ _) (sections_eq _ _)
        (period_eq c D) := by
  rfl

/-- Defining formula for `formalGenericLarge`. -/
theorem formalGenericLarge_eq {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p) [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    formalGenericLarge d D =
      comparisonAtPeriodData d D (decalage_eq _ _ _) (sections_eq _ _) (sections_eq _ _)
        (period_eq _ D) := by
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
