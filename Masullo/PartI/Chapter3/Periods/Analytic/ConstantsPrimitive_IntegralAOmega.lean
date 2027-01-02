module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerGlobalSections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections

/-!
# Integral factorization through formal AΩ

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compare the named inverse limit and the named continuous sections
using the actual specialization morphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory DerivedCategory
open TauCeti Primitive
attribute [local instance] HasDerivedCategory.standard

open CochainComplex ProEtale ConstantsArrow Analytification AnalyticSite AnalyticEtale InvertMu
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open DerivedCategory.Plus

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)

local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "Z" => formalZariski p
local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i

variable [AlgebraicGeometry.IsSeparated p]
private theorem push_bounded (R : Type 1) [CommRing R]
    (X : DerivedCategory (Sheaf T (ModuleCat.{1} R))) (h : DerivedCategory.TStructure.t.plus X) :
    DerivedCategory.TStructure.t.plus ((RνFormal R D).obj X) := by
  have : IsGrothendieckAbelian.{1} (Sheaf T (ModuleCat.{1} R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T _
  obtain ⟨b,hb⟩ := h
  exact ⟨b,Power.derived_lower_bound
    ((ν_formal D).sheafPushforwardContinuous (ModuleCat.{1} R) Z T) X b⟩

/-- Cohomology of the formal period complex after décalage, with
coefficients in the lifted Witt ring. -/
@[expose] def integralAOmegaGroup (i : ℤ) : ModuleCat.{1} A :=
  (H(i)).obj ((RΓ Z A).obj (AΩ_formal c D))

/-- Integral comparison through décalage in each cohomological degree. -/
theorem period_power_factor (i : ℤ) :
    powerFactor (periodMu c) ((H(i)).obj (wittLimit c D)) (integralAOmegaGroup c D i) := by
  have hX : DerivedCategory.TStructure.t.plus (formalPeriodComplex c D) := by
    rw [period_eq]
    exact (completedPeriod c D).property
  have hb := push_bounded c D A _ hX
  let e := targetIso c D ≪≫
    ((GlobalComparison.formalSectionsIso c D).app (formalPeriodComplex c D)).symm
  exact powerFactor_iso (periodMu c) ((H(i)).mapIso e) (Iso.refl _)
    (Power.global_factor Z A (periodMu c) _ hb i)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
