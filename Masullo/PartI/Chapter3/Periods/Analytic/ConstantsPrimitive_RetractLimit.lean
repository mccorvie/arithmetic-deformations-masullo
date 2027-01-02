module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RetractStage

/-!
# The analytic derived limit of a retract

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The splitting survives passage to the analytic limit by the finite
Mittag-Leffler condition in each degree.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open scoped NormedField Valued TensorProduct

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Tₚ" => Localization.Away d.μ
local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b)

local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H(" i ")" => DerivedCategory.homologyFunctor (ModuleCat Rₚ : Type 2) i

variable [IsProper a] [IsProper b] (f : Y ⟶ Z) (r : Z ⟶ Y)

/-- Pullbacks between proper models that split on the models also
split on analytic cohomology when the larger tower has finite stages. -/
theorem analyticMap_section (hf : f ≫ b = a) (hr : r ≫ a = b) (hfr : f ≫ r = 𝟙 Y)
    (hst : ∀ k n : ℕ, Finite (stage d E n k)) (i : ℤ) (x : analyticH d D i) :
    analyticMap d D E f hf i (analyticMap d E D r hr i x) = x := by
  by_cases hi : i < 0
  · have := ModuleCat.subsingleton_of_isZero (analyticH_negative d D i hi)
    exact Subsingleton.elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hu := projection_lift d D n (stage_finite_of_section d D E f r hf hr hfr hst)
    (fun k => projection d D n k x)
    (fun k => ConcreteCategory.congr_hom (projection_reduce d D n k) x)
  refine hu.unique (fun k => ?_) (fun _ => rfl)
  erw [← ConcreteCategory.comp_apply, projection_natural, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (analyticMap d E D r hr n), projection_natural,
    ConcreteCategory.comp_apply, stagePull_section d D E f r hf hr hfr]

/-- The splitting gives finite generation over the lifted coefficient ring,
without commuting a scalar extension with the derived limit. -/
theorem primitive_source_finite_of_section (hf : f ≫ b = a) (hr : r ≫ a = b) (hfr : f ≫ r = 𝟙 Y)
    (hst : ∀ k n : ℕ, Finite (stage d E n k))
    (hfin : ∀ i, Module.Finite Rₚ ((H(i)).obj (etaleLimit (cyclo d) E))) (i : ℤ) :
    Module.Finite Rₚ ((H(i)).obj (etaleLimit (cyclo d) D)) := by
  have := hfin i
  let u := (H(i)).map (ConstantsAssembly.etalePullback (cyclo d) D E f hf)
  let v := (H(i)).map (ConstantsAssembly.etalePullback (cyclo d) E D r hr)
  exact Module.Finite.of_surjective u.hom fun x =>
    ⟨v x, analyticMap_section d D E f r hf hr hfr hst i x⟩

end Masullo.Complete.BettiLattices.ProperBetaBMS57
