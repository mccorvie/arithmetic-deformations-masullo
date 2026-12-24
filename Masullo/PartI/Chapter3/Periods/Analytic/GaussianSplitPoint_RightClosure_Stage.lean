module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightMod3

/-!
# Degree-zero classes of the finite stages are ordinary sections, for every model

Paper: Complete, Theorem I.3.5.3.2, p. 103. `stageSection_bijective`
(`ProperBetaFiniteComparison`) for the model of a smooth scheme, generalized to an arbitrary model
cover: `chartSection d D k` is bijective, and `chartSectionEquiv` is the resulting additive
equivalence.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section ChartSections

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Y : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover a)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "S(" D ")" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "I(" D ")" => InjectiveResolution.of (constantTower S(D) p.val)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart d D)) Ab₁) (op (Chart.T (rigidChart d D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k))
local notation "Cst(" D "," k ")" =>
  Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k)

private theorem rigidLevel_chartSection (k : ℕ) (x : (Sec(D,k) : Ab₁)) :
    rigidLevel d D k 0 (chartSection d D k x) =
      Ext.mk₀.{2} ((evaluate (rigidChart d D).J (rigidChart d D).terminal Cst(D,k)).symm x) := by
  let := finiteLimits (rigid_analytic D)
  exact towerEquiv_sectionClass S(D) p.val I(D) k x

/-- Paper: Complete I.3.5.3.2, p. 103. For every model, every degree-zero class of the level-`k`
derived evaluation comes from a unique ordinary section of the constant sheaf on the rigid
chart. This is `stageSection_bijective` for an arbitrary model. -/
theorem chartSection_bijective (k : ℕ) : Function.Bijective (chartSection d D k) := by
  have h : ⇑(rigidLevel d D k 0) ∘ chartSection d D k =
      ⇑(Ext.addEquiv₀.{2}).symm ∘
        ⇑(evaluate (rigidChart d D).J (rigidChart d D).terminal Cst(D,k)).symm := by
    funext x
    rw [Function.comp_apply, rigidLevel_chartSection, Function.comp_apply,
      Ext.addEquiv₀_symm_apply]
  refine ((rigidLevel d D k 0).bijective.of_comp_iff' _).mp ?_
  rw [h]
  exact (Ext.addEquiv₀.{2}).symm.bijective.comp
    (evaluate (rigidChart d D).J (rigidChart d D).terminal Cst(D,k)).symm.bijective

/-- `chartSection` as an additive equivalence. -/
def chartSectionEquiv (k : ℕ) : (Sec(D,k) : Ab₁) ≃+ stage d D 0 k :=
  { Equiv.ofBijective _ (chartSection_bijective d D k) with
    map_add' := fun x y => (rigidLevel d D k 0).injective (by
      change rigidLevel d D k 0 (chartSection d D k (x + y)) =
        rigidLevel d D k 0 (chartSection d D k x + chartSection d D k y)
      rw [map_add, rigidLevel_chartSection, rigidLevel_chartSection, rigidLevel_chartSection,
        map_add]
      exact Ext.mk₀_add _ _) }

theorem chartSectionEquiv_apply (k : ℕ) (x : (Sec(D,k) : Ab₁)) :
    chartSectionEquiv d D k x = chartSection d D k x := by rfl

end ChartSections

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
