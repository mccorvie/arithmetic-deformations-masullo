module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_AffineMark
public import Masullo.PartI.Chapter3.QDeRham.HabiroNormalizedTieExact
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Nerve

/-!
# The algebra map inducing the completed first arrow

Paper: Complete I.1.6.4.3, p. 46, I.3.5.1.1, p. 98 and I.3.5.3.1, p. 102.
Track Taylor expansion through the Habiro unit, derived adjunction and
the independent finite precisions at the period ideal.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open Masullo.Complete.EInfinity AbsoluteTaylor
open CAlgEndpoint SectionLimit AlgebraTotalization Masullo.ADIV.PrimeComparison
attribute [local instance] nerveNonunit nerveComplete
open Masullo.Foundations.ChartSite Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.ADII.Hab.PrimePower.SiteProduct

local notation "Sm" => smoothRings.FullSubcategory
local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "res" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (restrictAlgebras taylor)
local notation "Qℋ" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Habiro : Type 1) ⋙ DerivedCategory.Q)
local notation "N" => TaylorNatural.normalizationIso
local notation "T" => TaylorBaseChange.restrictionIso
local notation "H" => habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit

/-- The map of the actual cosimplicial algebras on all smooth rings. -/
@[expose] def expand : HB ⟶ SB ⋙ res where
  app := taylorAlgebra
  naturality _ _ f := taylorAlgebra_natural f

variable (A : Sm)

/-- The adjoint of the named transpose at the Habiro complex. -/
@[expose] def adjoint :=
  ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _) (transpose.app A)

/-- Read the restriction as alternating cochains over the Habiro ring. -/
@[expose] def alternating :=
  (T).hom.app A ≫ (N).inv.app A ≫ (Qℋ).map (taylorCoefficients ((SB).obj A)).hom

theorem adjoint_comparison :
    habiroCohomologyUnit.app A ≫ adjoint A ≫ (T).hom.app A =
      TaylorNatural.comparison.app A := by
  rw [adjoint, transpose_fac]
  exact NatTrans.congr_app toTaylor_fac A

theorem adjoint_expand :
    habiroCohomologyUnit.app A ≫ adjoint A ≫ alternating A =
      (Qℋ).map ((affineCochains Habiro).map (expand.app A)) := by
  erw [alternating, ← Category.assoc (adjoint A), ← Category.assoc, adjoint_comparison,
    TaylorNatural.comparison, NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← (Qℋ).map_comp, taylorAlgebra_cochain A]
  rfl

/-- This equation starts on the arity-one complex of habiroAlgebraFunctor. -/
theorem habiro_adjoint :
    (H).hom.app A ≫ adjoint A ≫ alternating A =
      DerivedCategory.Q.map (habiroAlgebraToAlternating.app A) ≫
        (Qℋ).map ((affineCochains Habiro).map (expand.app A)) := by
  erw [habiroAlgebraCohomologyIso_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Category.assoc, adjoint_expand]
  rfl

/-- First extend the adjoint using the composition constraint. -/
theorem before_completion :
    baseChangeMap B =
      Functor.whiskerLeft habiroCohomology
        (totalDerivedExtensionScalarsComp.{0,0} taylor B).inv ≫
      Functor.whiskerRight transpose (totalDerivedExtensionScalars.{0,0,0} B).functor := rfl

/-- The reductions use independent exponents, including zero. -/
theorem finite_precision (k m : ℕ) :
    IsIso (Functor.whiskerRight (baseChangeMap B)
      (totalDerivedExtensionScalars.{0,0,0} (Ideal.Quotient.mk
        (Ideal.span {((p.val : ℕ) : W) ^ k, xi p.val c.C c.ε c.roots ^ m}))).functor) :=
  period_reduction p.val c.C c.ε c.roots k m

/-- The very same map on derived completion, in the site universe. -/
theorem first_completed :
    (firstComparison c).hom =
      Functor.whiskerRight (Functor.whiskerRight (baseChangeMap B)
        (derivedCompletionFunctor W J)) (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory := by
  exact congrArg (fun f => Functor.whiskerRight f
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory) (periodComparison_hom p.val c.C c.ε c.roots)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
