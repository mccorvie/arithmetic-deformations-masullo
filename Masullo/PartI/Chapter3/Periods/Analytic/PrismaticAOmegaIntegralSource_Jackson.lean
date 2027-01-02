module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodChange

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Scalars
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Envelope

/-!
# Realizing the Taylor sections over the period ring in a frame

Complete I.3.5.3.1, p. 102. The framed Taylor equivalence, flat
extension, derived completion and the normalized change of coefficients
identify the completed Taylor object with the period Jackson complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise
open Masullo.ADII.Scholze.PrimeAction Masullo.ADII.Scholze.ToricNerve JacksonLog PeriodChart
open Hab.PeriodNormalization Hab.TaylorBaseChange RingTheory.Sequence
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped NormedField Valued TensorProduct Pointwise

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local instance derivedValuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance derivedValuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "I" => JacksonLog.periodIdeal c

open Masullo.ADII.Affine Hab.TaylorNatural
local notation "HC" => ToricPresentation.hCompletion
local notation "Ext" => ModuleCat.extendScalars PB
local notation "Q(" A ")" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat A)) DerivedCategory.Q
local notation "J" => ![(p.val : W), c.ξ]
variable {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)

private def flatComparison :
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.obj ((taylorCochains).obj R) ≅
      (Q(W)).obj (((Ext).mapHomologicalComplex (.up ℕ)).obj
        (((HC).mapHomologicalComplex (.up ℕ)).obj (JacksonLog.frame F).L)) := by
  have hf := periodBase_flat p.val c.C c.ε c.roots
  have : (ModuleCat.extendScalars.{0,0,0} PB).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj PB).isLeftAdjoint
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0,0,0} PB) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ModuleCat.extendScalars.{0,0,0} PB).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact (totalDerivedExtensionScalars.{0,0,0} PB).functor.mapIso (Affine.frameEquiv (JacksonLog.frame F) R (JacksonLog.fibre R)).symm ≪≫
    (nonnegativeExtensionIso PB hf).app _

private def derivedComparison :
    (derivedCompletionFunctor W J).obj ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj R)) ≅
      (Q(W)).obj (periodJackson c F) := by
  let X := ((Ext).mapHomologicalComplex (.up ℕ)).obj
    (((HC).mapHomologicalComplex (.up ℕ)).obj (JacksonLog.frame F).L)
  let d := ToricNerve.derivedTermwise (p.val : W) c.ξ
    ((Functor.const (Discrete Unit)).obj X)
    (fun _ n => (frameRegular c (JacksonLog.frame F) n).1)
    (fun _ n => (frameRegular c (JacksonLog.frame F) n).2)
  let e : ((complete I).mapHomologicalComplex (.up ℕ)).obj X ≅ periodJackson c F :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => (scalarComparison c).app ((JacksonLog.frame F).L.X n))
      (fun i j _ => ((scalarComparison c).hom.naturality ((JacksonLog.frame F).L.d i j)).symm)
  exact (derivedCompletionFunctor W J).mapIso (flatComparison c F) ≪≫
    d.choose.app (Discrete.mk ()) ≪≫ (Q(W)).mapIso e


local notation "X₀" => Functor.obj (Functor.mapHomologicalComplex Ext (ComplexShape.up ℕ))
  (Functor.obj (Functor.mapHomologicalComplex HC (ComplexShape.up ℕ)) (EtaleFrame.L (JacksonLog.frame F)))
local notation "ι" => (nonnegativeExtensionIso PB (periodBase_flat p.val c.C c.ε c.roots))
local notation "ψ" => JacksonLog.fibre R
local notation "A₀" => Functor.obj (Q(W)) (periodJackson c F)

private def toJackson :
    ((complete I).mapHomologicalComplex (.up ℕ)).obj X₀ ≅ periodJackson c F :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (scalarComparison c).app ((JacksonLog.frame F).L.X n))
    (fun i j _ => ((scalarComparison c).hom.naturality ((JacksonLog.frame F).L.d i j)).symm)

/-- The ordinary comparison by the completion unit and change of scalars. -/
def jacksonFromFlat : X₀ ⟶ periodJackson c F :=
  (NatTrans.mapHomologicalComplex (ToricNerve.unit I) (ComplexShape.up ℕ)).app X₀ ≫
    (toJackson c F).hom

theorem jacksonFromFlat_element (n : ℕ) (x : (JacksonLog.frame F).L.X n) :
    ((jacksonFromFlat c F).f n).hom
      (ToricPresentation.PeriodChange.element PB ((JacksonLog.frame F).L.X n) x) =
      includeCoeff p (periodScalars c) I x :=
  scalarComparison_hom_image c _ x

private theorem derivedComparison_unit_frame :
    (derivedCompletionUnit W J).app ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj R)) ≫ (derivedComparison c F).hom =
      (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (Affine.frameEquiv (JacksonLog.frame F) R ψ).inv ≫
        (ι).hom.app (((HC).mapHomologicalComplex (.up ℕ)).obj (JacksonLog.frame F).L) ≫
        (Q(W)).map (jacksonFromFlat c F) := by
  have hd := (ToricNerve.derivedTermwise (p.val : W) c.ξ
    ((Functor.const (Discrete Unit)).obj X₀)
    (fun _ n => (frameRegular c (JacksonLog.frame F) n).1)
    (fun _ n => (frameRegular c (JacksonLog.frame F) n).2)).choose_spec (Discrete.mk ())
  have hn := (derivedCompletionUnit W J).naturality (flatComparison c F).hom
  let t := (Q(W)).map (toJackson c F).hom
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hn.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg ((flatComparison c F).hom ≫ ·) ((reassoc_of% hd) t))).trans ?_
  let u := (NatTrans.mapHomologicalComplex (ToricNerve.unit I) (ComplexShape.up ℕ)).app X₀
  refine (congrArg ((flatComparison c F).hom ≫ ·)
    ((Q(W)).map_comp u (toJackson c F).hom).symm).trans ?_
  exact Category.assoc ((totalDerivedExtensionScalars.{0,0,0} PB).functor.map
    (Affine.frameEquiv (JacksonLog.frame F) R ψ).inv)
    ((ι).hom.app (((HC).mapHomologicalComplex (.up ℕ)).obj (JacksonLog.frame F).L))
    ((Q(W)).map (jacksonFromFlat c F))

/-- The small-universe map, written with the parameter used for the period blocks. -/
def smallJacksonAt (a : W) (ha : a = c.ξ) :
    (derivedCompletionFunctor W ![(p.val : W), a]).obj ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj R)) ≅ A₀ := by
  subst a
  exact derivedComparison c F

theorem smallJacksonAt_unit (a : W) (ha : a = c.ξ) :
    (derivedCompletionUnit W ![(p.val : W), a]).app ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj R)) ≫ (smallJacksonAt c F a ha).hom =
      (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (Affine.frameEquiv (JacksonLog.frame F) R ψ).inv ≫
        (ι).hom.app (((HC).mapHomologicalComplex (.up ℕ)).obj (JacksonLog.frame F).L) ≫
        (Q(W)).map (jacksonFromFlat c F) := by
  subst a
  exact derivedComparison_unit_frame c F

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The integral Taylor side
of the period comparison is computed by the completed Jackson complex. -/
def taylorJacksonIso :
    (taylorOverPeriod c).obj R ≅ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.obj ((Q(W)).obj (periodJackson c F)) := by
  change (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.obj ((derivedCompletionFunctor W ![(p.val : W), xi p.val c.C c.ε c.roots]).obj
    ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj R))) ≅ _
  exact (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.mapIso
    (smallJacksonAt c F _ (period_xi_eq c).symm)

theorem taylorJacksonIso_hom :
    (taylorJacksonIso c F).hom =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (smallJacksonAt c F _ (period_xi_eq c).symm).hom := by
  rfl


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource
