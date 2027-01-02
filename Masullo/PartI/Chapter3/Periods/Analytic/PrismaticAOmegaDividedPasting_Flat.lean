module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Edges

/-!
# The divided diagram on ordinary scalar extension

Paper: Complete I.3.5.3.1, pp. 102–103. Use the total comparison to paste the two strict divided squares before passing to the completed source.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Masullo.ADII.Scholze.ToricNerve Hab.PeriodNormalization Hab.TaylorBaseChange
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open JacksonLog Masullo.ADI.Primewise PeriodChart ToricPresentation PeriodChange
open IntegralSource
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockValuationNonunit blockValuationComplete
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid

local notation "S" => Polynomial ℤ
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "b" => coeff c F
local notation "U" => presentation F
local notation "V" => units c F
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "a₀" => towerBase c b V
local notation "K" => towerKoszul c b V
local notation "D₀" => Frame.point c F
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "H" => Functor.mapHomologicalComplex hCompletion (ComplexShape.up ℕ)
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)

open Masullo.ADII.Hab.TaylorNatural BlockEvaluation FixedCech GlobalComparison
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid labelledBase
  HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
variable (D : Stabilized F)
open scoped Simplicial
local notation "PCT" => Functor.obj (periodCochains p c.C c.ε c.roots) (ToricNerve.cech (Stabilized.q D))
local notation "Dₙ" k:max => Functor.obj (ToricNerve.cech (Stabilized.q D)) (SimplexCategory.mk k)
local notation "a" => ModuleCat.extendRestrictScalarsAdj PB
local notation "φ" => JacksonLog.fibre E
local notation "L₀" => EtaleFrame.L (JacksonLog.frame F)
local notation "cmp" => FramedPresentation.comparison (framed F)
local notation "j₀" => jacksonToTower c F
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "QW" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀) ⋙ DerivedCategory.Q
local notation "N" => Affine.normalize (Affine.finiteCech (Stabilized.T D))
local notation "ι₀" => nonnegativeExtensionIso PB (periodBase_flat p.val c.C c.ε c.roots)
local notation "p₀" => jacksonToTower c F ≫ liftKoszul c F
local notation "q₀" => blockMap c F D ≫ towerCochainMap c b V
open Masullo.ADI.Scholze FixedAssembly
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : WittVector p.val (PreTilt 𝒪[c.C] p.val)))
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat W₀)
local notation "CC" => continuousCochains c b V

private theorem iotaIso : IsIso ((Qh).map ((H).map (U).iota)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff ((H).map (U).iota)
      ComplexShape.embeddingUpNat).mpr (U).quasiIso_iota_completedBase)

theorem divided_edges (v₀ : (L).obj N ⟶ PCT)
    (hv : ∀ (n : ℕ) (z : Affine.normalizedTerm (Affine.finiteCech D.T) n),
      ((v₀.f n).hom (((a).unit.app ((N).X n)).hom z)).val = BlockEvaluation.specialize c (Dₙ n) z.val) :
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.map
        (frameEquiv (JacksonLog.frame F) E φ).inv ≫
      (ι₀).hom.app ((H).obj L₀) ≫ (QW).map (jacksonFromFlat c F) ≫
        DerivedCategory.Q.map (dividedLeft c F) =
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (liftIso D.T E φ).inv ≫
      (ι₀).hom.app N ≫ (QW).map v₀ ≫ DerivedCategory.Q.map (dividedRight c F D) := by
  obtain ⟨m₀, hi, hj⟩ := D.zigzag
  refine along_total (Qh) DerivedCategory.Q (totalDerivedExtensionScalars.{0,0,0} PB).functor
    ((L) ⋙ (Ext)) (ι₀).hom ((H).map (U).iota) ((H).map (cmp ≫ (U).eta)) D.normalizedInclusion
    (frameEquiv (JacksonLog.frame F) E φ) (liftIso D.T E φ).inv m₀
    (dividedTotal c F) ((Ext).map (jacksonFromFlat c F)) ((Ext).map v₀)
    (dividedLeft c F) (dividedRight c F D)
    hi ?_ (divided_cech c F D v₀ hv) (divided_jackson c F) (iotaIso F)
  have hh := ((H) ⋙ (Qh)).map_comp (cmp) (U).eta
  exact hj.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m₀) hh.symm))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
