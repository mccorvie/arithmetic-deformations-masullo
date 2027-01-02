module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedCompletion_Preservation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedPasting_Flat
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredKoszulComplete
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodWitness

/-!
# The divided diagram on the completed period source

Paper: Complete I.3.5.3.1, pp. 102–103. The divided target is derived complete. The two maps from the actual Taylor comparison are equal with values in décalage before inverting μ.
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

open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit IntegralQPeriod
local notation "ξ₀" => xi p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W₀), ξ₀]
local notation "T₀" => Functor.obj taylorCochains E
local notation "f₀" => smallJacksonAt c F ξ₀ (Eq.symm (period_xi_eq c))
local notation "g₀" => finitePeriodComparison p c.C c.ε (Stabilized.q D) c.roots
local notation "G₀" => commonPeriodComparison p c.C c.ε (Stabilized.q D) c.roots E φ
local notation "Lat" => liftComplex W₀

open Masullo.ADI.Scholze
local notation "μ" => (WittVector.teichmuller p.val (Cyclo.ε c) - (1 : WittVector p.val (PreTilt 𝒪[c.C] p.val)))
local notation "e" => ComplexShape.embeddingUpNat
local notation "ηK" => DerivedCategory.Q.obj (etaObj (R := W₀) μ (HomologicalComplex.extend K e))
local notation "LP" => DerivedCategory.Q.map (dividedLeft c F)
local notation "RP" => DerivedCategory.Q.map (dividedRight c F D)

private theorem ideal_pair_range {A : Type} (a b₁ : A) :
    Set.range ![a,b₁] = ({a,b₁} : Set A) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · obtain rfl : x = b₁ := h
      exact ⟨1, rfl⟩

theorem divided_small :
    (f₀).hom ≫ (LP) = (G₀).hom ≫ (RP) := by
  let X₀ := (totalDerivedExtensionScalars.{0,0,0} PB).functor.obj T₀
  have hc : _root_.IsDerivedComplete (Ideal.span (Set.range J)) (ηK) := by
    have ht := towerKoszul_complete c b V
    erw [ideal_pair_range, ← period_xi_eq c]
    exact complete_etaObj μ ht
  apply ((derivedCompletion_isReflection W₀ J).2 X₀ (ηK) hc).1
  obtain ⟨v₀,hv,hf⟩ := finite_spec c D.q
  have he := along_unit (derivedCompletionFunctor W₀ J) (derivedCompletionUnit W₀ J)
    _ _ _ _ _ _ _ _ _ _ (smallJacksonAt_unit c F ξ₀ (period_xi_eq c).symm)
    hf (divided_edges c F D v₀ hv)
  refine he.trans ?_
  exact congrArg ((derivedCompletionUnit W₀ J).app X₀ ≫ ·)
    (((Category.assoc _ _ _).symm).trans (congrArg (· ≫ (RP))
      (commonPeriodComparison_hom p c.C c.ε (Stabilized.q D) c.roots E φ).symm))

theorem divided_labelled :
    (taylorJacksonIso c F).hom ≫ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map (LP) =
      (labelledComparison c D.q E φ).hom ≫ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map (RP) := by
  let R := (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory
  refine (congrArg (· ≫ (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map (LP)) (taylorJacksonIso_hom c F)).trans ?_
  exact (R.map_comp (f₀).hom (LP)).symm.trans
    ((congrArg R.map (divided_small c F D)).trans (R.map_comp _ _))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
