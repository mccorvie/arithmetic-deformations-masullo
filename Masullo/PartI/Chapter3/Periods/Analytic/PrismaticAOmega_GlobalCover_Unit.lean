module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Specialization
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTest

/-!
# Sheafification on the ambient chart supports

Paper: Complete I.3.5.3.2, pp. 103–104. The chart adjunction
transports the unit to the top of a smooth affine formal model.
The affine test on this model includes the empty case.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite TauCeti DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices
open Analytification AnalyticSite AnalyticEtale ProEtale PrincipalOpens GlobalComparison
open IntegralQPeriod IntegralQPeriod.Principal Tuple
open Masullo.ADI.Scholze Masullo.Complete.EInfinity Stacks.DerivedFunctor
open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open DirectComparison.Refinement PullbackFinal ConstantsAssembly FormalLeg.PushComposition
open PointwiseEta OpenRows
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  pushModuleGrothendieck towerLimitAdditive
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {Y : SmSch} {R : smoothZ.FullSubcategory}

namespace Chart
variable (A : Chart Y R) (D : QIntegralModel c Y)

local notation "M" => smoothModel c R
local notation "N" => QIntegralModel.atlas D
local notation "j" => model A D
local notation "hj" => model_over A D
local notation "n" => formalMap M N j hj
local notation "hN" => rigid_analytic N
local notation "hM" => rigid_analytic M
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid N) hN
local notation "K" => ProEtale.analyticTopology (ModelCover.rigid M) hM
local notation "P" => analyticProPost n hN hM
local notation "adj" => analyticProPostAdj n hN hM
local notation "Raw" => 𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj R)
local notation "B" => Analytification.sp (algebraMap 𝒪[c.C] Raw)
local notation "J₁" => formalZariski (QIntegralModel.a D)
local notation "J₂" => formalZariski B
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "ρ" w:max => Functor.obj (Functor.whiskeringLeft _ _ V) w
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "v" => proChange n hN hM
attribute [local instance] opensFormal

theorem onOpen : IsIso ((derivedPull L K R₀ v).map
    (formalPeriodComplex_pullback c M N j hj)) := by
  have hw := wittOnOpen n hN hM c (Specialization.scalars N) (Specialization.scalars M)
    (formalMap_scalars c M N j hj)
  have ha : formalPeriodComplex_pullback c M N j hj =
      completionAcross v (wittModuleChange c n hN hM
        (Specialization.scalars N) (Specialization.scalars M) (formalMap_scalars c M N j hj))
        p.val := by
    rw [formalPeriodComplex_pullback_eq, formal_witt_module]
    rfl
  rw [ha]
  exact completedOnOpen c n hN hM _ _ _ hw

/-- The presheaf décalage on the formal site of the entire model. -/
@[expose] def ambientDecalage :=
  (presheafEta _ R₀ (periodMu c)).obj
    ((totalRightDerived (sheafToPresheaf J₁ V)).obj
      ((RνFormal R₀ N).obj (formalPeriodComplex c N)))

/-- Restrict the presheaf décalage of the ambient model to the affine chart. -/
@[expose] def restrictIso :
    (der (ρ (A.post D).op)).obj (ambientDecalage D) ≅ formalDecalage c M := by
  have hp : Supported adj := post_supported n hN hM
  let e := OpenRows.chartSections L K adj hp (formalPeriodComplex_pullback c M N j hj) (A.onOpen D)
  exact etaComparison (A.post D) (periodMu c)
    (sectionComparison (A.post D) J₁ J₂ P L K (ν_formal N) (ν_formal M) (A.postIso D) e)

/-- The sheafification unit at the actual embedded affine. -/
theorem unit_at (h : PrincipalMayerVietoris c M) :
    IsIso (((CategoryTheory.evaluation _ V).obj (op (A.support D))).mapDerivedCategory.map
      ((derivedSheafificationAdj J₁ R₀).unit.app (ambientDecalage D))) := by
  have ha : Supported (A.postAdj D) := fun {_ _} g => A.post_counit D g
  have : AlgebraicGeometry.LocallyOfFiniteType B := frameModelMap_locallyOfFiniteType c R
  let φ := algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] R.obj)
  let y : BasisOpens (principalOpens φ) := ⟨⟨⊤⟩, (principalOpens_inter φ).top⟩
  exact point_test J₁ J₂ (A.postAdj D) ha _ _ (eqToIso (A.post_top D).symm) _ (A.restrictIso D)
    (formalDecalage_unit_isIso c M h (formalBound_named c M) y)

end Chart

/-- Simultaneous test for a diagram of embedded factors. -/
theorem charts_unit {I : Type} [SmallCategory I] (s : I ⥤ Factor)
    (C : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y) :
    IsIso (siteUnit (periodMu c) (formalZariski D.a) (C.opens D)
      ((RνFormal (ULift.{1} (Ainf c)) D.atlas).obj (formalPeriodComplex c D.atlas))) := by
  apply siteUnit_isIso
  intro i
  exact (C.chart i).unit_at D (piece_criterion c (openPiece (s.obj i).label) (Marked.coverCriterion c))

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
