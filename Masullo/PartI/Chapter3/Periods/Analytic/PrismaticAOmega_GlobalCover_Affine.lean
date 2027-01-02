module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Supports
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Limit
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeNatural

/-!
# Integral normalization of the one-chart comparison

Paper: Complete I.3.5.3.2, pp. 103–104. Identify the single-chart extraction with the
integral frame map by cancelling pullback along a ring isomorphism. On a zero model the
target vanishes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

open FiniteAffines GlobalComparison Masullo.ADI.Scholze
section

private theorem total_paste {C : Type*} [Category* C]
    {l b d j k n w : C} (z : l ⟶ b) (r₀ : l ⟶ d) (e : j ≅ d) (f : j ⟶ k)
    (t : k ⟶ b) (g : b ⟶ n) (a₀ : d ⟶ w) (h : w ⟶ n)
    (hz : z = r₀ ≫ e.inv ≫ f ≫ t) (hw : f ≫ t ≫ g = e.hom ≫ a₀ ≫ h) :
    z ≫ g = (r₀ ≫ a₀) ≫ h := by
  rw [hz, Category.assoc, Category.assoc, Category.assoc, hw,
    Iso.inv_hom_id_assoc, Category.assoc]

end

namespace Spectrum
open DirectComparison
open Hab.TaylorNatural AlgebraicGeometry
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "Y" => Functor.obj smoothSpec (op E)
local notation "U" => spectrumCover E
local notation "D" => QIntegralModel.ofAffine c E
local notation "r" i:max => periodRestriction E U i
local notation "v" => spectrumTop E
local notation "A" => system (E := E) F
local notation "s" => CoverDiagram.atlas A
local notation "T" => tupleCharts A
local notation "I" => (Functor.Elements (labels s))ᵒᵖ
local notation "i₀" => index (E := E) F
local notation "B" i:max => Functor.obj Factor.rings (Functor.obj (incidence s) i)
local notation "L" => B i₀
local notation "Fr" => Factor.frames (Functor.obj (incidence s) i₀)
local notation "a" i:max => NatTrans.app (tupleBase s) i

local notation "α" => isoOfMap c (diagramMap c) (diagramMap_vertex c)
local notation "β" => affineIsoOfCoherent c α E
local notation "f₀" => ringMap F i₀
local notation "Qb" => QBase.period c
local notation "m" => Chart.model (Charts.chart T i₀) D
local notation "hm" => Chart.model_over (Charts.chart T i₀) D
local notation "pull" => formalSections_pullback c (smoothModel c L) (smoothModel c E) m hm

theorem pull_eq : pull = (IntegralLift.formalFunctor c).map f₀ := by
  change _ = formalSections_pullback c (smoothModel c L) (smoothModel c E)
    (smoothModelMap c f₀) (smoothModelMap_over c f₀)
  congr 1
  exact tuple_model c F i₀

theorem chart_pull [hX : Nontrivial ((qTarget (.period c)).obj
    (Factor.rings.obj ((incidence (system F).atlas).obj (index F))))] :
    (β).hom ≫ pull = (qSections Qb).map f₀ ≫ IntegralLift.chartMap c Fr := by
  have ht := terminal c (E := E)
  have h := vertex_point A D i₀ (opens_eq c F) ht (terminalTuple c F)
  have he := affine_at c E ht
  change _ = (qSections Qb).map (r v ≫ a i₀) ≫ _
  erw [(qSections Qb).map_comp (r v) (a i₀)]
  exact total_paste (β).hom ((qSections Qb).map (r v)) (qDiagramAt Qb Y U v) _ _ pull
    ((qSections Qb).map (a i₀)) (IntegralLift.chartMap c Fr) he h

/-- Paper: Complete I.3.5.3.1–2, pp. 102–104. The map extracted using
the prescribed limit comparison is the integral map of every chosen frame. -/
theorem chart_eq : (β).hom = IntegralLift.chartMap c F := by
  have := ringMap_iso F i₀
  apply (cancel_mono ((IntegralLift.formalFunctor c).map f₀)).mp
  rcases subsingleton_or_nontrivial ((qTarget Qb).obj L) with h₀ | h₀
  · exact (FixedAssembly.zeroFormalSections c L (smoothModel c L)).eq_of_tgt _ _
  refine (congrArg ((β).hom ≫ ·) (pull_eq c F).symm).trans ?_
  exact (chart_pull c F).trans (IntegralLift.chartMap_natural c f₀ F Fr)

end Spectrum

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
