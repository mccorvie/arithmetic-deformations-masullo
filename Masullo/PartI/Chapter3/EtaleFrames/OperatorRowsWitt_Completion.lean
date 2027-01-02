module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Square
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_CompletedSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Lex

/-!
# Geometric base change on the analytic Čech arrow

Paper: Complete I.3.5.3.1, pp. 102–103. The completed comparison on all rows is natural for base
change of the smooth algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued

namespace CoverRows

open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  [PeriodPair c] {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')

local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "X" => affineGeneric c E
local notation "Y" => affineGeneric c E'
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hY" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "m" => affineGenericMap c f
local notation "F₀" => proChange m hX hY
local notation "aₓ" => affineGenericScalars c E
local notation "aᵧ" => affineGenericScalars c E'
local notation "SX" => ProEtale.analyticData X hX
local notation "SY" => ProEtale.analyticData Y hY
local notation "JX" => ProEtale.analyticTopology X hX
local notation "JY" => ProEtale.analyticTopology Y hY
local notation "Int" => integralChange m hX hY
local notation "W" => specialTilt q ⋙ fullWitt q
local notation "Pₓ" => completedColimit SX (analyticPlus X) q ⋙ W
local notation "Pᵧ" => completedColimit SY (analyticPlus Y) q ⋙ W

local notation "wc" => wittModuleChange c m hX hY aₓ aᵧ (affineGenericScalars_natural c f)

open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive
variable {D : Type 1} [Category.{0} D]

local notation "cmpₓ" => siteComparison c (E := E) (unitRepresentative c E)
local notation "cmpᵧ" => siteComparison c (E := E') (unitRepresentative c E')
local notation "Iₓ" => PrincipalCech.periodModel c E
local notation "Iᵧ" => PrincipalCech.periodModel c E'

theorem periodRows_completed
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    (b : Augments P T) (h : CechCovering JX T P)
    (h' : CechCovering JY (T ⋙ F₀) (pushFamily F₀ P)) :
    mapToSections Iₓ b h cmpₓ ≫ sectionsAcross F₀ T (completionAcross F₀ wc q) =
      Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        mapToSections Iᵧ (pushAugment F₀ b) h' cmpᵧ :=
  mapToSections_completed F₀ (ainfToSheaf c E) (ainfToSheaf c E') (siteWittBase c f) wc
    q Iₓ Iᵧ b h h' (unitRepresentative c E) (unitRepresentative c E') (siteWitt_square c f)
    (unitRepresentative_completionUnit c E) (unitRepresentative_completionUnit c E')

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
