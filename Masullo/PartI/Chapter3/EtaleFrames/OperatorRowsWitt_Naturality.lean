module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Covering

/-!
# Naturality with respect to maps of Čech diagrams over analytic pullback

Paper: Complete I.3.5.3.1, pp. 102–103. The equation is between morphisms in the derived category
of diagrams. The two Čech families may come from different covers over different bases.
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

private theorem combine {V : Type*} [Category* V] {x y z a b d : V}
    {i : x ⟶ y} {j : y ⟶ z} {s : z ⟶ a} {g : x ⟶ b} {l : b ⟶ d} {k : d ⟶ a}
    {t : b ⟶ z} (h : i ≫ j = g ≫ t) (r : l ≫ k = t ≫ s) :
    i ≫ j ≫ s = g ≫ l ≫ k := by
  rw [← Category.assoc, h, r, Category.assoc]

theorem periodRows_natural
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r) :
    mapToSections Iₓ b h cmpₓ ≫ sectionsAcross F₀ T (completionAcross F₀ wc q) ≫
        sectionsRestrict JY A r (periodObject c E') =
      Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        Q.map (along (siteAinfModules c E') u) ≫ mapToSections Iᵧ b' h' cmpᵧ := by
  let h₁ : CechCovering JY (T ⋙ F₀) (pushFamily F₀ P) := push_covering F₀ h
  exact combine (periodRows_completed c f b h h₁)
    (mapToSections_change Iᵧ (pushAugment F₀ b) h₁ cmpᵧ b' h' u r e)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
