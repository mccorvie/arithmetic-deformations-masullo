module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Selected
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Naturality
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Periods

/-!
# Pullback of the selected period comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The small diagrams of opens inherit the comparison square from the large families of Čech covers.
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


variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) v
local notation "der" t:max => Functor.mapDerivedCategory t
open PointwiseEta

theorem selected_periodRows
    (v : I ⥤ Dᵒᵖ) (x : I ⥤ (AnalyticProEtale X hX)ᵒᵖ) (y : I ⥤ (AnalyticProEtale Y hY)ᵒᵖ)
    {P : SimplicialObject (D ⥤ AnalyticProEtale X hX)} {T : D ⥤ AnalyticProEtale X hX}
    {P' : SimplicialObject (D ⥤ AnalyticProEtale Y hY)} {T' : D ⥤ AnalyticProEtale Y hY}
    (b : Augments P T) (h : CechCovering JX T P)
    (b' : Augments P' T') (h' : CechCovering JY T' P')
    (u : P' ⟶ pushFamily F₀ P) (r : T' ⟶ T ⋙ F₀)
    (e : ∀ n, u.app n ≫ (pushAugment F₀ b).app n = b'.app n ≫ r)
    (a : v ⋙ T.op ⟶ x) (d : v ⋙ T'.op ⟶ y) (s : x ⋙ (F₀).op ⟶ y)
    (k : ∀ i, (r.app (v.obj i).unop).op ≫ d.app i = (F₀).op.map (a.app i) ≫ s.app i) :
    selected v T x a (mapToSections Iₓ b h cmpₓ) ≫
        periodAcross c m hX hY aₓ aᵧ (affineGenericScalars_natural c f) x y s =
      (der (ρ v)).map (Q.map (siteCochains F₀ (siteWittBase c f) P) ≫
        Q.map (along (siteAinfModules c E') u)) ≫ selected v T' y d (mapToSections Iᵧ b' h' cmpᵧ) := by
  refine selected_natural F₀ v T T' x y r a d s (completionAcross F₀ wc q) k _ _ _ ?_
  exact (periodRows_natural c f b h b' h' u r e).trans (Category.assoc _ _ _).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
