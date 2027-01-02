module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Scalars

/-!
# The Witt coefficient square before derived completion

Paper: Complete I.3.5.3.1, pp. 102–103. The change on Witt vectors before sheafification lifts the
sheaf map used by the completed analytic pullback.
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

theorem siteWitt_square :
    ainfToSheaf c E ≫ (wc).hom =
      siteWittBase c f ≫ Functor.whiskerLeft (F₀).op (ainfToSheaf c E') := by
  apply NatTrans.ext
  funext P
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x⟩ := x
  let := finiteLimits hX
  let := finiteLimits hY
  let v := ((ainfToSheaf c E).app P).hom (ULift.up x)
  let y := ((wittRestriction c f).app P).hom x
  refine Eq.trans (wittModuleChange_apply c m hX hY aₓ aᵧ (affineGenericScalars_natural c f) P v) ?_
  refine Eq.trans (congrArg ((wittChange m hX hY q).hom.app P).hom (ainfToSheaf_apply c E P x)) ?_
  refine (wittToSheaf_change m hX hY q P x).trans ?_
  refine (ainfToSheaf_apply c E' ((F₀).op.obj P) y).symm.trans ?_
  exact congrArg ((ainfToSheaf c E').app ((F₀).op.obj P)).hom (siteWittBase_apply c f P x).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
