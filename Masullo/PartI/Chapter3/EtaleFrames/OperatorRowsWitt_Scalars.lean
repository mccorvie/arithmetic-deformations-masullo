module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Constants

/-!
# Witt vectors over the base period ring

Paper: Complete I.3.5.3.1, pp. 102–103. The pullback on integral sections induces a linear map on
all presheaf values, including away from the Kummer charts.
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

theorem completedBase_change (P : (AnalyticProEtale X hX)ᵒᵖ) :
    ((completeRing q).map ((Int).app P)).hom.comp (completedBase c P) =
      completedBase c ((F₀).op.obj P) := by
  have e := NatTrans.congr_app (integral_base_change c m hX hY aₓ aᵧ
    (affineGenericScalars_natural c f)) P
  exact RingHom.ext fun a => (extend_of q _ _).trans (congrArg (algebraMap _ _)
    (ConcreteCategory.congr_hom e a))

/-- Restriction of the Witt presheaf, before extension of the module universe. -/
@[expose] def wittRestriction : Pₓ ⟶ (F₀).op ⋙ Pᵧ :=
  Functor.whiskerRight (Int) (completeRing q ⋙ W)

theorem ainfBase_change (P : (AnalyticProEtale X hX)ᵒᵖ) :
    ((wittRestriction c f).app P).hom.comp (ainfBase c P) =
      ainfBase c ((F₀).op.obj P) := by
  change (WittVector.map (tiltMap q ((completeRing q).map ((Int).app P)).hom)).comp
    (WittVector.map ((tiltMap q (completedBase c P)).comp _)) = _
  erw [← WittVector.map_comp, ← RingHom.comp_assoc, ← tiltMap_comp, completedBase_change c f]
  rfl

/-- The linear map on the presheaves of Witt vectors of the tilted completed sections. -/
@[expose] def siteWittBase : siteAinfModules c E ⟶ (F₀).op ⋙ siteAinfModules c E' :=
  constantModulesMap (F := Pₓ) (G := (F₀).op ⋙ Pᵧ)
    (a := fun P => (ainfBase c P).comp (periodCoefficients c))
    (a' := fun P => (ainfBase c ((F₀).op.obj P)).comp (periodCoefficients c))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c i))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c ((F₀).op.map i)))
    (wittRestriction c f)
    (fun P => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_change c f P))

theorem siteWittBase_apply (P : (AnalyticProEtale X hX)ᵒᵖ) (x : (Pₓ).obj P) :
    ((siteWittBase c f).app P).hom (ULift.up x) =
      ULift.up (((wittRestriction c f).app P).hom x) := rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
