module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Tilt

/-!
# The integral scalar map on the analytic site

Paper: Complete I.3.5.3.1, pp. 102–103. The map on each pro-object is determined on a constant
terminal stage. We give the calculation before completing or sheafifying, for compatible scalar
maps on arbitrary analytic spaces.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued

namespace CoverRows

open Analytification GlobalComparison FixedCech
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" t:max => ProEtale.analyticData X t
local notation "SY" t:max => ProEtale.analyticData Y t

theorem integral_at_chart (hX : X.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (V : AnalyticEtale X) :
    letI := finiteLimits hX
    (integralBase (SX hX) (Γ X) c (analyticScalars c a hX)).app (op ((ν (SX hX)).obj V)) =
      (CommRingCat.ofHom a ≫ adicPlus.map V.π.op) ≫ (Pro.atConstant (Γ X).rightOp V).unop := by
  let := finiteLimits hX
  let b := analyticScalars c a hX
  let t := IsTerminal.isTerminalObj (ν (SX hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  have ht : t.from ((ν (SX hX)).obj V) = (ν (SX hX)).map (terminal.from V) := t.hom_ext _ _
  have hr : CommRingCat.ofHom b ≫ (Γ X).map (terminal.from V).op =
      CommRingCat.ofHom a ≫ adicPlus.map V.π.op := by
    change (CommRingCat.ofHom a ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      adicPlus.map ((toAdic X).map (terminal.from V)).op = _
    rw [Category.assoc, ← adicPlus.map_comp, ← op_comp, AnalyticEtale.w]
  erw [integralBase_app, ht, ← hr, Category.assoc, Category.assoc (CommRingCat.ofHom b)]
  exact congrArg (CommRingCat.ofHom b ≫ ·)
    (congrArg Quiver.Hom.unop ((Pro.extendConst (Γ X).rightOp).hom.naturality (terminal.from V)))

theorem integral_base_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY =
      Functor.whiskerLeft (proChange m hX hY).op (integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let V := ⊤_ (AnalyticEtale X)
  let T := (ν (SX hX)).obj V
  let W := (baseChange m hY).obj V
  let A := integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY
  let B := integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)
  have hc : (CommRingCat.ofHom a ≫ adicPlus.map V.π.op) ≫ (chartSectionsChange m hY).app (op V) =
      CommRingCat.ofHom b ≫ adicPlus.map W.π.op := by
    refine CommRingCat.hom_ext ?_
    change (adicPlus.map (proj m hY V).op).hom.comp ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b
    rw [← h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      (changeSquare m hY V).w]
  have eq : A.app (op T) = B.app (op ((proChange m hX hY).obj T)) := by
    let ρ : (proChange m hX hY).obj T ⟶ (ν (SY hY)).obj W :=
      ObjectProperty.homMk (Pro.atConstant (baseChange m hY ⋙ constPro _) V)
    have r := B.naturality ρ.op
    erw [Functor.const_obj_map, Category.id_comp] at r
    refine Eq.trans ?_ r.symm
    dsimp only [A, B, NatTrans.comp_app, T]
    erw [integral_at_chart c hX a V, integral_at_chart c hY b W,
      Category.assoc (_ ≫ _), integralChange_constant,
      ← Category.assoc, hc, Category.assoc]
  let t := IsTerminal.isTerminalObj (ν (SX hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  apply NatTrans.ext
  funext P
  have l := A.naturality (t.from P.unop).op
  have r := B.naturality ((proChange m hX hY).map (t.from P.unop)).op
  erw [Functor.const_obj_map, Category.id_comp] at l r
  exact l.trans ((congrArg (fun g => g ≫ _) eq).trans r.symm)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
