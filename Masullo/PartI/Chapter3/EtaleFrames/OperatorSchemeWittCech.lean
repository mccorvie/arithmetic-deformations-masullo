module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeLinear

/-!
# The ordinary Čech map under an open immersion

Paper: Complete I.3.5.3.1, pp. 102–103. Pull back the ordinary Čech augmentation along the
open immersion. The map of Witt coefficients is the one induced by the unit of the
adjunction.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple DirectComparison.Refinement Masullo.Foundations.ChartSite
attribute [local instance] analyticPowerLimits analyticPowerPreserves

namespace Column
variable {c} {R S T : Space c}
  {X : Column c R} {Y : Column c S} {Z : Column c T}
  (f : Map c R S)

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "j" U:max => Column.incl U
local notation "N" U:max => Column.chartNerve U
local notation "Fr" U:max => Factor.frames (Column.factor U)
local notation "A" U:max => Factor.rings.obj (Column.factor U)

open TiltedCech AlgebraicTopology AtlasOpens
open scoped Simplicial
local notation "D" U:max => TiltedCech.periodDiagram c (Fr U) ⊥
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "alt" => alternatingCofaceMapComplex V
local notation "post" U:max => analyticProPost (j U) (Space.analytic _) (hA (A U))
local notation "adj" U:max => analyticProPostAdj (j U) (Space.analytic _) (hA (A U))

variable (X) (H : Resolution c R)
local notation "J" => ProEtale.analyticTopology R.space R.analytic
local notation "L" => ProEtale.analyticTopology (affineGeneric c (A X)) (hA (A X))
local notation "B" => (ULift (Ainf c) : Type 1)
local notation "b" => affineGenericScalars c (A X)
local notation "F₀" => proChange (j X) (Space.analytic R) (hA (A X))
local notation "w" => wittModuleChange c (j X) (Space.analytic R) (hA (A X))
  (Space.scalars R) b (Map.scalar (Column.projection X))
local notation "M₀" => analyticPeriodModule c (Space.scalars R) (Space.analytic R)
local notation "M₁" => analyticPeriodModule c b (hA (A X))
local notation "emb" => ComplexShape.embeddingUpNat

/-- The unit of the open immersion on each object in the power diagram. -/
@[expose] def unitChange : (N X).rightOp ⋙ (F₀).op ⟶ D X :=
  Functor.whiskerLeft (D X) (NatTrans.op (adj X).unit)

theorem toWitt_changeCech :
    (alt).map (Functor.whiskerLeft (N X).rightOp H.comparison) ≫
      changeCech J L B F₀ (unitChange X) w = X.toWitt := by
  apply HomologicalComplex.hom_ext
  intro n
  let z := (D X).obj ⦋n⦌
  let v := (adj X).unit.app z.unop
  have e := NatTrans.congr_app (siteWitt_square c X.projection H (onAffine c (A X)))
    ((post X).op.obj z)
  have t := (onAffine c (A X)).comparison.naturality v.op
  change H.comparison.app ((post X).op.obj z) ≫ (w).hom.app ((post X).op.obj z) ≫
    (M₁).obj.map v.op =
    ((siteWittBase c X.projection).app ((post X).op.obj z) ≫
      (siteAinfModules c (affine c (A X))).map v.op) ≫ (onAffine c (A X)).comparison.app z
  let y := (post X).op.obj z
  have e₀ : H.comparison.app y ≫ (w).hom.app y =
      (siteWittBase c X.projection).app y ≫ (onAffine c (A X)).comparison.app ((F₀).op.obj y) := e
  erw [← Category.assoc, e₀, Category.assoc, Category.assoc, t]
  rfl

variable {U : AnalyticProEtale R.space R.analytic}
    (π : ∀ n : ℕ, Fin (n+1) → (((N X).rightOp.obj ⦋n⦌).unop ⟶ U))

theorem ordinary_change
    (h : ∀ n, IsPower (π n)) (hd : faces (N X).rightOp π)
    (hu : (J).CoversTop (fun _ : Unit => U)) :
    Q.map (HomologicalComplex.extendMap X.toWitt emb) ≫
      PeriodCech.cechToSections c (Fr X) ⊥ B M₁ =
    Q.map (HomologicalComplex.extendMap ((alt).map
      (Functor.whiskerLeft (N X).rightOp H.comparison)) emb) ≫
      fromCech (N X).rightOp π J B h hd hu M₀ ≫
      PullbackFinal.sectionsMap J L B F₀
        (Refinement.singlePush ((F₀).sheafPushforwardContinuous V J L) w) := by
  have e := fromCech_change J L B F₀ (unitChange X) π
    (fun i => (periodFibrePowers c (Fr X) ⊥ i).proj) h hd hu
    (fun i => (periodFibrePowers c (Fr X) ⊥ i).power)
    (fun _ i k => (periodFibrePowers c (Fr X) ⊥ _).select_proj (periodFibrePowers c (Fr X) ⊥ _)
      (SimplexCategory.δ i).toOrderHom k)
    (PeriodCech.coversTop c (Fr X) ⊥) w
  erw [PeriodCech.cechToSections_eq_fixed, ← e, ← Q.map_comp_assoc, ← toWitt_changeCech X H,
    HomologicalComplex.extendMap_comp]
  rfl

end Column

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
