module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeMates
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalOrdinary

/-!
# Comparison with the prescribed Witt complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Identify sections of the ambient Witt module on each
Kummer nerve with the prescribed local module. Check compatibility with maps of columns.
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
local notation "m" v:max => affineGenericMap c v
local notation "j" U:max => Column.incl U
local notation "N" U:max => Column.chartNerve U
local notation "pc" v:max => proChange (m v) (hA _) (hA _)
local notation "Fr" U:max => Factor.frames (Column.factor U)
local notation "A" U:max => Factor.rings.obj (Column.factor U)

open TiltedCech AlgebraicTopology AtlasOpens
open scoped Simplicial
local notation "D" U:max => TiltedCech.periodDiagram c (Fr U) ⊥
local notation "Z₀" U:max n:max => PowerPresentation.Z (periodFibrePowers c (Fr U) ⊥ n)
local notation "M" B:max => siteAinfModules c B
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "W" U:max => PeriodCech.wittCech c (Fr U) ⊥
local notation "alt" => alternatingCofaceMapComplex V
local notation "post" U:max => analyticProPost (j U) (Space.analytic _) (hA (A U))
local notation "adj" U:max => analyticProPostAdj (j U) (Space.analytic _) (hA (A U))
/-- Restriction to the open, with the specified scalar action. -/
@[expose] def postLinear (X : Column c R) :
    (post X).op ⋙ M R ⟶ PrincipalCech.siteAinfModules c (A X) :=
  Functor.whiskerLeft (post X).op (siteWittBase c X.projection) ≫
    Functor.whiskerRight (NatTrans.op (adj X).unit) (PrincipalCech.siteAinfModules c (A X))

theorem postLinear_iso (X : Column c R) : IsIso (X.postLinear) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun i => wittBase_post c X.projection i.unop

section

private theorem pasteThree {C : Type*} [Category* C] {a b d e g i o q : C}
    {u : a ⟶ b} {v : b ⟶ d} {w : a ⟶ e} {x : e ⟶ g} {y : g ⟶ d}
    {r : e ⟶ i} {s : i ⟶ o} {t : g ⟶ o} {z : d ⟶ q} {l : o ⟶ q}
    (h : u ≫ v = w ≫ x ≫ y) (k : r ≫ s = x ≫ t) (ht : y ≫ z = t ≫ l) :
    u ≫ v ≫ z = (w ≫ r) ≫ s ≫ l := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ht, ← Category.assoc x,
    ← k, Category.assoc, Category.assoc]

private theorem linear_square (u : Link f.hom X Y)
    {U : AnalyticProEtale (affineGeneric c (A X)) (hA (A X))}
    {T : AnalyticProEtale (affineGeneric c (A Y)) (hA (A Y))}
    (b : T ⟶ (pc u.map).obj U)
    (a : (post Y).obj T ⟶ (proChange f.hom R.analytic S.analytic).obj ((post X).obj U))
    (e : a = proPostMate (j X) (j Y) f.hom (m u.map) R.analytic S.analytic u.square b) :
    ((siteWittBase c f).app (op ((post X).obj U)) ≫ (M S).map a.op) ≫
        (Y.postLinear).app (op T) =
      (X.postLinear).app (op U) ≫
        (CoverRows.siteWittBase c u.map).app (op U) ≫ (PrincipalCech.siteAinfModules c (A Y)).map b.op := by
  have h : PostTranspose f.hom (m u.map) (j X) (j Y) (j Y ≫ f.hom) rfl
      u.square a b := by
    have t := (proPostMate_iff (j X) (j Y) f.hom (m u.map) R.analytic S.analytic
      u.square b a _ rfl).mp e
    rw [proOverComp_def, proOverComp_def] at t
    exact t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x⟩ := x
  exact congrArg ULift.up (ConcreteCategory.congr_hom (h.witt_square p.val) x)

end

/-- The cosimplicial presheaf on the ambient Čech nerve. -/
@[expose] def ambient (X : Column c R) : CosimplicialObject V :=
  (N X).rightOp ⋙ M R

/-- The map to the local Witt sheaf, before taking cochains. -/
@[expose] def toLocal (X : Column c R) :
    X.ambient ⟶ D X ⋙ (wittModule c (A X)).obj :=
  Functor.whiskerLeft (D X) (X.postLinear) ≫ enlargedWitt c (Fr X) ⊥

/-- The corresponding map on alternating cochains. -/
@[expose] def toWitt (X : Column c R) : (alt).obj (X.ambient) ⟶ W X :=
  (alt).map (X.toLocal)

theorem toWitt_iso (h : ∀ T, Marked.CoverCriterion c T) (X : Column c R) :
    IsIso (X.toWitt) := by
  let i := @asIso _ _ _ _ _ (X.postLinear_iso)
  let e := @asIso _ _ _ _ _ (enlargedWitt_cosimplicial c (Fr X) ⊥ h)
  exact ((alt).mapIso (Functor.isoWhiskerLeft (D X) i ≪≫ e)).isIso_hom

/-- The coefficient change on the ambient diagrams. -/
@[expose] def ambientChange (u : Link f.hom X Y) : X.ambient ⟶ Y.ambient :=
  Functor.whiskerLeft (N X).rightOp (siteWittBase c f) ≫
    Functor.whiskerRight (NatTrans.rightOp (u.change)) (M S)

theorem Link.toWitt_change (u : Link f.hom X Y) :
    (alt).map (ambientChange f u) ≫ Y.toWitt = X.toWitt ≫ (Factor.selected u.arrow).wittMap c := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  let b := analyticPower c u.map (Fr X) (Fr Y) ⊥ ⊥ (u.carries) n
  let a := (u.change).app (op ⦋n⦌)
  have h := linear_square f u b a (u.change_app _)
  have g := NatTrans.congr_app (CoverRows.siteWitt_square c u.map) (op (Z₀ X n))
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at g
  have k := (ainfToSheaf c (A Y)).naturality b.op
  change ((siteWittBase c f).app (op ((post X).obj (Z₀ X n))) ≫ (M S).map a.op) ≫
      (Y.postLinear).app (op (Z₀ Y n)) ≫ (ainfToSheaf c (A Y)).app (op (Z₀ Y n)) =
    ((X.postLinear).app (op (Z₀ X n)) ≫ (ainfToSheaf c (A X)).app (op (Z₀ X n))) ≫
      _ ≫ (wittModule c (A Y)).obj.map b.op
  exact pasteThree h g k

end Column

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
