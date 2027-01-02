module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalMates
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Post
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentWitt
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChartZero

/-!
# Witt sections of the ambient Čech powers

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the presheaf from the
ambient affine to the chart by the unit of the open immersion. The mate
identity gives the square on completed Witt sections. Sheafification then
identifies the alternating complexes with the prescribed local complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece

open CategoryTheory Limits Opposite TauCeti AnalyticSite ProEtale affineGeneric
open GlobalComparison FixedCech PrincipalCech LocalizedTower TiltedCech
open DirectComparison.Refinement CoverRows AlgebraicTopology Masullo.ADI.Scholze
open scoped Simplicial NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic analyticPowerLimits analyticPowerPreserves

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {R S : smoothZ.FullSubcategory} {X : Piece R} {Y : Piece S} {f : R ⟶ S}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "m" f:max => affineGenericMap c f
local notation "pc" f:max => proChange (m f) (hA _) (hA _)
local notation "j" U:max => m (Piece.base U)
local notation "N" U:max => Piece.chartNerve c U ⊥
local notation "D" U:max => TiltedCech.periodDiagram c (Piece.frame U) ⊥
local notation "Z" U:max n:max => PowerPresentation.Z (periodFibrePowers c (Piece.frame U) ⊥ n)
local notation "M" B:max => siteAinfModules c B
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "W" U:max => PeriodCech.wittCech c (Piece.frame U) ⊥
local notation "alt" => alternatingCofaceMapComplex V

attribute [local instance] Over.postImmersion

local notation "post" U:max => analyticProPost (j U) (hA _) (hA (Piece.ring U))
local notation "adj" U:max => analyticProPostAdj (j U) (hA _) (hA (Piece.ring U))

/-- Restriction to the open, with the specified scalar action. -/
@[expose] def postLinear (X : Piece R) :
    (post X).op ⋙ M R ⟶ M X.ring :=
  Functor.whiskerLeft (post X).op (siteWittBase c X.base) ≫
    Functor.whiskerRight (NatTrans.op (adj X).unit) (M X.ring)

theorem postLinear_iso (X : Piece R) : IsIso (X.postLinear c) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun i => wittBase_post c X.base i.unop

section

private theorem pasteThree {C : Type*} [Category* C] {a b d e g i o q : C}
    {u : a ⟶ b} {v : b ⟶ d} {w : a ⟶ e} {x : e ⟶ g} {y : g ⟶ d}
    {r : e ⟶ i} {s : i ⟶ o} {t : g ⟶ o} {z : d ⟶ q} {l : o ⟶ q}
    (h : u ≫ v = w ≫ x ≫ y) (k : r ≫ s = x ≫ t) (ht : y ≫ z = t ≫ l) :
    u ≫ v ≫ z = (w ≫ r) ≫ s ≫ l := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ht, ← Category.assoc x,
    ← k, Category.assoc, Category.assoc]

private theorem linear_square (u : Over f X Y)
    {U : AnalyticProEtale (affineGeneric c X.ring) (hA X.ring)}
    {T : AnalyticProEtale (affineGeneric c Y.ring) (hA Y.ring)}
    (b : T ⟶ (pc u.map).obj U)
    (a : (post Y).obj T ⟶ (pc f).obj ((post X).obj U))
    (e : a = proPostMate (j X) (j Y) (m f) (m u.map) (hA R) (hA S) (u.analytic_square c) b) :
    ((siteWittBase c f).app (op ((post X).obj U)) ≫ (M S).map a.op) ≫
        (Y.postLinear c).app (op T) =
      (X.postLinear c).app (op U) ≫
        (siteWittBase c u.map).app (op U) ≫ (M Y.ring).map b.op := by
  have h : PostTranspose (m f) (m u.map) (j X) (j Y) (j Y ≫ m f) rfl
      (u.analytic_square c) a b := by
    have t := (proPostMate_iff (j X) (j Y) (m f) (m u.map) (hA R) (hA S)
      (u.analytic_square c) b a _ rfl).mp e
    rw [proOverComp_def, proOverComp_def] at t
    exact t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x⟩ := x
  exact congrArg ULift.up (ConcreteCategory.congr_hom (h.witt_square p.val) x)

end

/-- The cosimplicial presheaf on the ambient Čech nerve. -/
@[expose] def ambient (X : Piece R) : CosimplicialObject V :=
  (N X).rightOp ⋙ M R

/-- The map to the local Witt sheaf, before taking cochains. -/
@[expose] def toLocal (X : Piece R) :
    X.ambient c ⟶ D X ⋙ (wittModule c X.ring).obj :=
  Functor.whiskerLeft (D X) (X.postLinear c) ≫ enlargedWitt c X.frame ⊥

/-- The corresponding map on alternating cochains. -/
@[expose] def toWitt (X : Piece R) : (alt).obj (X.ambient c) ⟶ W X :=
  (alt).map (X.toLocal c)

theorem toWitt_iso (h : ∀ T, Marked.CoverCriterion c T) (X : Piece R) :
    IsIso (X.toWitt c) := by
  let i := @asIso _ _ _ _ _ (X.postLinear_iso c)
  let e := @asIso _ _ _ _ _ (enlargedWitt_cosimplicial c X.frame ⊥ h)
  exact ((alt).mapIso (Functor.isoWhiskerLeft (D X) i ≪≫ e)).isIso_hom

/-- The coefficient change on the ambient diagrams. -/
@[expose] def Over.ambientChange (u : Over f X Y) : X.ambient c ⟶ Y.ambient c :=
  Functor.whiskerLeft (N X).rightOp (siteWittBase c f) ≫
    Functor.whiskerRight (NatTrans.rightOp (u.nerveChange c)) (M S)

theorem Over.toWitt_change (u : Over f X Y) :
    (alt).map (u.ambientChange c) ≫ Y.toWitt c = X.toWitt c ≫ u.wittMap c := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  let b := analyticPower c u.map X.frame Y.frame ⊥ ⊥ (u.carriesBottom c) n
  let a := (u.nerveChange c).app (op ⦋n⦌)
  have h := linear_square c u b a (u.nerveChange_app c _)
  have g := NatTrans.congr_app (siteWitt_square c u.map) (op (Z X n))
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at g
  have k := (ainfToSheaf c Y.ring).naturality b.op
  change ((siteWittBase c f).app (op ((post X).obj (Z X n))) ≫ (M S).map a.op) ≫
      (Y.postLinear c).app (op (Z Y n)) ≫ (ainfToSheaf c Y.ring).app (op (Z Y n)) =
    ((X.postLinear c).app (op (Z X n)) ≫ (ainfToSheaf c X.ring).app (op (Z X n))) ≫
      _ ≫ (wittModule c Y.ring).obj.map b.op
  exact pasteThree h g k

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece
