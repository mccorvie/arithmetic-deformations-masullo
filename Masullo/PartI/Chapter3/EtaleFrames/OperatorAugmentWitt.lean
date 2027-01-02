module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Marked
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Square
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittCech

/-!
# Witt sheafification on enlarged Kummer powers

Paper: Complete I.3.5.3.1, pp. 102–103. The covering criterion identifies the presheaf
and sheaf of Witt modules on the enlarged Čech nerve. The comparison commutes with
changes of marked chart before passing to the derived category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Huber AnalyticSite EnlargedKummer KummerTorus EtaleKummerTower
open GlobalComparison FixedCech PrincipalCech LocalizedTower TiltedCech
open AlgebraicTopology Masullo.ADI.Scholze
open scoped NormedField Valued Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 2000] frameSheafify frameGrothendieck

namespace CoverRows

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X₀" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X₀ hn
local notation "Γ" => analyticPlus X₀
local notation "Ĉ" => completedColimit S Γ q
local notation "Z" k:max => periodFibrePowers c F s k
local notation "D" => TiltedCech.periodDiagram c F s
local notation "A" => LargeRing (Ainf c)

section Evaluation

local instance augmentWittLimits : HasFiniteLimits (AnalyticEtale X₀) :=
  AnalyticEtale.finiteLimits hn

private theorem iso_of_tilt (Y : (AnalyticProEtale X₀ hn)ᵒᵖ)
    (h : Function.Bijective (tiltSheafHom S Γ q Y)) :
    IsIso ((ainfToSheaf c E).app Y) := by
  have hw := Function.Bijective.comp
    (⟨WittVector.map_injective _ h.1, WittVector.map_surjective _ h.2⟩ :
      Function.Bijective (WittVector.map (p := q) (tiltSheafHom S Γ q Y)))
    (ULift.ringEquiv (R := WittVector q (SpecialTilt q ((Ĉ).obj Y)))).bijective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (congrArg Function.Bijective (funext fun x =>
    (ainfToSheaf_apply c E Y (ULift.down x)).trans
      (wittToSheaf_apply S Γ q Y (ULift.down x)))).mpr hw

private theorem enlarged_tilt [Nontrivial ((qTarget (.period c)).obj E)]
    (h : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)) (k : ℕ) :
    Function.Bijective (tiltSheafHom S Γ q (op (Z k).Z)) := by
  have := modelNonunit c F s
  have hq : Fact ¬IsUnit (q : ((Ĉ).obj (op (Z k).Z) : CommRingCat)) :=
    periodNerve_nonunit c F s k
  have he := h.evaluation (Z k).Z (periodFibrePowers_admissible c F s k) hq.out
  let e := tiltEquiv q ((Ĉ).obj (op (Z k).Z))
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr (he.comp e.bijective)
  refine Eq.trans ?_ (tiltSheafHom_evaluation S Γ (op (Z k).Z) (e x))
  exact congrArg (tiltSheafHom S Γ q (op (Z k).Z)) (e.symm_apply_apply x).symm

private theorem empty_completed [Subsingleton ((qTarget (.period c)).obj E)] (k : ℕ) :
    Subsingleton ((Ĉ).obj (op (Z k).Z)) := by
  have h₀ := (modelEquiv c F.d E F.torus).symm.toRingHom.codomain_trivial
  have h₁ := (algebraMap Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
    (plus c (coeff c F) (periodUnits c F s))).codomain_trivial
  have h₂ : Subsingleton ((integralPresheaf S Γ).obj (op (Z k).Z)) :=
    ⟨fun x y => (periodNerveIntegral c F s k).injective (LocallyConstant.ext fun _ =>
      h₁.elim _ _)⟩
  let R := (integralPresheaf S Γ).obj (op (Z k).Z)
  exact (algebraMap R (AdicCompletion (Ideal.span {(q : R)}) R)).codomain_trivial

private theorem empty_iso [Subsingleton ((qTarget (.period c)).obj E)] (k : ℕ) :
    IsIso ((ainfToSheaf c E).app (op (Z k).Z)) := by
  have hc := empty_completed c F s k
  have hs := tiltedSheaf_subsingleton S Γ q (op (Z k).Z) hc
  have ht := specialTilt_subsingleton (p := q) (R := (Ĉ).obj (op (Z k).Z))
    (isUnit_of_subsingleton _)
  exact iso_of_tilt c (op (Z k).Z) ⟨fun _ _ _ => ht.elim _ _,
    fun _ => ⟨0, hs.elim _ _⟩⟩

end Evaluation

/-- The actual sheafification map on each enlarged power of a marked chart. -/
theorem markedWitt_isIso (X : Marked c) (h : Marked.CoverCriterion c X) (n : SimplexCategory) :
    IsIso ((ainfToSheaf c X.base).app ((TiltedCech.periodDiagram c X.frame X.units).obj n)) := by
  have := X.good
  exact iso_of_tilt c _ (enlarged_tilt c X.frame X.units
    (DirectComparison.FrameMap.tilted c (E := X.base) h) n.len)

/-- All enlargements, including those of charts with zero completed model. -/
theorem enlargedWitt_isIso (h : ∀ X, Marked.CoverCriterion c X) (n : SimplexCategory) :
    IsIso ((ainfToSheaf c E).app ((D).obj n)) := by
  cases subsingleton_or_nontrivial ((qTarget (.period c)).obj E) with
  | inl hz => exact empty_iso c F s n.len
  | inr ht =>
    let X : Marked c := ⟨E, F, s, ht⟩
    exact markedWitt_isIso c X (h X) n

/-- In particular the principal piece may be empty and the units are arbitrary. -/
theorem pieceWitt_isIso {R : smoothZ.FullSubcategory} (P : Principal.Piece R)
    (u : Set.Ici (P.frame.completedUnits (.period c))) (h : ∀ X, Marked.CoverCriterion c X)
    (n : SimplexCategory) :
    IsIso ((ainfToSheaf c P.ring).app ((TiltedCech.periodDiagram c P.frame u).obj n)) :=
  enlargedWitt_isIso c P.frame u h n

/-- Restrict the site map to the whole cosimplicial diagram of enlarged powers. -/
@[expose] def enlargedWitt :
    D ⋙ siteAinfModules c E ⟶ D ⋙ (wittModule c E).obj :=
  Functor.whiskerLeft (D) (ainfToSheaf c E)

/-- The presheaf complex on the enlarged nerve, before any completion of sheaves. -/
@[expose] def enlargedAinfCech : CochainComplex (ModuleCat.{1} A) ℕ :=
  (alternatingCofaceMapComplex _).obj (D ⋙ siteAinfModules c E)

/-- The alternating comparison lands in the existing Witt Čech complex. -/
@[expose] def enlargedWittCech : enlargedAinfCech c F s ⟶ PeriodCech.wittCech c F s :=
  (alternatingCofaceMapComplex _).map (enlargedWitt c F s)

theorem enlargedWittCech_f (k : ℕ) :
    (enlargedWittCech c F s).f k = (ainfToSheaf c E).app ((D).obj ⦋k⦌) := rfl

/-- On a marked chart its own covering criterion suffices in every degree. -/
theorem markedWitt_cosimplicial (X : Marked c) (h : Marked.CoverCriterion c X) :
    IsIso (enlargedWitt c X.frame X.units) := by
  have (n : SimplexCategory) : IsIso ((enlargedWitt c X.frame X.units).app n) :=
    markedWitt_isIso c X h n
  exact NatIso.isIso_of_isIso_app _

theorem markedWitt_alternating (X : Marked c) (h : Marked.CoverCriterion c X) :
    IsIso (enlargedWittCech c X.frame X.units) := by
  have := markedWitt_cosimplicial c X h
  exact (alternatingCofaceMapComplex _).map_isIso (enlargedWitt c X.frame X.units)

theorem enlargedWitt_cosimplicial (h : ∀ X, Marked.CoverCriterion c X) :
    IsIso (enlargedWitt c F s) := by
  have (n : SimplexCategory) : IsIso ((enlargedWitt c F s).app n) :=
    enlargedWitt_isIso c F s h n
  exact NatIso.isIso_of_isIso_app _

theorem enlargedWitt_alternating (h : ∀ X, Marked.CoverCriterion c X) :
    IsIso (enlargedWittCech c F s) := by
  have := enlargedWitt_cosimplicial c F s h
  exact (alternatingCofaceMapComplex _).map_isIso (enlargedWitt c F s)

section Change

private theorem restrict_square {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {M : Type 2} [Category.{1} M] {u : C ⥤ B} {P W : C ⥤ M} {Q V : B ⥤ M}
    {I : SimplexCategory ⥤ C} {J : SimplexCategory ⥤ B}
    (τ : I ⋙ u ⟶ J) (a : P ⟶ W) (b : Q ⟶ V)
    (r : P ⟶ u ⋙ Q) (t : W ⟶ u ⋙ V) (sq : a ≫ t = r ≫ Functor.whiskerLeft u b) :
    Functor.whiskerLeft I a ≫ Functor.whiskerLeft I t ≫ Functor.whiskerRight τ V =
      (Functor.whiskerLeft I r ≫ Functor.whiskerRight τ Q) ≫ Functor.whiskerLeft J b := by
  refine NatTrans.ext (funext fun i => ?_)
  have e := NatTrans.congr_app sq (I.obj i)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    ← Category.assoc, e]
  rw [Category.assoc, Category.assoc]
  exact congrArg (r.app (I.obj i) ≫ ·) (b.naturality (τ.app i)).symm

variable {X Y : Marked c} (f : Marked.Change X Y)

local notation "DX" => TiltedCech.periodDiagram c (Marked.frame X) (Marked.units X)
local notation "DY" => TiltedCech.periodDiagram c (Marked.frame Y) (Marked.units Y)
local notation "τ" => analyticDiagram c (Marked.Change.ring f) (Marked.frame X) (Marked.frame Y)
  (Marked.units X) (Marked.units Y) (Marked.Change.completed f)
local notation "wc" => wittModuleChange c (affineGenericMap c (Marked.Change.ring f))
  (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base X))
  (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base Y))
  (affineGenericScalars c (Marked.base X)) (affineGenericScalars c (Marked.base Y))
  (affineGenericScalars_natural c (Marked.Change.ring f))

/-- First change the presheaf coefficients, then restrict along the map of powers. -/
@[expose] def enlargedAinfChange :
    DX ⋙ siteAinfModules c X.base ⟶ DY ⋙ siteAinfModules c Y.base :=
  Functor.whiskerLeft (DX) (siteWittBase c f.ring) ≫
    Functor.whiskerRight (τ) (siteAinfModules c Y.base)

/-- The analogous map using the pullback of the analytic Witt sheaf. -/
@[expose] def enlargedSheafChange :
    DX ⋙ (wittModule c X.base).obj ⟶ DY ⋙ (wittModule c Y.base).obj :=
  Functor.whiskerLeft (DX) (wc).hom ≫ Functor.whiskerRight (τ) (wittModule c Y.base).obj

/-- The site square followed by naturality along the map of Čech nerves. -/
theorem enlargedWitt_square :
    enlargedWitt c X.frame X.units ≫ enlargedSheafChange c f =
      enlargedAinfChange c f ≫ enlargedWitt c Y.frame Y.units :=
  restrict_square (τ) (ainfToSheaf c X.base) (ainfToSheaf c Y.base)
    (siteWittBase c f.ring) (wc).hom (siteWitt_square c f.ring)

/-- Change of enlarged presheaf complexes before sheafification. -/
@[expose] def enlargedAinfCechChange :
    enlargedAinfCech c X.frame X.units ⟶ enlargedAinfCech c Y.frame Y.units :=
  (alternatingCofaceMapComplex _).map (enlargedAinfChange c f)

/-- The alternating map on the sheaf side is the geometric Witt Čech change. -/
theorem enlargedSheafChange_alternating :
    (alternatingCofaceMapComplex _).map (enlargedSheafChange c f) =
      wittCechChange c f.ring X.frame Y.frame X.units Y.units f.completed := by
  exact HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- Compatibility with the prescribed map of Witt Čech complexes for any marked change. -/
theorem enlargedWittCech_square :
    enlargedWittCech c X.frame X.units ≫
        wittCechChange c f.ring X.frame Y.frame X.units Y.units f.completed =
      enlargedAinfCechChange c f ≫ enlargedWittCech c Y.frame Y.units := by
  have e := congrArg (alternatingCofaceMapComplex _).map (enlargedWitt_square c f)
  rw [Functor.map_comp, Functor.map_comp, enlargedSheafChange_alternating] at e
  exact e

end Change

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
