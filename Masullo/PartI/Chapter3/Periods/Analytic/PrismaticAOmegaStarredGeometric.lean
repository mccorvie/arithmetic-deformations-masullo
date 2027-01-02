module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerComplex
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Inflation

/-!
# The geometric map through the regular Witt evaluation

Paper: Complete, I.3.5.3.1, p. 102. The inflated geometric restriction
is obtained by evaluating the small envelopes at the specified generators.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison IntegralSource FixedCech
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid wNerve rNerve labelledBase
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "Qb" => QBase.period c
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "CC" => continuousCochains c b V
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "FPC" => coefficients (FrameNerve.diagram c F)
local notation "Lat" => liftComplex W₀

/-- Inflation agrees with pulling back the coordinate tests, already on cochains. -/
theorem frame_complex :
    (Alt).map (nerveModulesMap (frameChange c F)) ≫ complex c F =
      FrameNerve.frameComplex c F ≫ inflate c F := by
  ext k : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  let y := (move c F k).hom.map.right.hom.toRingHom x
  refine (congrArg (fun t => t g) (complex_value c F k y)).trans ?_
  refine (point_witt c b V y g).trans ((point_restrict c F g x).trans ?_)
  refine Eq.trans ?_ (inflate_apply c F k (((FrameNerve.frameComplex c F).f k).hom x) g).symm
  exact congrArg (fun t : C(Fin k → gamma p.val (VerySmallFrame.d F) 𝒪[c.C],
      (kummerRepresentation c b U).V) =>
    liftWitt c F (t (project c (Fin.castAdd (Finset.card F.units)) ∘ g)))
      (FrameNerve.frameComplex_value c F k x).symm

private theorem evaluation_normalization {R : Type} [CommRing R]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} R} (f : X ⟶ Y)
    {L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ L)
    (z : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ L)
    (h : (alternatingCofaceMapComplex _).map (nerveModulesMap f) ≫ a = z) :
    nerveTotalMap f ≫ (normalizationLimit Y).inv ≫
        (liftComplex R).map (inclusion (levelModules Y) ≫ a) =
      (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ z) := by
  apply (cancel_epi (normalizationLimit X).hom).mp
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, ← normalizationLimit_natural,
    Category.assoc, Iso.hom_inv_id_assoc, liftNormalizedMap, ← Functor.map_comp,
    ← Category.assoc, inclusion_natural, Category.assoc, h]


private theorem restriction_formula {R : Type} [CommRing R]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} R} (f : X ⟶ Y)
    {K : DerivedCategory (ModuleCat.{1} R)} (r : K ⟶ nerveTotal X) (t : K ⟶ nerveTotal Y)
    (hr : r ≫ nerveTotalMap f = t)
    {L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ L)
    (z : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ L)
    (h : (alternatingCofaceMapComplex _).map (nerveModulesMap f) ≫ a = z) :
    t ≫ (normalizationLimit Y).inv ≫ (liftComplex R).map (inclusion (levelModules Y) ≫ a) =
      r ≫ (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ z) := by
  rw [← hr, Category.assoc, evaluation_normalization f a z h]

private theorem restriction_post {R : Type} [CommRing R]
    {X : SimplexCategory ⥤ CommAlgCat.{0} R}
    {K : DerivedCategory (ModuleCat.{1} R)} (r : K ⟶ nerveTotal X)
    {J L : CochainComplex (ModuleCat.{0} R) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ J) (g : J ⟶ L) :
    (r ≫ (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ a)) ≫
        (liftComplex R).map g =
      r ≫ (normalizationLimit X).inv ≫ (liftComplex R).map (inclusion (levelModules X) ≫ a ≫ g) := by
  erw [Category.assoc, Category.assoc, ← (liftComplex R).map_comp, Category.assoc]

/-- Restrict to the labelled test and identify its underlying complex. -/
@[expose] def direct : (qSections Qb).obj E ⟶ (Lat).obj CC :=
  restrict (diagram c F) ≫ (normalizationLimit PC).inv ≫
    (Lat).map (inclusion PM ≫ complex c F)

theorem inflate_direct :
    FrameNerve.directFrame c F ≫ (Lat).map (inflate c F) = direct c F := by
  refine (restriction_post (restrict (FrameNerve.diagram c F))
    (FrameNerve.frameComplex c F) (inflate c F)).trans ?_
  exact (restriction_formula (frameChange c F) _ _ (restrict_change_frame c F)
    (complex c F) _ (frame_complex c F)).symm

variable (D : Stabilized F)
local notation "P₀" => present c D.q E (JacksonLog.fibre E)
variable [d : SmallEnvelopes (.period c) E (present c D.q E (JacksonLog.fibre E))]
local notation "SM" => smallNerve Qb E P₀

/-- Evaluate the normalized small nerve on the labelled tests. -/
@[expose] def ordinary :=
  inclusion (levelModules SM) ≫ (Alt).map (nerveModulesMap (comparison c F D)) ≫ complex c F

theorem small_direct :
    FrameNerve.directFrame c F ≫ (Lat).map (inflate c F) =
      smallRes Qb E P₀ ≫ (normalizationLimit SM).inv ≫ (Lat).map (ordinary c F D) := by
  have h : smallRes Qb E P₀ ≫ nerveTotalMap (comparison c F D) = restrict (diagram c F) :=
    (restrict_square c F D).trans (restrict_change_frame c F)
  exact (inflate_direct c F).trans
    (restriction_formula (comparison c F D) _ _ h (complex c F) _ rfl)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
