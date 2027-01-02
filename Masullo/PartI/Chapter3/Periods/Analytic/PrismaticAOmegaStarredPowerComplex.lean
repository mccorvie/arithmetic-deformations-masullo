module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerModel
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFaces
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Cochains
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameInflation

/-!
# Continuous cochains on the labelled test

Paper: Complete, I.3.5.3.1, p. 102. The alternating complex in this
model evaluates to the continuous cochains of the labelled Kummer tower.
-/

public section
noncomputable section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod IntegralSource Selection
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
attribute [local instance] labelledLimits
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "π" => fromSmall c F
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "sc₁" k:max => RingHom.comp (FrameNerve.model c F k)
  (algebraMap (QBase.V (QBase.period c)) Model)

open JacksonLog GlobalComparison Masullo.Foundations.ChartSite AlgebraicTopology
open scoped Simplicial
attribute [local instance] wNerve rNerve

local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt T q)
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "Rep" => kummerRepresentation c b V
local notation "CC" => continuousCochains c b V
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local instance labelledBase : TopologicalSpace W₀ := ⊥


theorem scalars (k : ℕ) (g : Hₛ k) :
    (Starred.point c b V g).comp (sc k) = towerBase c b V := by
  apply RingHom.ext
  intro a
  refine (DFunLike.congr_fun (point_pull c F g) ((sc₁ k) a)).trans ?_
  refine (congrArg (π).completed
    (DFunLike.congr_fun (FrameNerve.atEdge_scalars c F k (pr ∘ g)) a)).trans ?_
  exact fromSmall_base c F a

theorem value_smul (k : ℕ) (r : (Qb).ring) (x : (PC).obj ⦋k⦌) (g : Hₛ k) :
    nerveWittEquiv c b V k (r • x) g = towerScalars c b V r * nerveWittEquiv c b V k x g := by
  erw [point_witt, point_witt, towerScalars_eq]
  let f : O →+* N k := sc k
  refine (map_mul (EtaleKummerTower.periodMap q (Starred.point c b V g))
    (EtaleKummerTower.periodMap q f r) (show YV k from x)).trans ?_
  exact congrArg (· * _) (period_comp (r := q) f _ _ (scalars c F k g) r)

private theorem alternating_apply {R : Type} [CommRing R] (L : SimplexCategory ⥤ ModuleCat.{0} R)
    (k : ℕ) (x : L.obj ⦋k⦌) :
    (((alternatingCofaceMapComplex _).obj L).d k (k+1)).hom x =
      (L.map (SimplexCategory.δ 0)).hom x +
        ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • (L.map (SimplexCategory.δ j.succ)).hom x := by
  have h : ((alternatingCofaceMapComplex _).obj L).d k (k+1) =
      AlternatingCofaceMapComplex.objD L k :=
    CochainComplex.of_d (fun i => L.obj ⦋i⦌) _ k
  rw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ]
  erw [Fin.val_zero, pow_zero, one_zsmul, ModuleCat.hom_add, ModuleCat.hom_sum,
    LinearMap.add_apply, LinearMap.sum_apply]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => rfl)

/-- The evaluation in each degree of the labelled nerve. -/
def coordinates (k : ℕ) : (PM).obj ⦋k⦌ ⟶ (CC).X k :=
  let Z₀ : ModuleCat.{0} W₀ := (PM).obj ⦋k⦌
  ModuleCat.ofHom (R := W₀) («X» := Z₀) («Y» := C(Hₛ k, (Rep).V))
    (show Z₀ →ₗ[W₀] C(Hₛ k, (Rep).V) from
      { toFun := fun x => nerveWittEquiv c b V k x
        map_add' := fun x y => map_add (nerveWittEquiv c b V k) x y
        map_smul' := fun r x => ContinuousMap.ext fun g => value_smul c F k r x g })


theorem boundary (k : ℕ) (x : YV k) :
    (((Alt).obj PM).d k (k+1)).hom x = nerveBoundary c b V k x := by
  erw [alternating_apply PM k]
  refine congrArg₂ (· + ·)
    ((arrow_apply c F Fin.succ x).trans (operator_first c b V x)) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg ((-1 : ℤ) ^ (j.val+1) • ·)
    ((arrow_apply c F j.succ.succAbove x).trans (operator_later c b V j x))

/-- Evaluation on all tuples of deck transformations. -/
def complex : (Alt).obj PM ⟶ CC :=
  CochainComplex.ofHom (coordinates c F) (by
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, boundary c F k]
    exact ContinuousMap.ext (nerveBoundary_apply c b V k x))

theorem complex_value (k : ℕ) (x : YV k) :
    (show C(Hₛ k, (Rep).V) from ((complex c F).f k).hom x) =
      nerveWittEquiv c b V k x := by rfl

theorem complex_isIso : IsIso (complex c F) := by
  have hi : ∀ n : ℕ, IsIso ((complex c F).f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (nerveWittEquiv c b V n).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
