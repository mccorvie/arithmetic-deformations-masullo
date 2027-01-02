module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Values
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Cochains

/-!
# The frame complex and inflation of continuous cochains

Paper: Complete I.3.5.3.1, p. 102. Evaluate the Witt trivialization on
a tuple of the actual frame, then reindex to a generating unit list.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
local notation "Z" k:max => periodFibrePowers c F s k
local instance cochainsLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Dₛ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "Cₛ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "π" => EnlargedKummer.reindex c b U V (frameSlots c F s) (periodUnits_frame c F s)
local notation "pr" => project c (frameSlots c F s)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

attribute [local instance] frameNerve_nonunit framePower_perfectoid
  periodNerve_nonunit periodNerveCompleted_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "Tₛ" k:max => WittVector q (PreTilt (Cₛ k : CommRingCat) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "scₛ" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V (QBase.period c)) Model)

open JacksonLog GlobalComparison Masullo.Foundations.ChartSite AlgebraicTopology
open scoped Simplicial
attribute [local instance] nerve_nonunit

local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "N" k:max => PComp(q, LC k)
local notation "W" => WittVector q (PreTilt B q)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Wₛ" => WittVector q (PreTilt (Completed c b V) q)
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "Rep" => kummerRepresentation c b U
local notation "CC" => continuousCochains c b U
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)

local instance cochainsWeak : TopologicalSpace W := weakTopology c b U
local instance cochainsRing : IsTopologicalRing W := topologicalWitt c b U
local instance cochainsBase : TopologicalSpace W₀ := ⊥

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

/-- The evaluation on the Witt nerve of the frame, before enlargement. -/
def coordinates (k : ℕ) : (PM).obj ⦋k⦌ ⟶ (CC).X k :=
  let Z₀ : ModuleCat.{0} W₀ := (PM).obj ⦋k⦌
  ModuleCat.ofHom (R := W₀) («X» := Z₀) («Y» := C(H k, (Rep).V))
    (show Z₀ →ₗ[W₀] C(H k, (Rep).V) from
      { toFun := fun x => frameNerveWitt c E F k x
        map_add' := fun x y => map_add (frameNerveWitt c E F k) x y
        map_smul' := fun r x => ContinuousMap.ext fun g => value_smul c F k r x g })

theorem arrow_witt {k l : ℕ} (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (arrow c F σ).hom.map.right.hom.toRingHom x = frameWittSelect c E F σ x := by
  rw [arrow_apply, periodMap_eq_map]
  rfl

theorem boundary (k : ℕ) (x : Tₖ k) :
    (((Alt).obj PM).d k (k+1)).hom x = frameCechBoundary c E F k x := by
  erw [alternating_apply PM k]
  refine congrArg₂ (· + ·) (arrow_witt c F Fin.succ x) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg ((-1 : ℤ) ^ (j.val+1) • ·) (arrow_witt c F j.succ.succAbove x)

/-- The actual frame in continuous inhomogeneous coordinates. -/
def frameComplex : (Alt).obj PM ⟶ CC :=
  CochainComplex.ofHom (coordinates c F) (by
    intro k
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, boundary c F k]
    exact ContinuousMap.ext (frameCechBoundary_apply c E F k x))

theorem frameComplex_isIso : IsIso (frameComplex c F) := by
  have hi : ∀ n : ℕ, IsIso ((frameComplex c F).f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (frameNerveWitt c E F n).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Passage to the enlarged family on the cosimplicial algebras. -/
@[expose] def reindex : PC ⟶ coefficients (tests c F s) :=
  Functor.whiskerRight (toEnlargement c F s)
    (Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙ underAlgebras (Qb).P)

local notation "Repₛ" => kummerRepresentation c b V
local notation "toPower" => CategoryTheory.Functor.map Alt (nerveModulesMap (reindex c F s))

private theorem power_value (k : ℕ)
    (y : (levelModules (coefficients (tests c F s))).obj ⦋k⦌) :
    ((powerComplex c F s).f k).hom y = edgeValues c F s k y := by
  refine Eq.trans ?_ (powerLinear_apply c F s k y)
  exact congrArg (fun f => ModuleCat.Hom.hom f y) (powerComplex_f c F s k)

theorem reindex_value (k : ℕ) (x : Tₖ k) (g : Hₛ k) :
    (show C(Hₛ k, (Repₛ).V) from (((toPower) ≫ powerComplex c F s).f k).hom x) g =
      edgeValues c F s k ((move c F s k).hom.map.right.hom.toRingHom x) g := by
  exact congrArg (fun v : C(Hₛ k, (Repₛ).V) => v g)
    (power_value c F s k (((toPower).f k).hom x))

theorem inflate_value (k : ℕ) (x : Tₖ k) (g : Hₛ k) :
    (show C(Hₛ k, (Repₛ).V) from ((frameComplex c F ≫ frameInflate c F s).f k).hom x) g =
      reindexWitt c F s (frameNerveWitt c E F k x (pr ∘ g)) := by
  exact frameInflate_apply c F s k (frameNerveWitt c E F k x) g

/-- The pullback of Witt sections is exactly inflation on cochains. -/
theorem reindex_complex :
    (Alt).map (nerveModulesMap (reindex c F s)) ≫ powerComplex c F s =
      frameComplex c F ≫ frameInflate c F s := by
  ext k : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  exact (reindex_value c F s k x g).trans
    ((move_edge c F s k x g).trans (inflate_value c F s k x g).symm)

/-- On the original coordinate tower the map is given by Witt evaluation. -/
theorem frameComplex_value (k : ℕ) (x : Tₖ k) :
    (show C(H k, (Rep).V) from ((frameComplex c F).f k).hom x) =
      frameNerveWitt c E F k x := by rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
