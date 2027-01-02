module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Tests
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Cochains

/-!
# Continuous values of the coordinate Witt tests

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
local instance valuesLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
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

local instance valuesWeak : TopologicalSpace W := weakTopology c b U
local instance valuesRing : IsTopologicalRing W := topologicalWitt c b U
local instance valuesBase : TopologicalSpace W₀ := ⊥

/-- Formula for geometric Witt sections in inhomogeneous coordinates. -/
theorem atEdge_witt (k : ℕ) (x : Tₖ k) (g : H k) :
    frameNerveWitt c E F k x g = EtaleKummerTower.periodMap q (atEdge c F g) x := by
  have := frameNerve_nonunit c E F k
  have : Fact ¬IsUnit (q : (completeRing q).obj (Dₖ k)) := frameNerve_nonunit c E F k
  have : Fact ¬IsUnit (q : (completeRing q).obj (CommRingCat.of (LC k))) := nerve_nonunit c b U k
  have := nerve_nonunit c b U k
  refine WittVector.ext fun i => PreTilt.ext fun j => ?_
  erw [frameNerveWitt_apply, transportWitt_def, nerveWittEquiv_coeff c b U k]
  erw [WittVector.coeff_mapEquiv, PreTilt.mapEquiv_apply, PreTilt.coeff_map,
    periodMap_eq_map, WittVector.map_coeff, PreTilt.coeff_map]
  let z := PreTilt.coeff j (x.coeff i)
  obtain ⟨y,hy⟩ := completionMod_surj q (Dₖ k : CommRingCat) z
  dsimp only [z] at hy
  let f := (frameNerveIntegral c E F k).toRingHom
  have hh : ((completeRing q).mapIso (frameNerveIntegral c E F k).toCommRingCatIso).commRingCatIsoToRingEquiv.toRingHom
      (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) y) =
      algebraMap (LC k) (N k) (f y) :=
    KummerTorus.extend_of q f.toIntAlgHom y
  erw [← hy, ModP.map_mk, ModP.map_mk, hh, completedFunctionsMod_of, atEdge_of, finish_def]
  rfl

local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)

theorem atEdge_model (k : ℕ) (g : H k) (z : Model) :
    atEdge c F g (model c F k z) =
      finish c b U (algebraMap A P ((EnlargedKummer.formalEquiv c F).symm z)) := by
  rw [model_apply]
  refine (atEdge_of c F g (modelIntegral c F k z)).trans ?_
  exact congrArg (finish c b U) (modelIntegral_apply c F k z g)

theorem atEdge_scalars (k : ℕ) (g : H k) :
    (atEdge c F g).comp (sc k) = towerBase c b U := by
  apply RingHom.ext
  intro a
  have e : EnlargedKummer.formalEquiv c F ((b) a) =
      algebraMap (Qb).V ((qTarget Qb).obj E) a := by
    rw [formalEquiv_eq, ← evaluate_coeff q 0 b (frameUnits c F) a, frame_evaluate]
    exact groundEquiv_coeff c F.d F.torus a
  refine (atEdge_model c F k g (algebraMap (Qb).V Model a)).trans ?_
  refine Eq.trans ?_ ((towerBase_eq c b U 0 a).trans (toCompleted_base c b U 0 (b a))).symm
  exact congrArg (fun x => finish c b U (algebraMap A P x))
    ((congrArg (EnlargedKummer.formalEquiv c F).symm e.symm).trans
      ((EnlargedKummer.formalEquiv c F).symm_apply_apply _))

theorem value_smul (k : ℕ) (r : (Qb).ring) (x : (PC).obj ⦋k⦌) (g : H k) :
    frameNerveWitt c E F k (r • x) g = towerScalars c b U r * frameNerveWitt c E F k x g := by
  erw [atEdge_witt, atEdge_witt, towerScalars_eq]
  let f : O →+* (Cₖ k : CommRingCat) := sc k
  refine (map_mul (EtaleKummerTower.periodMap q (atEdge c F g))
    (EtaleKummerTower.periodMap q f r) (show Tₖ k from x)).trans ?_
  exact congrArg (· * _) (period_comp (r := q) f _ _ (atEdge_scalars c F k g) r)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Reindexing the Witt sections commutes with evaluation at every tuple. -/
theorem move_edge (k : ℕ) (x : Tₖ k) (g : Hₛ k) :
    edgeValues c F s k ((move c F s k).hom.map.right.hom.toRingHom x) g =
      reindexWitt c F s (frameNerveWitt c E F k x (pr ∘ g)) := by
  erw [edgeValues_apply, edgeMap_apply, move_apply, atEdge_witt]
  refine (period_comp (r := q) _ _ _ (pull_edge c F s g) x).trans ?_
  exact (period_comp (r := q) _ _ _ rfl x).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
