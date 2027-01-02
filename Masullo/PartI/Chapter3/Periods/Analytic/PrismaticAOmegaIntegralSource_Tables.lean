module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Tests

/-!
# Pullback from the coordinate nerve to any enlarged Kummer nerve

Paper: Complete Theorem I.3.5.3.1, p. 102, BS §17. The homomorphism
between integral sections is calculated in locally constant coordinates.
It commutes with all simplex operators including degeneracies.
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
local instance sourceLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Dₛ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "Cₛ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "π" => EnlargedKummer.reindex c b U V (frameSlots c F s) (periodUnits_frame c F s)
local notation "pr" => project c (frameSlots c F s)

private theorem initial_and_edges {A : Type} [Group A] {k : ℕ} (x : Fin (k+1) → A) :
    ∃ a : A, ∃ g : Fin k → A, ∀ i, x i = a * Fin.partialProd g i := by
  refine ⟨x 0, fun i => (x i.castSucc)⁻¹ * x i.succ, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, mul_one]
  | succ i ih => rw [Fin.partialProd_succ, ← mul_assoc, ← ih, mul_inv_cancel_left]

private theorem project_prod {A A' : Type} [Monoid A] [Monoid A']
    (f : A →* A') {k : ℕ} (x : Fin k → A) (i : Fin (k+1)) :
    Fin.partialProd (f ∘ x) i = f (Fin.partialProd x i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih, Function.comp_apply]

private def tupleProjection (k : ℕ) : C(Hₛ k, H k) where
  toFun g := pr ∘ g
  continuous_toFun := by
    have h : Continuous pr := by
      apply continuous_induced_rng.mpr
      refine continuous_pi fun n => continuous_pi fun i => ?_
      simp only [Function.comp_def, project_apply]
      exact (continuous_apply (frameSlots c F s i)).comp
        ((continuous_apply n).comp continuous_subtypeVal)
    exact continuous_pi fun i => h.comp (continuous_apply i)

/-- Integral sections on the actual powers, with the reindexing of
the tower on coefficients and projection on the tuple of edges. -/
def pullIntegral (k : ℕ) : (Dₖ k : CommRingCat) →+* (Dₛ k : CommRingCat) :=
  (periodNerveIntegral c F s k).symm.toRingHom.comp
    ((LocallyConstant.mapRingHom (π).onPlus).comp
      ((LocallyConstant.comapRingHom (tupleProjection c F s k)).comp
        (frameNerveIntegral c E F k).toRingHom))

theorem pullIntegral_apply (k : ℕ) (x : (Dₖ k : CommRingCat)) (g : Hₛ k) :
    periodNerveIntegral c F s k (pullIntegral c F s k x) g =
      (π).onPlus (frameNerveIntegral c E F k x (pr ∘ g)) := by
  rw [pullIntegral, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rfl

variable {k l : ℕ}

/-- Pullback of the integral sections of the frame by selection of vertices. -/
@[expose] def select (σ : Fin (k+1) → Fin (l+1)) :
    (Dₖ k : CommRingCat) →+* (Dₖ l : CommRingCat) :=
  ((I).map ((Y k).select (Y l) σ).op).hom

/-- Selection on integral sections of the enlarged tower. -/
@[expose] def selectEnlarged (σ : Fin (k+1) → Fin (l+1)) :
    (Dₛ k : CommRingCat) →+* (Dₛ l : CommRingCat) :=
  ((I).map ((Z k).select (Z l) σ).op).hom

theorem pullIntegral_natural (σ : Fin (k+1) → Fin (l+1)) :
    (pullIntegral c F s l).comp (select c F σ) =
      (selectEnlarged c F s σ).comp (pullIntegral c F s k) := by
  apply RingHom.ext
  intro x
  apply (periodNerveIntegral c F s l).injective
  apply LocallyConstant.ext
  intro y
  obtain ⟨a,g,hg⟩ := initial_and_edges (Fin.partialProd y ∘ σ)
  have h (i : Fin (k+1)) :
      Fin.partialProd (pr ∘ y) (σ i) = pr a * Fin.partialProd (pr ∘ g) i := by
    rw [project_prod, project_prod, ← map_mul, ← hg i]
    rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, pullIntegral_apply]
  refine (congrArg (π).onPlus
    (frameNerveIntegral_select c E F σ x (pr ∘ g) (pr ∘ y) (pr a) h)).trans ?_
  refine Eq.trans ?_ (periodNerveIntegral_select c F s σ (pullIntegral c F s k x) g y a hg).symm
  rw [pullIntegral_apply, plusAction_reindex]


local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)

/-- The point of the integral model represented by constant functions. -/
def modelIntegral (k : ℕ) : Model →+* (Dₖ k : CommRingCat) :=
  (frameNerveIntegral c E F k).symm.toRingHom.comp
    (LocallyConstant.constRingHom.comp
      ((algebraMap A P).comp (EnlargedKummer.formalEquiv c F).symm.toRingHom))

theorem modelIntegral_apply (k : ℕ) (z : Model) (g : H k) :
    frameNerveIntegral c E F k (modelIntegral c F k z) g =
      algebraMap A P ((EnlargedKummer.formalEquiv c F).symm z) := by
  rw [modelIntegral, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rfl

private theorem base_fixed (a : A) (u : G) :
    plusAction c b U u (algebraMap A P a) = algebraMap A P a := by
  apply Subtype.ext
  rw [plusAction_val]
  change genericAction c b U u (algebraMap A (GenericLimit c b U) a) =
    algebraMap A (GenericLimit c b U) a
  rw [← modelToK_base c b U 0, modelToK_apply, genericAction_stage,
    awayAction_apply q _ (finiteTwist c b U 0), finiteTwist_base]

theorem select_modelIntegral (σ : Fin (k+1) → Fin (l+1)) (z : Model) :
    select c F σ (modelIntegral c F k z) = modelIntegral c F l z := by
  apply (frameNerveIntegral c E F l).injective
  apply LocallyConstant.ext
  intro y
  obtain ⟨a,g,hg⟩ := initial_and_edges (Fin.partialProd y ∘ σ)
  refine (frameNerveIntegral_select c E F σ (modelIntegral c F k z) g y a hg).trans ?_
  rw [modelIntegral_apply, modelIntegral_apply, base_fixed]

theorem pullIntegral_model (k : ℕ) (z : Model) :
    pullIntegral c F s k (modelIntegral c F k z) =
      integralVertex c F s (0 : Fin (k+1))
        (algebraMap A (plus c b V) ((EnlargedKummer.formalEquiv c F).symm z)) := by
  apply (periodNerveIntegral c F s k).injective
  apply LocallyConstant.ext
  intro g
  rw [pullIntegral_apply, modelIntegral_apply, integralVertex_apply, Fin.partialProd_zero, map_one]
  rw [← toPlus_base c b U 0, TowerMap.onPlus_toPlus, TowerMap.over, toPlus_base]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
