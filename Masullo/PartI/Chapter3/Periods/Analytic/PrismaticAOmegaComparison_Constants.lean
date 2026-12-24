module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Scalars

/-!
# Constants in the Čech trivializations

The comparison is tested on the valuation ring, in the integral
presheaf. No acyclicity is needed to pass to completed Witt vectors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

/-- The affine scalars transported using the rigid isomorphism are pulled
back from the ground through the structural map of the smooth model. -/
theorem affineGenericScalars_eq (E : smoothZ.FullSubcategory) :
    affineGenericScalars c E = geometricScalars c (FixedCech.affineGenericBase c E) := by
  have h := smoothModelRigidIso_scalars c E
  rw [Specialization.scalars_eq] at h
  unfold geometricScalars FixedCech.affineGenericBase
  rw [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc, ← h,
    ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp,
    Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

section Constants

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ) [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "N" k:max => PComp(q, LC k)

local instance weakScalar : TopologicalSpace W := weakTopology c b U
local instance ringScalar : IsTopologicalRing W := topologicalWitt c b U

attribute [local instance] nerve_nonunit

variable {C₀ : Type 1} [Category.{0} C₀] [HasFiniteLimits C₀] (S : Data C₀)
    (Γ : C₀ᵒᵖ ⥤ CommRingCat.{0}) (a : 𝒪[c.C] →+* Γ.obj (op (⊤_ C₀)))
    (Y : (objects S).FullSubcategoryᵒᵖ)

local notation "D" => Functor.obj (integralPresheaf S Γ) Y
local notation "J" => (Functor.obj (completeRing q) D : CommRingCat)
local notation "ι" => (CommRingCat.Hom.hom (NatTrans.app (integralBase S Γ c a) Y) : O →+* (D : CommRingCat))
local notation "f" => (RingHom.comp (algebraMap (D : CommRingCat) PComp(q, (D : CommRingCat))) ι : O →+* J)

variable [hj : Fact ¬IsUnit (p.val : (completeRing p.val).obj (Functor.obj (integralPresheaf S Γ) Y))]

private theorem transport_scalar (k : ℕ) (e : (D : CommRingCat) ≃+* LC k)
    (h : ∀ (x : O) (g : H k), finish c b U (e (ι x) g) = towerBase c b U x) (r : Ainf c) :
    nerveWittEquiv c b U k
      (@transportWitt q hp D (CommRingCat.of (LC k)) hj (nerve_nonunit c b U k)
        e.toCommRingCatIso (WittVector.map (PreTilt.map q f) r)) =
      ContinuousMap.const _ (towerScalars c b U r) := by
  have : Fact ¬IsUnit (q : (completeRing q).obj (CommRingCat.of (LC k))) := nerve_nonunit c b U k
  apply ContinuousMap.ext
  intro g
  rw [ContinuousMap.const_apply]
  refine WittVector.ext fun i => PreTilt.ext fun j => ?_
  erw [nerveWittEquiv_coeff c b U k, transportWitt_def, WittVector.coeff_mapEquiv, PreTilt.mapEquiv_apply,
    PreTilt.coeff_map, WittVector.map_coeff, PreTilt.coeff_map,
    towerScalars_eq, periodMap_eq_map, WittVector.map_coeff,
    PreTilt.coeff_map]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff j (r.coeff i))
  have ht : ((completeRing q).mapIso e.toCommRingCatIso).commRingCatIsoToRingEquiv.toRingHom
      (f x) = algebraMap (LC k) (N k) (e (ι x)) :=
    KummerTorus.extend_of q e.toRingHom.toIntAlgHom (ι x)
  erw [← hx, ModP.map_mk, ModP.map_mk, ModP.map_mk, ht]
  have hz := h x g
  rw [finish_def] at hz
  exact (completedFunctionsMod_of q (H k) ↥P (e (ι x)) g).trans (congrArg (Ideal.Quotient.mk _) hz)

private theorem evaluate_scalar (k : ℕ) (e : (D : CommRingCat) ≃+* LC k)
    (h : ∀ (x : O) (g : H k), finish c b U (e (ι x) g) = towerBase c b U x)
    (v : WittVector q (PreTilt J q) ≃+* C(H k, W))
    (hv : ∀ y, v y = nerveWittEquiv c b U k
      (@transportWitt q hp D (CommRingCat.of (LC k)) hj (nerve_nonunit c b U k)
        e.toCommRingCatIso y)) (r : Ainf c) :
    @wittEvaluation _ _ _ S p hp Γ Y J _ hj (completionMod q (D : CommRingCat))
      (v.symm (ContinuousMap.const _ (towerScalars c b U r))) =
      ((wittBase S Γ c a).app Y).hom (ULift.up r) := by
  have ht := transport_scalar c b U S Γ a Y k e h r
  rw [← hv] at ht
  rw [← ht, RingEquiv.symm_apply_apply]
  refine wittEvaluation_base S c Γ a Y _ f ?_ r
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  erw [ModP.map_mk, ModP.map_mk]
  exact completionMod_of q _ _

end Constants

open TauCeti.Perfectoid IntegralQPeriod

section Period

variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Γ" => analyticPlus X
local notation "Z" k:max => periodFibrePowers c F s k
local instance scalarPeriodLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj (integralPresheaf S Γ) (op (PowerPresentation.Z (Z k)))
local notation "a" => analyticScalars c (affineGenericScalars c E) hn
local notation "β" => integralBase S Γ c a
local notation "ι" k:max => CommRingCat.Hom.hom (NatTrans.app β (op (PowerPresentation.Z (Z k))))

/-- The degree-zero integral coordinate test on the enlarged tower. -/
@[expose] def PeriodCech.IntegralScalars : Prop :=
  ∀ (x : O) (g : H 0), finish c b U (periodNerveIntegral c F s 0 ((ι 0) x) g) =
    towerBase c b U x

private theorem period_integral (h : PeriodCech.IntegralScalars c F s) (k : ℕ) (x : O) (g : H k) :
    finish c b U (periodNerveIntegral c F s k ((ι k) x) g) = towerBase c b U x := by
  induction k with
  | zero => exact h x g
  | succ k ih =>
    let j := Fin.last k
    let u := ((Z k).select (Z (k+1)) j.succ.succAbove).op
    have ht : (ι (k+1)) x = ((integralPresheaf S Γ).map u) ((ι k) x) :=
      ConcreteCategory.congr_hom ((β).naturality u) x
    rw [ht, ← periodSelect_apply, periodSelect_later, integralReparam_apply,
      ContinuousMap.const_apply, map_one]
    exact ih _

/-- Scalar compatibility on the enlarged nerve is already detected on
integral sections of the single tower, before completion or tilting. -/
theorem PeriodCech.preservesConstants_of_integral (h : PeriodCech.IntegralScalars c F s) :
    PeriodCech.PreservesConstants c F s := by
  intro k r
  have : Fact ¬IsUnit (q : (completeRing q).obj (Dₖ k)) := periodNerve_nonunit c F s k
  rw [cochainEvaluation_eq]
  exact evaluate_scalar c b U S Γ a (op (Z k).Z) k (periodNerveIntegral c F s k)
    (period_integral c F s h k) (periodNerveWitt c F s k) (periodNerveWitt_apply c F s k) r

end Period

section Fixed

open FixedCech
variable (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "H" => (Fin 0 → G)
local notation "Γ" => analyticPlus X
local notation "Y" => op (PowerPresentation.Z (frameFibrePowers c F 0))
local instance fixedLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "D" => Functor.obj (integralPresheaf S Γ) Y
local notation "J" => Functor.obj (completedColimit S Γ q) Y
local notation "a" => analyticScalars c (affineGenericScalars c E) hn
local notation "ι" => CommRingCat.Hom.hom (NatTrans.app (integralBase S Γ c a) Y)
local notation "W" => WittVector q (PreTilt (Completed c b U) q)
local instance weakFixed : TopologicalSpace W := weakTopology c b U
local instance ringFixed : IsTopologicalRing W := topologicalWitt c b U

attribute [local instance] frameNerve_nonunit

/-- Degree-zero computation rules for the fixed frame. The first two
are the defining formulas for the Witt equivalence and evaluation. -/
structure FixedCech.ScalarEquations : Prop where
  transport (y : WittVector q (PreTilt (J : CommRingCat) q)) :
    frameNerveWitt c E F 0 y =
      nerveWittEquiv c b U 0 (@transportWitt q hp D
        (CommRingCat.of (LocallyConstant H ↥(plus c b U)))
        (frameNerve_nonunit c E F 0) (nerve_nonunit c b U 0)
        (frameNerveIntegral c E F 0).toCommRingCatIso y)
  evaluation (y : C(H, W)) : frameEvaluation c E F 0 y =
    @wittEvaluation _ _ _ S p hp Γ Y (J : CommRingCat) _
      (frameNerve_nonunit c E F 0) (completionMod q (D : CommRingCat))
      ((frameNerveWitt c E F 0).symm y)
  integral (x : O) (g : H) :
    finish c b U (frameNerveIntegral c E F 0 (ι x) g) = towerBase c b U x

/-- The fixed-frame scalar check reduces to the same integral calculation. -/
theorem FixedCech.preservesConstants_of_integral (h : ScalarEquations c E F) :
    PreservesConstants c E F := by
  apply preservesConstants_of_zero
  intro r
  have : Fact ¬IsUnit (q : (completeRing q).obj D) := frameNerve_nonunit c E F 0
  rw [h.evaluation]
  exact evaluate_scalar c b U S Γ a Y 0 (frameNerveIntegral c E F 0) h.integral
    (frameNerveWitt c E F 0) h.transport r

end Fixed

end Masullo.Foundations.PrismaticSite.AOmega
