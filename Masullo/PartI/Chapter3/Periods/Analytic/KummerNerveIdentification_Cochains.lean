module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Actual
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Transport

/-!
# Continuous cochains from the geometric Čech presheaf

Paper: Complete I.3.5.3.1, p. 102, via BMS §§5, 9.
The alternating differential is taken on the actual pro-étale objects.
All completions, tilts and Witt vectors in this file precede sheafification.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance cochainLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "N" k:max => PComp(q, LC k)

private def nerveIso (k : ℕ) : (Dₖ k) ≅ CommRingCat.of (LC k) :=
  (periodNerveIntegral c F s k).toCommRingCatIso

/-- Completion of the computed integral Čech presheaf, in all degrees. -/
def periodNerveCompleted (k : ℕ) : Cₖ k ≅ CommRingCat.of (N k) :=
  (completeRing q).mapIso (nerveIso c F s k)

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] nerve_nonunit

theorem periodNerve_nonunit (k : ℕ) : Fact ¬IsUnit (q : (Cₖ k : CommRingCat)) :=
  completion_nonunit q (nerveIso c F s k) (nerve_nonunit c b U k)

attribute [local instance] periodNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "L" k:max => WittVector q (PreTilt (N k) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakCochain : TopologicalSpace W := weakTopology c b U
local instance ringCochain : IsTopologicalRing W := topologicalWitt c b U

/-- Tilt of the completed integral presheaf on the k-th fibre power. -/
def periodNerveTilt (k : ℕ) : PreTilt (Cₖ k : CommRingCat) q ≃+* PreTilt (N k) q :=
  PreTilt.mapEquiv q (periodNerveCompleted c F s k).commRingCatIsoToRingEquiv

private def wittIso (k : ℕ) : Tₖ k ≃+* L k :=
  @transportWitt q hp (Dₖ k) (CommRingCat.of (LC k))
    (periodNerve_nonunit c F s k) (nerve_nonunit c b U k) (nerveIso c F s k)

/-- Witt coefficients on the actual geometric fibre power, before sheafification. -/
def periodNerveWitt (k : ℕ) : Tₖ k ≃+* C(H k, W) :=
  (wittIso c F s k).trans (nerveWittEquiv c b U k)

variable {k l : ℕ}

/-- A pullback on Witt coefficients induced by a map of the geometric powers. -/
def periodWittSelect (σ : Fin (k+1) → Fin (l+1)) : Tₖ k →+* Tₖ l :=
  @pullWitt q hp (Dₖ k) (Dₖ l) (periodNerve_nonunit c F s k) (periodNerve_nonunit c F s l) ((I).map ((Z k).select (Z l) σ).op)

private theorem wittIso_select (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    wittIso c F s l (periodWittSelect c F s σ x) =
      @pullWitt q hp (CommRingCat.of (LC k)) (CommRingCat.of (LC l))
        (nerve_nonunit c b U k) (nerve_nonunit c b U l) (CommRingCat.ofHom (periodSelect c F s σ)) (wittIso c F s k x) := by
  refine @transportWitt_naturality q hp (Dₖ k) (CommRingCat.of (LC k))
    (Dₖ l) (CommRingCat.of (LC l)) (periodNerve_nonunit c F s k) (nerve_nonunit c b U k)
    (periodNerve_nonunit c F s l) (nerve_nonunit c b U l) (nerveIso c F s k) (nerveIso c F s l)
    ((I).map ((Z k).select (Z l) σ).op) _ ?_ x
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  exact periodSelect_apply c F s σ y

private theorem witt_first (x : Tₖ k) :
    wittIso c F s (k+1) (periodWittSelect c F s Fin.succ x) =
      firstFace c b U k (wittIso c F s k x) := by
  rw [wittIso_select, periodSelect_first]
  rfl

private theorem witt_later (j : Fin (k+1)) (x : Tₖ k) :
    wittIso c F s (k+1) (periodWittSelect c F s j.succ.succAbove x) =
      laterFace c b U j (wittIso c F s k x) := by
  rw [wittIso_select, periodSelect_later]
  rfl

/-- The alternating sum of the actual pullbacks omitting one vertex. -/
def periodCechBoundary (k : ℕ) (x : Tₖ k) : Tₖ (k+1) :=
  periodWittSelect c F s Fin.succ x +
    ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • periodWittSelect c F s j.succ.succAbove x

private theorem transportBoundary (x : Tₖ k) :
    wittIso c F s (k+1) (periodCechBoundary c F s k x) =
      nerveBoundary c b U k (wittIso c F s k x) := by
  delta periodCechBoundary nerveBoundary
  simp only [map_add, map_sum, map_zsmul, witt_first, witt_later]

local instance cochainScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥
local notation "Rep" => kummerRepresentation c b U

/-- Paper: Complete I.3.5.3.1, p. 102. The geometric alternating Čech
differential on the completed, tilted Witt presheaf becomes exactly the
continuous inhomogeneous differential, including the initial action. -/
theorem periodCechBoundary_apply (k : ℕ) (x : Tₖ k) (g : H (k+1)) :
    periodNerveWitt c F s (k+1) (periodCechBoundary c F s k x) g =
      (show C(H (k+1), (Rep).V) from ((continuousCochains c b U).d k (k+1)).hom
        (periodNerveWitt c F s k x)) g := by
  change nerveWittEquiv c b U _ (wittIso c F s _ _) g = _
  rw [transportBoundary]
  exact nerveBoundary_apply c b U k (wittIso c F s k x) g

local notation "Red" => (I ⋙ reduction q) ⋙ liftRing
local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)

/-- The comparison with ordinary mod-p sheaf sections at every power. -/
def nerveSpecial (k : ℕ) : ModP (Cₖ k : CommRingCat) q →+*
    (sheafify (ProEtaleSite S) Red).obj (op (Z k).Z) :=
  specialMap (p := p) S Γ (op (Z k).Z) (completionMod q (Dₖ k : CommRingCat))

/-- The comparison from continuous cochains to sections of the ordinary
Witt sheaf, without claiming that sheafification is harmless. -/
def cochainEvaluation (k : ℕ) : C(H k, W) →+* (WSh).obj.obj (op (Z k).Z) :=
  (@wittEvaluation _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
    (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))).comp
    (periodNerveWitt c F s k).symm.toRingHom

theorem cochainEvaluation_bijective (k : ℕ)
    (hi : Function.Injective (nerveSpecial c F s k))
    (hf : ∀ y, ∃ x, nerveSpecial c F s k x =
      ((sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
        (Functor.whiskerLeft I (specialFrob q)) liftRing)).app (op (Z k).Z)).hom y) :
    Function.Bijective (cochainEvaluation c F s k) :=
  (@wittEvaluation_bijective _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
    (periodNerve_nonunit c F s k)
    (completionMod q (Dₖ k : CommRingCat)) hi hf).comp (periodNerveWitt c F s k).symm.bijective

/-- Evaluate after transport from continuous cochains. -/
theorem cochainEvaluation_eq (k : ℕ) :
    cochainEvaluation c F s k =
      (@wittEvaluation _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
        (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))).comp
        (periodNerveWitt c F s k).symm.toRingHom := by rfl

/-- The restriction map is the one induced on the completed presheaf. -/
theorem periodWittSelect_eq (σ : Fin (k+1) → Fin (l+1)) :
    periodWittSelect c F s σ =
      @pullWitt q hp (Dₖ k) (Dₖ l) (periodNerve_nonunit c F s k) (periodNerve_nonunit c F s l)
        ((I).map ((Z k).select (Z l) σ).op) := by rfl

/-- The Čech differential is the alternating sum of face maps. -/
theorem periodCechBoundary_eq (k : ℕ) (x : Tₖ k) :
    periodCechBoundary c F s k x = periodWittSelect c F s Fin.succ x +
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • periodWittSelect c F s j.succ.succAbove x := by rfl

/-- Evaluation of the Witt trivialization through the integral one. -/
theorem periodNerveWitt_apply (k : ℕ) (x : Tₖ k) :
    periodNerveWitt c F s k x =
      nerveWittEquiv c b U k (@transportWitt q hp (Dₖ k) (CommRingCat.of (LC k))
        (periodNerve_nonunit c F s k) (nerve_nonunit c b U k)
        (periodNerveIntegral c F s k).toCommRingCatIso x) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
