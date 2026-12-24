module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Naturality_Imports

/-!
# Naturality of the Kummer comparison on the tilt

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. The reduction map into
the sheaf exists before using acyclicity. This lets us apply the comparison
even when evaluation is known to be bijective only on the nerve.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Restriction

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {X : AdicSpace.{0}}

local notation "I" hX:max => integralPresheaf (ProEtale.analyticData X hX) (analyticPlus X)
local notation "q" => (p : ℕ)

/-- Evaluation of the tilt commutes with an arbitrary restriction on the site. -/
theorem evaluation_natural
    (hX : X.IsLocallyNoetherianAnalytic) {Y Z : AnalyticProEtale X hX}
    [hY : Fact ¬IsUnit (p.val : analyticPlusRing hX p.val Y)]
    [hZ : Fact ¬IsUnit (p.val : analyticPlusRing hX p.val Z)]
    (f : Z ⟶ Y) (x : PreTilt (analyticPlusRing hX q Y) q) :
    letI := AnalyticEtale.finiteLimits hX
    ((analyticTilted hX q).obj.map f.op).hom (analyticTiltEvaluation hX p Y x) =
      analyticTiltEvaluation hX p Z
        (PreTilt.map q (A := analyticPlusRing hX q Y) (B := analyticPlusRing hX q Z)
          ((completeRing q).map ((I hX).map f.op)).hom x) := by
  let := AnalyticEtale.finiteLimits hX
  exact @tiltEvaluation_natural _ _ _ (ProEtale.analyticData X hX) p hp (analyticPlus X)
    (op Y) (analyticPlusRing hX q Y) _ hY (completionMod q ((I hX).obj (op Y))) (op Z) f.op
    (analyticPlusRing hX q Z) _ hZ (completionMod q ((I hX).obj (op Z)))
    ((completeRing q).map ((I hX).map f.op)).hom (completionMod_natural q ((I hX).map f.op)) x

end Restriction

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Z" k:max => periodFibrePowers c F s k
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Cₖ" k:max => analyticPlusRing hn q (PowerPresentation.Z (Z k))
local notation "T" k:max => PreTilt (Cₖ k : CommRingCat) q
local notation "Y" k:max => op (PowerPresentation.Z (Z k))
local notation "A" => analyticTilted hn q
local instance tiltedCochainLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local instance tiltedCochainNonunit (k : ℕ) : Fact ¬IsUnit (q : (Cₖ k : CommRingCat)) :=
  periodNerve_nonunit c F s k

attribute [local instance] periodNerve_nonunit

local notation "W" => WittVector q (PreTilt B q)
local instance tiltedWeakCochain : TopologicalSpace W := weakTopology c b U
local instance tiltedRingCochain : IsTopologicalRing W := topologicalWitt c b U
local notation "L" k:max => C(H k, W)

local notation "M" k:max => (L k) ⧸ span {(q : L k)}
local notation "π₀" k:max => Ideal.Quotient.mk (span {(q : L k)})

/-- The zeroth Witt coordinate followed by sheafification, on representatives. -/
def reduceSections (k : ℕ) : WittVector q (T k) →+* (A).obj.obj (Y k) :=
  (analyticTiltEvaluation hn p (Z k).Z).comp WittVector.constantCoeff

theorem reduceSections_apply (k : ℕ) (x : WittVector q (T k)) :
    reduceSections c F s k x =
      analyticTiltEvaluation hn p (Z k).Z (WittVector.constantCoeff x) := by rfl

/-- Naturality for all vertex selections, including degeneracies. -/
theorem reduceSections_select {k l : ℕ} (σ : Fin (k+1) → Fin (l+1))
    (x : WittVector q (T k)) :
    reduceSections c F s l (periodWittSelect c F s σ x) =
      ((A).obj.map ((Z k).select (Z l) σ).op).hom (reduceSections c F s k x) := by
  rw [periodWittSelect_eq]
  exact (evaluation_natural (p := p) hn ((Z k).select (Z l) σ)
    (WittVector.constantCoeff x)).symm

/-- The alternating Čech coboundary of the tilted sheaf on the actual powers. -/
@[expose] def boundary (k : ℕ) (x : (A).obj.obj (Y k)) : (A).obj.obj (Y (k+1)) :=
  ∑ i : Fin (k+2), (-1 : ℤ) ^ i.val •
    ((A).obj.map ((Z k).select (Z (k+1)) i.succAbove).op).hom x

/-- Compatibility with the signed sum, including the change of base vertex. -/
theorem reduceSections_boundary (k : ℕ) (x : WittVector q (T k)) :
    reduceSections c F s (k+1) (periodCechBoundary c F s k x) =
      boundary c F s k (reduceSections c F s k x) := by
  erw [boundary, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
  erw [periodCechBoundary_eq c F s k x, map_add, map_sum]
  refine congrArg₂ (· + ·) (reduceSections_select c F s Fin.succ x) (Finset.sum_congr rfl ?_)
  intro j _
  erw [map_zsmul]
  exact congrArg ((-1 : ℤ) ^ (j.val + 1) • ·) (reduceSections_select c F s j.succ.succAbove x)

/-- Reduction of continuous cochains, independent of any choice of acyclicity data. -/
def reductionMap (k : ℕ) : M k →+* (A).obj.obj (Y k) :=
  let e := periodNerveWitt c F s k
  let f := (reduceSections c F s k).comp e.symm.toRingHom
  Ideal.Quotient.lift (span {(q : L k)}) f (by
    change span {(q : L k)} ≤ RingHom.ker f
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change analyticTiltEvaluation hn p (Z k).Z
      (WittVector.constantCoeff (e.symm (q : L k))) = 0
    rw [map_natCast]
    have h : WittVector.constantCoeff (q : WittVector q (T k)) = 0 :=
      (map_natCast _ q).trans (CharP.cast_eq_zero (T k) q)
    exact (congrArg (analyticTiltEvaluation hn p (Z k).Z) h).trans (map_zero _))

theorem reductionMap_apply (k : ℕ) (x : WittVector q (T k)) :
    reductionMap c F s k ((π₀ k) (periodNerveWitt c F s k x)) = reduceSections c F s k x :=
  congrArg (reduceSections c F s k) ((periodNerveWitt c F s k).symm_apply_apply x)

/-- Under the original tilted acyclicity hypothesis this is the exact map
underlying the existing comparison in each column. -/
theorem reductionMap_eq (h : AcyclicTilt c hn) (k : ℕ) :
    reductionMap c F s k = (tiltedCochainModP c F s h k).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  ext y
  obtain ⟨x,rfl⟩ := (periodNerveWitt c F s k).surjective y
  exact (reductionMap_apply c F s k x).trans (tiltedCochainModP_apply c F s h k x).symm

/-- Pullback of a representative along the selected vertices. -/
theorem tiltedCochainModP_select (h : AcyclicTilt c hn)
    {k l : ℕ} (σ : Fin (k+1) → Fin (l+1)) (x : WittVector q (T k)) :
    tiltedCochainModP c F s h l ((π₀ l) (periodNerveWitt c F s l (periodWittSelect c F s σ x))) =
      ((A).obj.map ((Z k).select (Z l) σ).op).hom
        (tiltedCochainModP c F s h k ((π₀ k) (periodNerveWitt c F s k x))) := by
  exact (tiltedCochainModP_apply c F s h l _).trans ((reduceSections_select c F s σ x).trans
    (congrArg _ (tiltedCochainModP_apply c F s h k x).symm))

local instance nerveScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥

/-- Strict intertwining of the continuous differential and the sheaf differential. -/
theorem reductionMap_boundary (k : ℕ) (y : L k) :
    reductionMap c F s (k+1) ((π₀ (k+1))
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom y)) =
    boundary c F s k (reductionMap c F s k ((π₀ k) y)) := by
  obtain ⟨x,rfl⟩ := (periodNerveWitt c F s k).surjective y
  have e : periodNerveWitt c F s (k+1) (periodCechBoundary c F s k x) =
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom (periodNerveWitt c F s k x)) :=
    ContinuousMap.ext (periodCechBoundary_apply c F s k x)
  rw [← e]
  exact (reductionMap_apply c F s (k+1) _).trans ((reduceSections_boundary c F s k x).trans
    (congrArg (boundary c F s k) (reductionMap_apply c F s k x).symm))

/-- Paper: BMS §9. The given mod p Čech comparison is compatible with
the differentials for arbitrary continuous cochains. -/
theorem tiltedCochainModP_d (h : AcyclicTilt c hn) (k : ℕ) (y : L k) :
    tiltedCochainModP c F s h (k+1) ((π₀ (k+1))
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom y)) =
    boundary c F s k (tiltedCochainModP c F s h k ((π₀ k) y)) := by
  have e := reductionMap_boundary c F s k y
  rw [reductionMap_eq c F s h, reductionMap_eq c F s h] at e
  exact e

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
