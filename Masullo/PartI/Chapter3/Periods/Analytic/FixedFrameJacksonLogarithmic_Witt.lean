module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Witt_Imports

/-!
# The fixed-frame map to the Witt vectors of the Kummer tower

Paper: Complete I.3.5.3.1, p. 102 and BMS §9. Lift the level-zero map
along θ and extend it to the completed period coefficients. Étale uniqueness
identifies the coordinate dilations with the actual tower action.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory TauCeti TauCeti.Perfectoid Masullo.ADII Masullo.ADI.Primewise
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

section Complete

variable {D : Type} [CommRing D] [Fact ¬IsUnit (p.val : D)] [IsIntegralPerfectoid p.val D]
  (a : 𝒪[c.C] →+* D)
local notation "Y" => WittVector q (PreTilt D q)
local notation "θ" => WittVector.fontaineTheta D q

theorem kernel_eq : RingHom.ker θ = Ideal.span {periodMap q a c.ξ} := by
  have : IsIntegralPerfectoid q O := by
    have : IsPerfectoidTateRing q c.C := by
      apply isPerfectoidTateRing_of_isAlgClosed
      rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
    exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid
  rw [periodMap_eq_map]
  exact WittVector.ker_fontaineTheta_eq_span_map a (PeriodPair.kernel (c := c))

theorem period_complete :
    IsAdicComplete ((periodIdeal c).map (periodMap q a)) Y := by
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (kernel_eq c a)
  rw [periodIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := (periodMap q a c.ξ).coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl

include c a in
theorem kernel_complete : IsAdicComplete (RingHom.ker θ) Y := by
  have := period_complete c a
  rw [kernel_eq c a]
  apply IsAdicComplete.of_fg_le (I := (periodIdeal c).map (periodMap q a))
    (Submodule.fg_span_singleton _)
  rw [periodIdeal, Ideal.map_span, Set.image_pair]
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))

end Complete

variable {A : Type} [CommRing A] (F : VerySmallFrame A)
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "θ" => WittVector.fontaineTheta T q
local notation "S" => Polynomial ℤ
local notation "R" => S ⊗[ℤ] A
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "V" => coefficients p (periodScalars c) (periodIdeal c) A
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)

/-- The original ring, viewed in the tower before taking Witt vectors. -/
@[expose] def levelZero : A →+* T :=
  (toCompleted c b U 0).comp ((base c b U 0).comp j₀)

theorem levelZero_fixed (g : KummerTorus.gamma q F.d O) (a : A) :
    completedAction c b U g (levelZero c F a) = levelZero c F a := by
  simp only [levelZero, RingHom.comp_apply, completedAction_stage, finiteTwist_base]

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local instance fixedPerfectoid : IsIntegralPerfectoid q T :=
  EnlargedKummer.perfectoid c b U (frameFrobenius c F)

theorem fixedLift :
    ∃! u : A →+* W, (∀ i, u (F.x (MvPolynomial.X i)) = towerTeich c b U i) ∧
      ∀ a, θ (u a) = levelZero c F a := by
  have := kernel_complete c (towerBase c b U)
  apply integralLift F θ IsIntegralPerfectoid.surjective_fontaineTheta
  intro i
  rw [towerTeich_ofRoots, WittVector.fontaineTheta_teichmuller, PreTilt.untilt_ofRoots]
  change normalizedRoot c b U i 0 = _
  rw [normalizedRoot_zero, frameUnits_val]
  rfl

/-- Integral (degree zero) part of the period comparison. -/
def fixedPoint : A →+* W := (fixedLift c F).exists.choose

theorem fixedPoint_X (i : Fin F.d) :
    fixedPoint c F (F.x (MvPolynomial.X i)) = towerTeich c b U i :=
  (fixedLift c F).exists.choose_spec.1 i

theorem fixedPoint_theta (a : A) : θ (fixedPoint c F a) = levelZero c F a :=
  (fixedLift c F).exists.choose_spec.2 a

local notation "φ" => RingHom.comp (towerScalars c b U) (RingHom.comp (periodScalars c) (algebraMap S Ap))

private theorem parameter_small : (φ) h ∈ RingHom.ker θ := by
  rw [RingHom.comp_apply, RingHom.comp_apply, periodScalars_h, towerScalars_eq,
    kernel_eq c (towerBase c b U), Ideal.mem_span_singleton]
  exact map_dvd _ (Ideal.mem_span_singleton.mp (PeriodPair.pair (c := c)).sub_one)

private theorem extensions :
    ∃ u : H →+* W, (∀ z, u (algebraMap S H z) = (φ) z) ∧
      ∀ z a, u (algebraMap R H (z ⊗ₜ[ℤ] a)) = (φ) z * fixedPoint c F a := by
  have := kernel_complete c (towerBase c b U)
  exact existsExtension _ _ (parameter_small c F) (fixedPoint c F)

/-- The h-adic map into Witt vectors, before extension of scalars. -/
def hPoint : H →+* W := (extensions c F).choose

theorem hPoint_scalar (z : S) : hPoint c F (algebraMap S H z) = (φ) z :=
  (extensions c F).choose_spec.1 z

theorem hPoint_tensor (z : S) (a : A) :
    hPoint c F (algebraMap R H (z ⊗ₜ[ℤ] a)) = (φ) z * fixedPoint c F a :=
  (extensions c F).choose_spec.2 z a

theorem hPoint_t (i : Fin F.d) : hPoint c F ((frame F).t i) = towerTeich c b U i := by
  rw [EtaleFrame.t, frame_X, hPoint_tensor, map_one, one_mul, fixedPoint_X]

private theorem residue_fixed (g : KummerTorus.gamma q F.d O) (x : R) :
    Ideal.Quotient.mk (RingHom.ker θ)
        (wittAction c b U g (hPoint c F (algebraMap R H x))) =
      Ideal.Quotient.mk (RingHom.ker θ) (hPoint c F (algebraMap R H x)) := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    rw [hPoint_tensor, map_mul, RingHom.comp_apply, towerScalars_fixed, map_mul, map_mul,
      wittAction_period, periodMap_theta, fixedPoint_theta]
    exact congrArg (_ * ·) (levelZero_fixed c F g a)

theorem hPoint_shift (i : Fin F.d) (x : H) :
    hPoint c F ((frame F).shift i x) =
      wittAction c b U (direction c F.d i) (hPoint c F x) := by
  have := kernel_complete c (towerBase c b U)
  apply shift_unique (frame F) (RingHom.ker θ) (hPoint c F)
    (by rw [hPoint_scalar]; exact parameter_small c F) i _ _ _ (residue_fixed c F _)
  · intro z
    rw [hPoint_scalar, RingHom.comp_apply, towerScalars_fixed]
  · intro j
    rw [hPoint_t, towerTeich_action, hPoint_scalar, RingHom.comp_apply, RingHom.comp_apply,
      periodScalars_X]

local instance wittScalars : Algebra W₀ W := (towerScalars c b U).toAlgebra

theorem witt_complete : IsAdicComplete (periodIdeal c) W := by
  apply (IsAdicComplete.map_algebraMap_iff (periodIdeal c) W («S» := W)).mp
  change IsAdicComplete ((periodIdeal c).map (towerScalars c b U)) W
  rw [towerScalars_eq]
  exact period_complete c (towerBase c b U)

attribute [local instance] witt_complete

/-- Paper: BMS §9. Extension of the fixed-frame Witt point to the completed
Jackson coefficients, linear over the period ring. -/
def toWitt : V →ₗ[W₀] W :=
  evaluate p (periodScalars c) (periodIdeal c) (periodIdeal_fg c) (periodScalars_le c)
    (hPoint c F) (hPoint_scalar c F)

theorem toWitt_apply (x : H) :
    toWitt c F (includeCoeff p (periodScalars c) (periodIdeal c) x) = hPoint c F x :=
  evaluate_apply p _ _ _ _ (hPoint c F) (hPoint_scalar c F) x

theorem toWitt_original (a : A) :
    toWitt c F (original p (periodScalars c) (periodIdeal c) a) = fixedPoint c F a := by
  rw [original, toWitt_apply, hPoint_tensor, map_one, one_mul]

theorem toWitt_dilation (i : Fin F.d) (x : V) :
    toWitt c F (dilation p (periodScalars c) (periodIdeal c) (frame F) i x) =
      wittAction c b U (direction c F.d i) (toWitt c F x) :=
  evaluate_dilation p _ _ (periodIdeal_fg c) (periodScalars_le c) (hPoint c F)
    (hPoint_scalar c F) (frame F) i
      { wittAction c b U (direction c F.d i) with commutes' := towerScalars_fixed c b U _ }
      (hPoint_shift c F i) x

theorem toWitt_difference (i : Fin F.d) (x : V) :
    toWitt c F (((μ) • divided p (periodScalars c) (periodIdeal c) (frame F) i) x) =
      towerDiff c b U i (toWitt c F x) := by
  rw [period_difference]
  let y : V := dilation p (periodScalars c) (periodIdeal c) (frame F) i x
  change toWitt c F (y - x) = _
  rw [map_sub, towerDiff_apply]
  exact congrArg (· - toWitt c F x) (toWitt_dilation c F i x)

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
