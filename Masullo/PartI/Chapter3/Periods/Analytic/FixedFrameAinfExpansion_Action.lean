module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Weights
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower

import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.IsAlgClosed

/-!
# Fixed-frame operators and the map into the Witt ring
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "j" => FrameLift.functionsIn I R
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))


theorem frameIdeal_fg : (I).FG := by
  rw [Ideal.span_insert]
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)

theorem frameXi : cyclotomicQuotient c = c.ξ := by
  rw [Cyclo.ξ, QCrys.qInteger_eq_sum, map_sum, cyclotomicQuotient]
  simp only [map_pow, WittVector.frobeniusEquiv_symm_teichmuller, fractionalCharacter,
    Function.iterate_one]

theorem frameMu : (μ) ∈ I := by
  rw [← cyclotomicQuotient_mul,frameXi]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Paper: BMS §9. The completed base change defining A(R)^□. -/
theorem frameComplete : IsAdicComplete I M :=
  FrameLift.complete I R (frameIdeal_fg c)

/-- Paper: BMS §9. The unique lift of the scaling of the i-th coordinate. -/
def frameGamma (i : Fin F.d) : M →ₐ[W₀] M :=
  (FrameLift.scaling I (frameIdeal_fg c) F Q (frameMu c) i).choose

theorem frameGamma_coord (i t : Fin F.d) :
    frameGamma c F i (X t) = if t = i then algebraMap W₀ M Q * X t else X t :=
  (FrameLift.scaling I (frameIdeal_fg c) F Q (frameMu c) i).choose_spec.1 t

theorem frameGamma_mod (i : Fin F.d) (x : M) : ∃ y, frameGamma c F i x - x = (μ) • y :=
  (FrameLift.scaling I (frameIdeal_fg c) F Q (frameMu c) i).choose_spec.2 x

theorem frameGamma_commute (i t : Fin F.d) :
    Function.Commute (frameGamma c F i) (frameGamma c F t) := by
  let g := frameGamma c F
  let J := span {algebraMap W₀ M (μ)}
  have hc := (IsAdicComplete.map_algebraMap_iff (S := M) I M).mpr (frameComplete c (R := R))
  have hJ : IsAdicComplete J M := FrameLift.smaller ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_map_of_mem (algebraMap W₀ M) (frameMu c))) (Submodule.fg_span_singleton _)
  have h (a : Fin F.d) (x : M) : Ideal.Quotient.mk J (g a x) = Ideal.Quotient.mk J x := by
    obtain ⟨y,hy⟩ := frameGamma_mod c F a x
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨y,hy.trans (Algebra.smul_def _ _)⟩)
  have := frameComplete c (R := R)
  suffices (g i).comp (g t) = (g t).comp (g i) from AlgHom.congr_fun this
  apply FrameLift.ext I (frameIdeal_fg c)
  apply DFunLike.congr_fun (FrameLift.unique F J
    (f := ((g i).comp (g t)).toRingHom.comp j) (g := ((g t).comp (g i)).toRingHom.comp j) ?_ ?_)
  · intro a
    change frameGamma c F i (frameGamma c F t (X a)) =
      frameGamma c F t (frameGamma c F i (X a))
    rw [frameGamma_coord, frameGamma_coord c F i]
    split_ifs <;> simp only [map_mul, AlgHom.commutes, frameGamma_coord] <;> split_ifs <;> rfl
  · intro x
    change Ideal.Quotient.mk J (g i (g t (j x))) = Ideal.Quotient.mk J (g t (g i (j x)))
    rw [h,h,h,h]

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "L" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "i₀" => intoLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) 0
local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q
local notation "θ₀" => WittVector.fontaineTheta O q
local notation "e" => frameNormalization c F

section Witt

variable [PeriodPair c] [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

local instance frameScalars : Algebra W₀ W := (w).toAlgebra

theorem framePerfectoid : IsIntegralPerfectoid q T :=
  perfectoid c b U (frameFrobenius c F)

private theorem basePerfectoid : IsIntegralPerfectoid q O := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid

theorem frameKernel : RingHom.ker θ = span {w c.ξ} := by
  have := basePerfectoid c
  have := framePerfectoid c F
  rw [towerScalars_eq, periodMap_eq_map]
  exact WittVector.ker_fontaineTheta_eq_span_map _ (PeriodPair.kernel (c := c))

theorem frameWitt_complete : IsAdicComplete I W := by
  have := framePerfectoid c F
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (frameKernel c F)
  apply (IsAdicComplete.map_algebraMap_iff (S := W) I W).mp
  change IsAdicComplete (Ideal.map w I) W
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := (w c.ξ).coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl

theorem frameWitt_regular : w c.ξ ∈ W⁰ := by
  have := framePerfectoid c F
  exact IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span (frameKernel c F)

theorem frameBase (x : A) : e (i₀ x) = toCompleted c b U 0 (base c b U 0 x) := by
  have h := frameEquiv_base c F 0 x
  rw [step_id,RingHom.id_apply] at h
  rw [frameNormalization_apply, frameComparison_stage,h]

theorem frameCoeff (x : O) : e (i₀ (t₀ (algebraMap O _ x))) = towerBase c b U x := by
  rw [frameBase, ← frame_evaluate, evaluate_coeff, towerBase_eq c b U 0]

theorem frameTeich_theta (i : Fin F.d) :
    θ (towerTeich c b U i) = e (i₀ (j₀ (F.x (MvPolynomial.X i)))) := by
  rw [towerTeich_ofRoots, WittVector.fontaineTheta_teichmuller,
    PreTilt.untilt_ofRoots, frameBase, ← frameUnits_val]
  exact normalizedRoot_zero c b U i


private theorem frameMap_exists : ∃ f : M →ₐ[W₀] W,
    (∀ i, f (X i) = towerTeich c b U i) ∧
      ∀ x, θ (f (j x)) = e (i₀ (j₀ x)) := by
  have := framePerfectoid c F
  have := frameWitt_complete c F
  have hc := (IsAdicComplete.map_algebraMap_iff (S := W) I W).mpr (frameWitt_complete c F)
  have hJ : IsAdicComplete (RingHom.ker θ) W := by
    rw [frameKernel]
    refine FrameLift.smaller («I» := Ideal.map w I) ?_ (Submodule.fg_span_singleton _)
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem w (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let l := wittResidue p T
  let r := (e).toRingHom.comp ((i₀).comp j₀)
  obtain ⟨f,hf,hr⟩ := FrameLift.lift F (RingHom.ker θ)
    (l.symm.toRingHom.comp r) (towerTeich c b U) (by
      intro i
      apply l.injective
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply]
      exact (wittResidue_mk _).trans (frameTeich_theta c F i))
  obtain ⟨g,hg⟩ := FrameLift.extend I f
  refine ⟨g,fun i => (hg _).trans (hf i),fun x => ?_⟩
  rw [hg, ← wittResidue_mk, hr]
  exact l.apply_symm_apply _

/-- Paper: BMS §9. The integral summand maps to the Witt tower by
étale lifting along θ, sending each coordinate to its Teichmüller lift. -/
def frameToWitt : M →ₐ[W₀] W := (frameMap_exists c F).choose

theorem frameToWitt_coord (i : Fin F.d) :
    frameToWitt c F (X i) = towerTeich c b U i :=
  (frameMap_exists c F).choose_spec.1 i

theorem frameToWitt_theta (x : R) :
    θ (frameToWitt c F (j x)) = e (i₀ (j₀ x)) :=
  (frameMap_exists c F).choose_spec.2 x

theorem frameToWitt_scalar (a : W₀) : frameToWitt c F (algebraMap W₀ M a) = w a :=
  (frameToWitt c F).commutes a

theorem frameTheta_scalar (a : W₀) : θ (w a) = towerBase c b U (θ₀ a) := by
  rw [towerScalars_eq, periodMap_theta]

theorem frameToWitt_action (i : Fin F.d) (x : M) :
    frameToWitt c F (frameGamma c F i x) =
      wittAction c b U (direction c F.d i) (frameToWitt c F x) := by
  let σ := direction c F.d i
  let a : W →ₐ[W₀] W := { wittAction c b U σ with commutes' := towerScalars_fixed c b U σ }
  let f := frameToWitt c F
  have := frameWitt_complete c F
  have hc := (IsAdicComplete.map_algebraMap_iff (S := W) I W).mpr (frameWitt_complete c F)
  have hJ : IsAdicComplete (RingHom.ker θ) W := by
    rw [frameKernel]
    refine FrameLift.smaller («I» := Ideal.map w I) ?_ (Submodule.fg_span_singleton _)
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem w (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  suffices f.comp (frameGamma c F i) = a.comp f from AlgHom.congr_fun this x
  apply FrameLift.ext I (frameIdeal_fg c)
  apply DFunLike.congr_fun (FrameLift.unique F (RingHom.ker θ)
    (f := (f.comp (frameGamma c F i)).toRingHom.comp j)
    (g := (a.comp f).toRingHom.comp j) ?_ ?_)
  · intro t
    change frameToWitt c F (frameGamma c F i (X t)) =
      wittAction c b U (direction c F.d i) (frameToWitt c F (X t))
    rw [frameGamma_coord, frameToWitt_coord, towerTeich_action]
    split
    · rw [map_mul, frameToWitt_scalar, frameToWitt_coord]
    · rw [frameToWitt_coord]
  · intro y
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    change θ (f (frameGamma c F i (j y))) = θ (wittAction c b U σ (f (j y)))
    have hmu : θ (w (μ)) = 0 := by
      rw [frameTheta_scalar,map_sub,map_one,WittVector.fontaineTheta_teichmuller,c.roots.1,
        sub_self,map_zero]
    obtain ⟨z,hz⟩ := frameGamma_mod c F i (j y)
    rw [sub_eq_iff_eq_add.mp hz, map_add, map_add, Algebra.smul_def, map_mul,
      show f (algebraMap W₀ M (μ)) = w (μ) from frameToWitt_scalar c F _, map_mul,
      hmu,zero_mul, zero_add, wittAction_period, periodMap_theta]
    dsimp only [f]
    rw [frameToWitt_theta]
    change _ = completedAction c b U σ (e (i₀ (j₀ y)))
    rw [frameNormalization_apply,frameComparison_action,onLimit_base]

end Witt
end Masullo.Foundations.PrismaticSite.AOmega
