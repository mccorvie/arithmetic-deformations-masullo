module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Action
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Lattice

/-!
# Teichmüller lifts of the fractional monomial basis
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid FrameLift


section
variable (p d : ℕ) [Fact p.Prime]

def denominator (z : ↥(box p d)) (i : Fin d) := (digits p d z i).choose

def numerator (z : ↥(box p d)) (i : Fin d) := (digits p d z i).choose_spec.choose

theorem numerator_spec (z : ↥(box p d)) (i : Fin d) :
    z.val.val i = (numerator p d z i : ℚ) / p^(denominator p d z i+1) ∧
      (z.val.val i = 0 → numerator p d z i = 0) ∧ (z.val.val i ≠ 0 → ¬p ∣ numerator p d z i) :=
  (digits p d z i).choose_spec.choose_spec

theorem boxSum (z : ↥(box p d)) :
    ∑ i, numerator p d z i • frac p d (denominator p d z i + 1) (Pi.single i 1) = z.val := by
  apply (lattice p d).subtype_injective
  rw [map_sum]
  funext t
  simp only [map_nsmul, Finset.sum_apply, Pi.smul_apply, AddSubgroup.subtype_apply,
    frac_val,scale_apply]
  simp only [nsmul_eq_mul]
  rw [Finset.sum_eq_single t, Pi.single_eq_same, Int.cast_one, ← mul_div_assoc, mul_one]
  · exact (numerator_spec p d z t).1.symm
  · intro i _ h
    rw [Pi.single_eq_of_ne (Ne.symm h),Int.cast_zero,zero_div,mul_zero]
  · simp

/-- The representative of the integral coset. -/
def origin : ↥(box p d) := ⟨0,fun _ => ⟨le_rfl,zero_lt_one⟩⟩

theorem origin_zero (i : Fin d) : (origin p d).val.val i = 0 := by rfl

end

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
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "l" => lattice q (VerySmallFrame.d F)
local notation "τ" => toric q (limitMap c (VerySmallFrame.d F)) (VerySmallFrame.torus F)
local notation "D" => Torus(q, O, l)
local notation "σ" i:max => wittAction c b U (direction c (VerySmallFrame.d F) i)
variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

/-- The shifted compatible system, using the roots in the finite normalized models. -/
@[expose] def frameShift (i : Fin F.d) (m : ℕ) : PreTilt T q :=
  PreTilt.ofRoots (fun n => normalizedRoot c b U i (m+n)) (fun n => normalizedRoot_pow c b U i (m+n))

theorem frameShift_theta (i : Fin F.d) (m : ℕ) :
    θ (WittVector.teichmuller q (frameShift c F i m)) = e (τ (u q F.d O i m)) := by
  rw [WittVector.fontaineTheta_teichmuller,frameShift, PreTilt.untilt_ofRoots,add_zero,
    u_def, ← intoLimit_toric, frameNormalization_apply, frameComparison_stage,
    frameEquiv_factor, ← unitRoot_def, normalizedRoot]

private theorem shift_action (i t : Fin F.d) (m : ℕ) :
    PreTilt.map q (completedAction c b U (direction c F.d t)).toAlgHom.toRingHom
        (frameShift c F i m) =
      if i = t then PreTilt.map q (towerBase c b U)
        ((frobeniusEquiv (PreTilt O q) q).symm^[m] c.ε) * frameShift c F i m
      else frameShift c F i m := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, frameShift, PreTilt.coeff_ofRoots, ModP.map_mk]
  change Ideal.Quotient.mk _ (completedAction c b U (direction c F.d t)
    (normalizedRoot c b U i (m+n))) = _
  rw [normalizedRoot,completedAction_stage,finiteTwist_root,map_mul, ← towerBase_eq, direction_apply]
  split
  · rw [map_mul, map_mul, PreTilt.coeff_map, PreTilt.coeff_ofRoots,
      PreTilt.coeff_iterate_frobeniusEquiv_symm, add_comm n m,
      PreTilt.coeff_eq_mk_untilt_iterate, ModP.map_mk, root_val]
    rfl
  · rw [PreTilt.coeff_ofRoots]
    simp only [Subgroup.coe_one, Units.val_one, map_one, one_mul,normalizedRoot]

theorem frameShift_action (i t : Fin F.d) (m : ℕ) :
    (σ t) (WittVector.teichmuller q (frameShift c F i m)) =
      if i = t then w (fractionalCharacter c m) * WittVector.teichmuller q (frameShift c F i m)
      else WittVector.teichmuller q (frameShift c F i m) := by
  rw [wittAction_period, periodMap_teich, shift_action, towerScalars_eq, fractionalCharacter,
    periodMap_teich]
  split
  · rw [map_mul]
  · rfl

local notation "m" z:max i:max => denominator q (VerySmallFrame.d F) z i + 1
local notation "a" z:max i:max => numerator q (VerySmallFrame.d F) z i

/-- Paper: BMS §9. The monomial attached to a fractional exponent vector. -/
@[expose] def frameMonomial (z : J) : W :=
  ∏ i, WittVector.teichmuller q (frameShift c F i (m z i)) ^ (a z i)

theorem frameMonomial_origin : frameMonomial c F (origin q F.d) = 1 := by
  rw [frameMonomial]
  apply Finset.prod_eq_one
  intro i _
  rw [(numerator_spec q F.d _ i).2.1 (origin_zero q F.d i),pow_zero]

theorem frameMonomial_theta (z : J) :
    θ (frameMonomial c F z) =
      e (τ (algebraMap (AddMonoidAlgebra O l) D (AddMonoidAlgebra.single z.val 1))) := by
  rw [frameMonomial,map_prod]
  simp only [map_pow,frameShift_theta, u_eq]
  simp only [← map_pow,← map_prod]
  rw [← boxSum q F.d z]
  simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.prod_single,Finset.prod_const_one]

def frameCharacter (z : J) (i : Fin F.d) : W₀ := fractionalCharacter c (m z i) ^ (a z i)

theorem frameCharacter_origin (i : Fin F.d) : frameCharacter c F (origin q F.d) i = 1 := by
  rw [frameCharacter,(numerator_spec q F.d _ i).2.1 (origin_zero q F.d i),pow_zero]

theorem frameMonomial_action (z : J) (t : Fin F.d) :
    (σ t) (frameMonomial c F z) = w (frameCharacter c F z t) * frameMonomial c F z := by
  rw [frameMonomial,map_prod,frameCharacter,map_pow]
  let v := fun i => WittVector.teichmuller q (frameShift c F i (m z i)) ^ (a z i)
  let u' := fun i => if i = t then w (fractionalCharacter c (m z i)) ^ (a z i) else 1
  have h (i : Fin F.d) : (σ t) (v i) = u' i * v i := by
    dsimp only [v,u']
    rw [map_pow,frameShift_action]
    split <;> simp only [mul_pow,one_mul]
  change ∏ i, (σ t) (v i) = _ * ∏ i, v i
  simp only [h,Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single t (f := u') (fun i _ hi => ite_eq_right hi) (by simp)]
  simp only [u',ite_true]

theorem frameCharacter_apply (z : J) (i : Fin F.d) :
    frameCharacter c F z i = fractionalCharacter c (m z i) ^ (a z i) := by rfl

end Masullo.Foundations.PrismaticSite.AOmega
