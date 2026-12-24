module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Closure
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Descent

/-!
# Comparing the framed tower with the tower for a generating list

The formal ring is level zero of the étale tower. Its identification
with the period model is `EtaleKummerTower.modelEquiv`. First compare
the two finite pushouts for the frame itself. Then use the filtered
colimit and extend the resulting maps by p-adic completeness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" n:max => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, n)
local notation "B" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "D" n:max => Torus(q, O, stage q (VerySmallFrame.d F) n)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)

/-- The structural coefficient map to the formal ring R₀. -/
def coeff : O →+* X 0 := (t₀).comp (algebraMap O (D 0))

/-- The frame as a list of units of R₀, in its original order. -/
def frameUnits (i : Fin F.d) : (X 0)ˣ :=
  Units.map (j₀).toMonoidHom (F.coord_mem i).choose

theorem frameUnits_val (i : Fin F.d) :
    (frameUnits c F i).val = j₀ (F.x (MvPolynomial.X i)) :=
  congrArg (j₀) (F.coord_mem i).choose_spec.2

local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "Γ" k:max => gamma q k O

theorem frame_evaluate : evaluate q 0 b U = t₀ := by
  apply torus_ext q 0
  · intro a
    rw [evaluate_coeff]
    rfl
  · intro i
    rw [evaluate_coord, frameUnits_val, ← F.torus_apply, ← (chart q _ _).comm]
    apply congrArg (t₀)
    rw [stageMap_zero, fromLaurent_X]

theorem frameSquare (n : ℕ) :
    Square q (t₀) (transition q F.d O (Nat.zero_le n)).toRingHom
      (base c b U n) (factor c b U n) := by
  have h := square c b U n
  exact Eq.mp (congrArg (fun a => Square q a (transition q F.d O (Nat.zero_le n)).toRingHom
    (base c b U n) (factor c b U n)) (frame_evaluate c F)) h

/-- At every finite level the auxiliary frame model agrees with the
actual framed stage, even before inverting p. -/
def frameEquiv (n : ℕ) : X n ≃+* S n :=
  (stageSquare c F.d F.torus n).equiv (frameSquare c F n)

theorem frameEquiv_base (n : ℕ) (a : X 0) :
    frameEquiv c F n (step c F.d F.torus (Nat.zero_le n) a) = base c b U n a :=
  (stageSquare c F.d F.torus n).equiv_left (frameSquare c F n) a

theorem frameEquiv_factor (n : ℕ) (a : D n) :
    frameEquiv c F n (toric q (stageMap c F.d n) F.torus a) = factor c b U n a :=
  (stageSquare c F.d F.torus n).equiv_right (frameSquare c F n) a

theorem frameEquiv_step {m n : ℕ} (h : m ≤ n) (x : X m) :
    frameEquiv c F n (step c F.d F.torus h x) = advance c b U h (frameEquiv c F m x) := by
  suffices (frameEquiv c F n).toRingHom.comp (step c F.d F.torus h) =
      (advance c b U h).comp (frameEquiv c F m).toRingHom from DFunLike.congr_fun this x
  apply (stageSquare c F.d F.torus m).ext
  · intro a
    change frameEquiv c F n ((step c F.d F.torus h).comp (step c F.d F.torus (Nat.zero_le m)) a) =
      advance c b U h (frameEquiv c F m (step c F.d F.torus (Nat.zero_le m) a))
    rw [step_comp, frameEquiv_base, frameEquiv_base, advance_base]
  · intro a
    change frameEquiv c F n (step c F.d F.torus h (toric q _ _ a)) =
      advance c b U h (frameEquiv c F m (toric q _ _ a))
    rw [step_toric, frameEquiv_factor, frameEquiv_factor, advance_factor]

theorem frameEquiv_action (n : ℕ) (t : Fin F.d → rootsOfUnity (q ^ n) O) (x : X n) :
    frameEquiv c F n (atStage c F.d F.torus n t x) =
      finiteTwist c b U n t (frameEquiv c F n x) := by
  suffices (frameEquiv c F n).toRingHom.comp (atStage c F.d F.torus n t).toAlgHom.toRingHom =
      (finiteTwist c b U n t).toAlgHom.toRingHom.comp (frameEquiv c F n).toRingHom from
    DFunLike.congr_fun this x
  apply (stageSquare c F.d F.torus n).ext
  · intro a
    change frameEquiv c F n (atStage c F.d F.torus n t (step c F.d F.torus _ a)) =
      finiteTwist c b U n t (frameEquiv c F n (step c F.d F.torus _ a))
    rw [atStage_base, frameEquiv_base, finiteTwist_base]
  · intro a
    change frameEquiv c F n (atStage c F.d F.torus n t (toric q _ _ a)) =
      finiteTwist c b U n t (frameEquiv c F n (toric q _ _ a))
    rw [atStage_toric, frameEquiv_factor, frameEquiv_factor, finiteTwist_factor]

section

private theorem frameLift : ∃ w : B →+* Completed c b U, ∀ n x,
    w (intoLimit c F.d F.torus n x) = toCompleted c b U n (frameEquiv c F n x) := by
  refine lift_stages q (fun n => X n) (fun _ _ h => step c F.d F.torus h)
    (intoLimit c F.d F.torus) (fun _ _ h => into_step c F.d F.torus h) ?_
    (into_dvd c F.d F.torus F.torus_etale)
    (fun n => (toCompleted c b U n).comp (frameEquiv c F n).toRingHom) ?_
  · intro y
    simpa only [pow_one] using frameApprox c F.d F.torus 1 y
  · intro m n h x
    change toCompleted c b U n (frameEquiv c F n (step c F.d F.torus h x)) =
      toCompleted c b U m (frameEquiv c F m x)
    rw [frameEquiv_step, toCompleted_advance]

end

/-- Compare the completed étale model to the completed normalization
of the generic frame tower. -/
def frameComparison : B →+* Completed c b U := (frameLift c F).choose

theorem frameComparison_stage (n : ℕ) (x : X n) :
    frameComparison c F (intoLimit c F.d F.torus n x) =
      toCompleted c b U n (frameEquiv c F n x) :=
  (frameLift c F).choose_spec n x

theorem frameComparison_action (t : Γ F.d) (x : B) :
    completedAction c b U t (frameComparison c F x) =
      frameComparison c F (onLimit c F.d F.torus t x) := by
  suffices (completedAction c b U t).toAlgHom.toRingHom.comp (frameComparison c F) =
      (frameComparison c F).comp (onLimit c F.d F.torus t).toAlgHom.toRingHom from
    DFunLike.congr_fun this x
  apply frame_ext c F.d F.torus
  intro n y
  change completedAction c b U t (frameComparison c F (intoLimit c F.d F.torus n y)) =
    frameComparison c F (onLimit c F.d F.torus t (intoLimit c F.d F.torus n y))
  rw [onLimit_stage, frameComparison_stage, frameComparison_stage,
    completedAction_stage, frameEquiv_action]

section Enlargement

variable {e f : ℕ}

local notation "Units₀" => (X 0)ˣ

/-- Paper: BS Theorem 17.2, p. 118. The comparison for any ordered
unit list containing the frame. -/
def comparison (V : Fin e → Units₀) (j : Fin F.d → Fin e) (h : ∀ i, V (j i) = U i) :
    B →+* Completed c b V :=
  (reindex c b U V j h).completed.comp (frameComparison c F)

theorem comparison_stage (V : Fin e → Units₀) (j : Fin F.d → Fin e)
    (h : ∀ i, V (j i) = U i) (n : ℕ) (x : X n) :
    comparison c F V j h (intoLimit c F.d F.torus n x) =
      toCompleted c b V n ((reindex c b U V j h).app n (frameEquiv c F n x)) := by
  rw [comparison, RingHom.comp_apply, frameComparison_stage, TowerMap.completed_stage]

theorem comparison_base (V : Fin e → Units₀) (j : Fin F.d → Fin e)
    (h : ∀ i, V (j i) = U i) (x : X 0) :
    comparison c F V j h (intoLimit c F.d F.torus 0 x) =
      finish c b V (algebraMap (X 0) (plus c b V) x) := by
  have e := frameEquiv_base c F 0 x
  rw [step_id, RingHom.id_apply] at e
  rw [comparison_stage, e, TowerMap.over, toCompleted_base]

theorem comparison_coordinate (V : Fin e → Units₀) (j : Fin F.d → Fin e)
    (h : ∀ i, V (j i) = U i) (n : ℕ) (i : Fin F.d) :
    comparison c F V j h (toric q (limitMap c F.d) F.torus (u q F.d O i n)) =
      toCompleted c b V n (unitRoot c b V n (j i)) := by
  have e : toric q (limitMap c F.d) F.torus (u q F.d O i n) = intoLimit c F.d F.torus n
      (toric q (stageMap c F.d n) F.torus (coord q F.d O i n)) := by
    rw [intoLimit_toric, u_def]
  rw [e, comparison_stage, frameEquiv_factor, ← unitRoot_def]
  exact congrArg (toCompleted c b V n) (reindex_root c b U V n j h i)

theorem comparison_action (V : Fin e → Units₀) (j : Fin F.d → Fin e)
    (h : ∀ i, V (j i) = U i) (t : Γ e) (x : B) :
    completedAction c b V t (comparison c F V j h x) =
      comparison c F V j h (onLimit c F.d F.torus (project c j t) x) := by
  rw [comparison, RingHom.comp_apply, completedAction_reindex,
    frameComparison_action, RingHom.comp_apply]

theorem comparison_reindex (V : Fin e → Units₀) (j : Fin F.d → Fin e)
    (h : ∀ i, V (j i) = U i) (W : Fin f → Units₀) (l : Fin e → Fin f)
    (hl : ∀ i, W (l i) = V i) (x : B) :
    (reindex c b V W l hl).completed (comparison c F V j h x) =
      comparison c F W (l ∘ j) (fun i => (hl _).trans (h i)) x := by
  rw [comparison, RingHom.comp_apply, ← TowerMap.completed_comp, reindex_comp, comparison,
    RingHom.comp_apply]

end Enlargement

end Masullo.Foundations.PrismaticSite.EnlargedKummer
