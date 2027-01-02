module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Closure

/-!
# Equivariance for the Kummer group under a change of integral charts

Paper: Complete I.3.5.3.1–2, pp. 102–104. Change of the base ring
and of the labels intertwines the source action with the action
through projection to the chosen labels.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Γ" k:max => gamma q k O

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [IsAdicComplete (span {(p.val : A)}) A] [IsAdicComplete (span {(p.val : B)}) B]
  [IsAdicComplete (span {(p.val : C)}) C]
  {b : 𝒪[c.C] →+* A} {b' : 𝒪[c.C] →+* B} {b'' : 𝒪[c.C] →+* C} {d e l : ℕ}
  {U : Fin d → Aˣ} {V : Fin e → Bˣ} {W : Fin l → Cˣ}

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "T" n:max => Aux(q, c, b', V, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b', V, n)

local notation "L" => GenericLimit c b U

namespace Change

variable (f : Change c b b' U V) (g : Change c b' b'' V W)


theorem atK_action (n : ℕ) (t : Γ e) (x : K n) :
    letI := awayAction q (K n) (finiteTwist c b U n)
    letI := awayAction q (K' n) (finiteTwist c b' V n)
    t.val n • f.atK n x = f.atK n ((project c f.index t).val n • x) := by
  letI := awayAction q (K n) (finiteTwist c b U n)
  letI := awayAction q (K' n) (finiteTwist c b' V n)
  suffices (MulSemiringAction.toRingHom _ (K' n) (t.val n)).comp (f.atK n) =
      (f.atK n).comp (MulSemiringAction.toRingHom _ (K n) ((project c f.index t).val n)) from
    RingHom.congr_fun this x
  apply generic_ext q
  intro a
  change t.val n • f.atK n (algebraMap (S n) _ a) =
    f.atK n ((project c f.index t).val n • algebraMap (S n) _ a)
  have h : (project c f.index t).val n = t.val n ∘ f.index :=
    funext (project_apply c n f.index t)
  rw [atK_apply, awayAction_apply q (K' n) (finiteTwist c b' V n),
    awayAction_apply q (K n) (finiteTwist c b U n), atK_apply, h, atLevel_twist]

theorem generic_action (t : Γ e) (x : L) :
    genericAction c b' V t (f.generic x) =
      f.generic (genericAction c b U (project c f.index t) x) := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  rw [generic_intoK, genericAction_stage, genericAction_stage, generic_intoK, atK_action]

theorem plus_action (t : Γ e) (x : plus c b U) :
    plusAction c b' V t (f.onPlus x) = f.onPlus (plusAction c b U (project c f.index t) x) := by
  apply Subtype.ext
  rw [plusAction_val, onPlus_val, onPlus_val, plusAction_val, generic_action]

theorem completed_action (t : Γ e) (x : Completed c b U) :
    completedAction c b' V t (f.completed x) =
      f.completed (completedAction c b U (project c f.index t) x) := by
  suffices (completedAction c b' V t).toAlgHom.toRingHom.comp f.completed =
      f.completed.comp (completedAction c b U (project c f.index t)).toAlgHom.toRingHom from
    RingHom.congr_fun this x
  apply finish_ext c b U
  intro a
  change completedAction c b' V t (f.completed (finish c b U a)) =
    f.completed (completedAction c b U (project c f.index t) (finish c b U a))
  rw [completed_finish, completedAction_finish, completedAction_finish, completed_finish,
    plus_action]

end Change
end Masullo.Foundations.PrismaticSite.EnlargedKummer
