module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Finite

/-!
# Change of base on the completed integral closures

Paper: Complete I.3.5.3.1, p. 102. Pass the finite changes of charts through
generic fibres, their filtered union, the integral closure and completion.
At each step the maps respect composition and identities.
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

/-- The induced map between finite generic covers. -/
def atK (n : ℕ) : K n →+* (K' n) := localMap q _ _ (f.atLevel n)

theorem atK_apply (n : ℕ) (x : S n) :
    f.atK n (algebraMap (S n) _ x) = algebraMap (T n) _ (f.atLevel n x) :=
  localMap_apply q (K n) (K' n) (f.atLevel n) x

theorem atK_transition {m n : ℕ} (h : m ≤ n) (x : K m) :
    f.atK n (transitionK c b U m n h x) = transitionK c b' V m n h (f.atK m x) := by
  suffices (f.atK n).comp (transitionK c b U m n h) =
      (transitionK c b' V m n h).comp (f.atK m) from DFunLike.congr_fun this x
  apply generic_ext q
  intro y
  rw [RingHom.comp_apply, transitionK_apply, atK_apply, f.atLevel_natural,
    RingHom.comp_apply, atK_apply, transitionK_apply]

/-- Map of the filtered colimits. -/
def generic : L →+* GenericLimit c b' V :=
  descK c b U
    (fun n => (intoK c b' V n).comp (f.atK n)) (fun m n h x => by
      rw [RingHom.comp_apply, atK_transition, intoK_transition, RingHom.comp_apply])

theorem generic_intoK (n : ℕ) (x : K n) :
    f.generic (intoK c b U n x) = intoK c b' V n (f.atK n x) := by
  rw [generic, descK_into, RingHom.comp_apply]

theorem generic_modelToK (n : ℕ) (x : S n) :
    f.generic (modelToK c b U n x) = modelToK c b' V n (f.atLevel n x) := by
  rw [modelToK_apply, generic_intoK, atK_apply, modelToK_apply]

theorem generic_base (x : A) :
    f.generic (algebraMap A L x) = algebraMap B (GenericLimit c b' V) (f.baseMap x) := by
  rw [← modelToK_base c b U 0, generic_modelToK, atLevel_base, modelToK_base]

theorem generic_id (x : L) : (identity c b U).generic x = x := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  have h : (identity c b U).atK n = RingHom.id _ := by
    apply generic_ext q
    intro a
    rw [atK_apply, atLevel_id, RingHom.id_apply, RingHom.id_apply]
  rw [generic_intoK, h, RingHom.id_apply]

theorem generic_comp (x : L) : (f.comp g).generic x = g.generic (f.generic x) := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  have h : (f.comp g).atK n = (g.atK n).comp (f.atK n) := by
    apply generic_ext q
    intro a
    rw [atK_apply, atLevel_comp, RingHom.comp_apply, RingHom.comp_apply, atK_apply, atK_apply]
  rw [generic_intoK, h, RingHom.comp_apply, generic_intoK, generic_intoK]

/-- Restrict to the integral closures using preservation of integrality. -/
def onPlus : plus c b U →+* plus c b' V :=
  (f.generic.comp (plus c b U).val.toRingHom).codRestrict (plus c b' V).toSubring
    (fun x => ((mem_plus c b U _).mp x.property).map_of_comp_eq f.baseMap f.generic
      (RingHom.ext fun a => (f.generic_base a).symm))

theorem onPlus_val (x : plus c b U) :
    (f.onPlus x).val = f.generic x.val := by rfl

theorem onPlus_id (x : plus c b U) : (identity c b U).onPlus x = x :=
  Subtype.ext (generic_id x.val)

theorem onPlus_comp (x : plus c b U) : (f.comp g).onPlus x = g.onPlus (f.onPlus x) :=
  Subtype.ext (generic_comp f g x.val)

theorem onPlus_toPlus (n : ℕ) (x : S n) :
    f.onPlus (toPlus c b U n x) = toPlus c b' V n (f.atLevel n x) :=
  Subtype.ext (by rw [onPlus_val, toPlus_val, generic_modelToK, toPlus_val])

/-- The induced map on completed integral closures. -/
def completed : Completed c b U →+* Completed c b' V :=
  extendTo q ((finish c b' V).comp f.onPlus)

theorem completed_finish (x : plus c b U) :
    f.completed (finish c b U x) = finish c b' V (f.onPlus x) := by
  rw [finish_def c b U]
  exact extendTo_apply q ((finish c b' V).comp f.onPlus) x

theorem completed_id (x : Completed c b U) : (identity c b U).completed x = x := by
  suffices (identity c b U).completed = RingHom.id _ from DFunLike.congr_fun this x
  apply finish_ext c b U
  intro a
  change (identity c b U).completed (finish c b U a) = finish c b U a
  rw [completed_finish, onPlus_id]

theorem completed_comp (x : Completed c b U) :
    (f.comp g).completed x = g.completed (f.completed x) := by
  suffices (f.comp g).completed = g.completed.comp f.completed from DFunLike.congr_fun this x
  apply finish_ext c b U
  intro a
  change (f.comp g).completed (finish c b U a) = g.completed (f.completed (finish c b U a))
  rw [completed_finish, onPlus_comp, completed_finish, completed_finish]

theorem completed_stage (n : ℕ) (x : S n) :
    f.completed (toCompleted c b U n x) = toCompleted c b' V n (f.atLevel n x) := by
  rw [toCompleted_apply, completed_finish, onPlus_toPlus, toCompleted_apply]

end Change
end Masullo.Foundations.PrismaticSite.EnlargedKummer
