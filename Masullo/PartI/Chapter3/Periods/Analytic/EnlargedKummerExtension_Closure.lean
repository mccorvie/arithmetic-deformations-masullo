module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Finite
public import Mathlib.Algebra.Colimit.Ring
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Closure_Imports

/-!
# The generic direct limit and the completed integral closure

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, p. 118. The closure
contains the images of all integral pushouts. No assertion that those
images exhaust the closure enters the construction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e f : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ) (W : Fin f → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Dₙ" n:max => Torus(q, O, stage q d n)
local notation "Γ" k:max => gamma q k O

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)

section

variable {B T : Type} [CommRing B] [CommRing T]

theorem generic_ext (p : ℕ) {g h : GenericRing p B →+* T}
    (he : ∀ x, g (algebraMap B _ x) = h (algebraMap B _ x)) : g = h :=
  IsLocalization.ringHom_ext (.powers (p : B)) (RingHom.ext he)

end

/-- Transition of generic finite étale covers. -/
def transitionK (m n : ℕ) (h : m ≤ n) : K m →+* K n :=
  localMap q _ _ (advance c b U h)

theorem transitionK_apply {m n : ℕ} (h : m ≤ n) (x : S m) :
    transitionK c b U m n h (algebraMap (S m) _ x) =
      algebraMap (S n) _ (advance c b U h x) :=
  localMap_apply q (K m) (K n) (advance c b U h) x

theorem directed :
    DirectedSystem (fun n => K n) (fun i j h => transitionK c b U i j h) where
  map_self {i} x := by
    suffices transitionK c b U i i le_rfl = RingHom.id _ from DFunLike.congr_fun this x
    apply generic_ext q
    intro y
    rw [transitionK_apply, advance_id, RingHom.id_apply]
  map_map {k j i} h l x := by
    suffices (transitionK c b U j k l).comp (transitionK c b U i j h) =
        transitionK c b U i k (h.trans l) from DFunLike.congr_fun this x
    apply generic_ext q
    intro y
    rw [RingHom.comp_apply, transitionK_apply, transitionK_apply, advance_comp, transitionK_apply]

/-- Paper: BS Theorem 17.2, p. 118. The filtered colimit K∞ before
taking integral elements or completing. -/
@[expose] def GenericLimit : Type :=
  Ring.DirectLimit (fun n => K n) (fun m n h => transitionK c b U m n h)

instance instLimitRing : CommRing (GenericLimit c b U) :=
  inferInstanceAs (CommRing (Ring.DirectLimit (fun n => K n)
    (fun m n h => transitionK c b U m n h)))

local notation "L" => GenericLimit c b U

/-- The structure maps of the filtered colimit. -/
def intoK (n : ℕ) : K n →+* L :=
  Ring.DirectLimit.of (fun n => K n) (fun m n h => transitionK c b U m n h) n

theorem intoK_transition {m n : ℕ} (h : m ≤ n) (x : K m) :
    intoK c b U n (transitionK c b U m n h x) = intoK c b U m x :=
  Ring.DirectLimit.of_f (G := fun n => K n) (f := fun m n h => transitionK c b U m n h) h x

theorem exists_stage (x : L) : ∃ n y, intoK c b U n y = x :=
  Ring.DirectLimit.induction_on (G := fun n => K n)
    (f := fun m n h => transitionK c b U m n h) x (fun n y => ⟨n,y,rfl⟩)

/-- A compatible cocone of maps out of the finite generic extensions. -/
def descK {T : Type} [CommRing T] (a : ∀ n, K n →+* T)
    (h : ∀ m n l x, a n (transitionK c b U m n l x) = a m x) : L →+* T :=
  Ring.DirectLimit.lift (fun n => K n) (fun m n l => transitionK c b U m n l) T a h

theorem descK_into {T : Type} [CommRing T] (a : ∀ n, K n →+* T)
    (h : ∀ m n l x, a n (transitionK c b U m n l x) = a m x) (n : ℕ) (x : K n) :
    descK c b U a h (intoK c b U n x) = a n x :=
  Ring.DirectLimit.lift_of (G := fun n => K n) (f := fun m n l => transitionK c b U m n l)
    T a h n x

/-- Integral finite levels map to the generic limit. -/
def modelToK (n : ℕ) : S n →+* L := (intoK c b U n).comp (algebraMap (S n) _)

theorem modelToK_apply (n : ℕ) (x : S n) :
    modelToK c b U n x = intoK c b U n (algebraMap (S n) _ x) := by rfl

theorem modelToK_advance {m n : ℕ} (h : m ≤ n) (x : S m) :
    modelToK c b U n (advance c b U h x) = modelToK c b U m x := by
  have e := intoK_transition c b U h (algebraMap (S m) _ x)
  rw [transitionK_apply] at e
  exact e

instance instLimitAlgebra : Algebra A L :=
  ((modelToK c b U 0).comp (base c b U 0)).toAlgebra

theorem modelToK_base (n : ℕ) (a : A) :
    modelToK c b U n (base c b U n a) = algebraMap A L a := by
  have e := modelToK_advance c b U (Nat.zero_le n) (base c b U 0 a)
  rw [advance_base] at e
  exact e

theorem prime_unit : IsUnit (q : L) := by
  have h := (IsLocalization.Away.algebraMap_isUnit («S» := K 0) (q : S 0)).map (intoK c b U 0)
  rwa [map_natCast, map_natCast] at h

/-- Paper: BS Theorem 17.2, p. 118. All elements integral over the
formal base inside K∞, with no choice of a bounded subring. -/
@[expose] def plus : Subalgebra A L := integralClosure A L

theorem mem_plus (x : L) : x ∈ plus c b U ↔ IsIntegral A x := Iff.rfl

/-- The auxiliary root algebra lands in the actual closure by finiteness. -/
def toPlus (n : ℕ) : S n →+* plus c b U :=
  (modelToK c b U n).codRestrict (plus c b U).toSubring (fun x => by
    let := (base c b U n).toAlgebra
    have : Module.Finite A (S n) := base_finite c b U n
    exact (IsIntegral.of_finite A x).map_of_comp_eq (RingHom.id A) (modelToK c b U n)
      (RingHom.ext fun a => (modelToK_base c b U n a).symm))

theorem toPlus_val (n : ℕ) (x : S n) :
    (toPlus c b U n x).val = modelToK c b U n x := by rfl

theorem toPlus_advance {m n : ℕ} (h : m ≤ n) (x : S m) :
    toPlus c b U n (advance c b U h x) = toPlus c b U m x :=
  Subtype.ext (modelToK_advance c b U h x)

theorem toPlus_base (n : ℕ) (a : A) :
    toPlus c b U n (base c b U n a) = algebraMap A (plus c b U) a :=
  Subtype.ext (modelToK_base c b U n a)

/-- Paper: BS Theorem 17.2, p. 118. The p-completed integral closure. -/
@[expose] def Completed : Type := PComp(q, ↥(plus c b U))

instance instCompletedRing : CommRing (Completed c b U) :=
  inferInstanceAs (CommRing PComp(q, ↥(plus c b U)))

instance instCompletedComplete :
    IsAdicComplete (span {(q : Completed c b U)}) (Completed c b U) :=
  complete q ↥(plus c b U)

/-- Completion map on integral elements. -/
def finish : plus c b U →+* Completed c b U :=
  algebraMap (plus c b U) PComp(q, ↥(plus c b U))

theorem finish_def : finish c b U = algebraMap (plus c b U) PComp(q, ↥(plus c b U)) := by rfl

theorem finish_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : Completed c b U →+* T}
    (h : ∀ x, u (finish c b U x) = v (finish c b U x)) : u = v :=
  completion_ext q (A := ↥(plus c b U)) h

/-- The compatible maps to the completed closure. -/
def toCompleted (n : ℕ) : S n →+* Completed c b U := (finish c b U).comp (toPlus c b U n)

theorem toCompleted_apply (n : ℕ) (x : S n) :
    toCompleted c b U n x = finish c b U (toPlus c b U n x) := by rfl

theorem toCompleted_advance {m n : ℕ} (h : m ≤ n) (x : S m) :
    toCompleted c b U n (advance c b U h x) = toCompleted c b U m x :=
  congrArg (finish c b U) (toPlus_advance c b U h x)

theorem toCompleted_base (n : ℕ) (a : A) :
    toCompleted c b U n (base c b U n a) = finish c b U (algebraMap A (plus c b U) a) :=
  congrArg (finish c b U) (toPlus_base c b U n a)

/-- Paper: BS Theorem 17.2, p. 118, footnote 22. The remaining
almost-purity input on the **uncompleted integral closure**. -/
@[expose] def ClosureFrobenius : Prop :=
  Function.Surjective fun x : ModP (plus c b U) q => x ^ q

/-- Surjectivity on the closure suffices. Regularity and the compatible
divisibility conditions follow from the generic limit and the coefficients. -/
theorem perfectoid (h : ClosureFrobenius c b U) : IsIntegralPerfectoid q (Completed c b U) := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a,ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O) hp.out.pos
  have e : algebraMap A (plus c b U) (b a) ^ q = q := by
    rw [← map_pow, ← map_pow, ha, map_natCast, map_natCast]
  have hi : IsIntegrallyClosedIn (plus c b U) L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  exact isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn (B := L)
    (by rw [map_natCast]; exact prime_unit c b U) (dvd_of_eq e) (dvd_of_eq e.symm) h

section

private theorem frobenius_before_completion (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R]
    [IsIntegralPerfectoid l PComp(l, R)] :
    Function.Surjective fun x : ModP R l => x ^ l := by
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  let j := algebraMap R PComp(l, R)
  obtain ⟨y,hy⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := l) (j z)
  obtain ⟨a,ha⟩ := approx l 1 y
  rw [pow_one] at ha
  have h : (l : PComp(l, R)) ∣ j (z - a ^ l) := by
    rw [map_sub, map_pow, ← mem_span_singleton, ← Ideal.Quotient.eq,
      Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hy), map_pow, map_pow,
      Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ha)]
  have h' := (KummerTorus.dvd_iff l 1 (z - a ^ l))
  rw [pow_one, pow_one] at h'
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  dsimp only
  rw [← map_pow]
  exact (Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (h'.mp h))).symm

end

/-- Perfectoidness of the completed integral closure is equivalent to
Frobenius surjectivity on the original closure modulo p. -/
theorem perfectoid_iff : IsIntegralPerfectoid q (Completed c b U) ↔ ClosureFrobenius c b U :=
  ⟨fun h => by
    have : IsIntegralPerfectoid q PComp(q, ↥(plus c b U)) := h
    exact frobenius_before_completion q ↥(plus c b U), perfectoid c b U⟩

namespace TowerMap

variable {c b U V W} (g : TowerMap c b V W) (f : TowerMap c b U V)

/-- The induced map between finite generic covers. -/
def atK (n : ℕ) : K n →+* Kn(q, c, b, V, n) := localMap q _ _ (f.app n)

theorem atK_apply (n : ℕ) (x : S n) :
    f.atK n (algebraMap (S n) _ x) = algebraMap Aux(q, c, b, V, n) _ (f.app n x) :=
  localMap_apply q (K n) Kn(q, c, b, V, n) (f.app n) x

theorem atK_transition {m n : ℕ} (h : m ≤ n) (x : K m) :
    f.atK n (transitionK c b U m n h x) = transitionK c b V m n h (f.atK m x) := by
  suffices (f.atK n).comp (transitionK c b U m n h) =
      (transitionK c b V m n h).comp (f.atK m) from DFunLike.congr_fun this x
  apply generic_ext q
  intro y
  rw [RingHom.comp_apply, transitionK_apply, atK_apply, f.natural,
    RingHom.comp_apply, atK_apply, transitionK_apply]

/-- Map of the filtered colimits. -/
def generic : L →+* GenericLimit c b V :=
  Ring.DirectLimit.lift (fun n => K n) (fun m n h => transitionK c b U m n h) _
    (fun n => (intoK c b V n).comp (f.atK n)) (fun m n h x => by
      rw [RingHom.comp_apply, atK_transition, intoK_transition, RingHom.comp_apply])

theorem generic_intoK (n : ℕ) (x : K n) :
    f.generic (intoK c b U n x) = intoK c b V n (f.atK n x) := by
  erw [generic, intoK, Ring.DirectLimit.lift_of]
  rfl

theorem generic_modelToK (n : ℕ) (x : S n) :
    f.generic (modelToK c b U n x) = modelToK c b V n (f.app n x) := by
  rw [modelToK, RingHom.comp_apply, generic_intoK, atK_apply, modelToK, RingHom.comp_apply]

theorem generic_base (x : A) :
    f.generic (algebraMap A L x) = algebraMap A (GenericLimit c b V) x := by
  rw [← modelToK_base c b U 0, generic_modelToK, f.over, modelToK_base]

theorem generic_id (x : L) : (identity c b U).generic x = x := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  have h : (identity c b U).atK n = RingHom.id _ := by
    apply generic_ext q
    intro a
    rw [atK_apply, identity_apply, RingHom.id_apply]
  rw [generic_intoK, h, RingHom.id_apply]

theorem generic_comp (x : L) : (g.comp f).generic x = g.generic (f.generic x) := by
  obtain ⟨n, y, rfl⟩ := exists_stage c b U x
  have h : (g.comp f).atK n = (g.atK n).comp (f.atK n) := by
    apply generic_ext q
    intro a
    rw [atK_apply, comp_apply, RingHom.comp_apply, atK_apply, atK_apply]
  rw [generic_intoK, h, RingHom.comp_apply, generic_intoK, generic_intoK]

/-- Restrict to the integral closures using preservation of integrality. -/
def onPlus : plus c b U →+* plus c b V :=
  (f.generic.comp (plus c b U).val.toRingHom).codRestrict (plus c b V).toSubring
    (fun x => ((mem_plus c b U _).mp x.property).map_of_comp_eq (RingHom.id A) f.generic
      (RingHom.ext fun a => (f.generic_base a).symm))

theorem onPlus_val (x : plus c b U) :
    (f.onPlus x).val = f.generic x.val := by rfl

theorem onPlus_id (x : plus c b U) : (identity c b U).onPlus x = x :=
  Subtype.ext (generic_id x.val)

theorem onPlus_comp (x : plus c b U) : (g.comp f).onPlus x = g.onPlus (f.onPlus x) :=
  Subtype.ext (generic_comp g f x.val)

theorem onPlus_toPlus (n : ℕ) (x : S n) :
    f.onPlus (toPlus c b U n x) = toPlus c b V n (f.app n x) :=
  Subtype.ext (f.generic_modelToK n x)

/-- The induced map on completed integral closures. -/
def completed : Completed c b U →+* Completed c b V :=
  extendTo q ((finish c b V).comp f.onPlus)

theorem completed_finish (x : plus c b U) :
    f.completed (finish c b U x) = finish c b V (f.onPlus x) :=
  extendTo_apply q ((finish c b V).comp f.onPlus) x

theorem completed_id (x : Completed c b U) : (identity c b U).completed x = x := by
  suffices (identity c b U).completed = RingHom.id _ from DFunLike.congr_fun this x
  apply completion_ext q (A := ↥(plus c b U))
  intro a
  change (identity c b U).completed (finish c b U a) = finish c b U a
  rw [completed_finish, onPlus_id]

theorem completed_comp (x : Completed c b U) :
    (g.comp f).completed x = g.completed (f.completed x) := by
  suffices (g.comp f).completed = g.completed.comp f.completed from DFunLike.congr_fun this x
  apply completion_ext q (A := ↥(plus c b U))
  intro a
  change (g.comp f).completed (finish c b U a) = g.completed (f.completed (finish c b U a))
  rw [completed_finish, onPlus_comp, completed_finish, completed_finish]

theorem completed_stage (n : ℕ) (x : S n) :
    f.completed (toCompleted c b U n x) = toCompleted c b V n (f.app n x) := by
  rw [toCompleted, RingHom.comp_apply, completed_finish, onPlus_toPlus,
    toCompleted, RingHom.comp_apply]

end TowerMap

section

variable {G B : Type} [Group G] [CommRing B]

private def automorphisms (a : G → B →+* B) (one : ∀ x, a 1 x = x)
    (mul : ∀ t s x, a (t*s) x = a t (a s x)) : G →* (B ≃ₐ[ℤ] B) where
  toFun t := (RingEquiv.ofRingHom (a t) (a t⁻¹)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← mul, mul_inv_cancel, one, RingHom.id_apply])
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← mul, inv_mul_cancel, one, RingHom.id_apply])).toIntAlgEquiv
  map_one' := AlgEquiv.ext one
  map_mul' t s := AlgEquiv.ext (mul t s)

end

/-- The Tate module product acts on the uncompleted generic extension. -/
def genericAction : Γ d →* (L ≃ₐ[ℤ] L) :=
  automorphisms (fun t => (twistMap c b U t).generic)
    (fun x => by rw [twistMap_one, TowerMap.generic_id])
    (fun t s x => by rw [twistMap_mul, TowerMap.generic_comp])

/-- The action restricts to all integral elements. -/
def plusAction : Γ d →* (↥(plus c b U) ≃ₐ[ℤ] ↥(plus c b U)) :=
  automorphisms (fun t => (twistMap c b U t).onPlus)
    (fun x => by rw [twistMap_one, TowerMap.onPlus_id])
    (fun t s x => by rw [twistMap_mul, TowerMap.onPlus_comp])

/-- Paper: BS Theorem 17.2, p. 118. The action on the completed integral closure. -/
def completedAction : Γ d →* (Completed c b U ≃ₐ[ℤ] Completed c b U) :=
  automorphisms (fun t => (twistMap c b U t).completed)
    (fun x => by rw [twistMap_one, TowerMap.completed_id])
    (fun t s x => by rw [twistMap_mul, TowerMap.completed_comp])

theorem genericAction_stage (t : Γ d) (n : ℕ) (x : K n) :
    letI := awayAction q (K n) (finiteTwist c b U n)
    genericAction c b U t (intoK c b U n x) = intoK c b U n (t.val n • x) := by
  let := awayAction q (K n) (finiteTwist c b U n)
  have e : (twistMap c b U t).atK n = MulSemiringAction.toRingHom _ _ (t.val n) := by
    apply generic_ext q
    intro a
    rw [TowerMap.atK_apply, twistMap_apply]
    exact (awayAction_apply q (K n) (finiteTwist c b U n) (t.val n) a).symm
  exact ((twistMap c b U t).generic_intoK n x).trans (congrArg (intoK c b U n)
    (DFunLike.congr_fun e x))

theorem plusAction_val (t : Γ d) (x : plus c b U) :
    (plusAction c b U t x).val = genericAction c b U t x.val :=
  (twistMap c b U t).onPlus_val x

theorem completedAction_apply (t : Γ d) (x : Completed c b U) :
    completedAction c b U t x = (twistMap c b U t).completed x := by rfl

theorem completedAction_finish (t : Γ d) (x : plus c b U) :
    completedAction c b U t (finish c b U x) = finish c b U (plusAction c b U t x) :=
  (twistMap c b U t).completed_finish x

theorem completedAction_stage (t : Γ d) (n : ℕ) (x : S n) :
    completedAction c b U t (toCompleted c b U n x) =
      toCompleted c b U n (finiteTwist c b U n (t.val n) x) := by
  rw [completedAction_apply, TowerMap.completed_stage, twistMap_apply]

theorem genericAction_reindex (j : Fin d → Fin e) (h : ∀ i, V (j i) = U i)
    (t : Γ e) (x : L) :
    genericAction c b V t ((reindex c b U V j h).generic x) =
      (reindex c b U V j h).generic (genericAction c b U (project c j t) x) := by
  change (twistMap c b V t).generic _ =
    (reindex c b U V j h).generic ((twistMap c b U (project c j t)).generic x)
  rw [← TowerMap.generic_comp, reindex_twist, TowerMap.generic_comp]

theorem plusAction_reindex (j : Fin d → Fin e) (h : ∀ i, V (j i) = U i)
    (t : Γ e) (x : plus c b U) :
    plusAction c b V t ((reindex c b U V j h).onPlus x) =
      (reindex c b U V j h).onPlus (plusAction c b U (project c j t) x) := by
  apply Subtype.ext
  rw [plusAction_val, TowerMap.onPlus_val, TowerMap.onPlus_val, plusAction_val,
    genericAction_reindex]

theorem completedAction_reindex (j : Fin d → Fin e) (h : ∀ i, V (j i) = U i)
    (t : Γ e) (x : Completed c b U) :
    completedAction c b V t ((reindex c b U V j h).completed x) =
      (reindex c b U V j h).completed (completedAction c b U (project c j t) x) := by
  rw [completedAction_apply, completedAction_apply, ← TowerMap.completed_comp,
    reindex_twist, TowerMap.completed_comp]

end Masullo.Foundations.PrismaticSite.EnlargedKummer
