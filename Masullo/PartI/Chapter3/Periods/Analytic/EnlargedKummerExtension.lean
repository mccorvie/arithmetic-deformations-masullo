module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Normalization

/-!
# The enlarged Kummer tower

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, pp. 117–118, and
BMS Theorem 14.1, pp. 118–119.

* For a p-complete base A over O via b and an ordered list U of units
  of A, `Kn(p,c,b,U,n)` is the finite generic cover. See `genericSquare`,
  `torsor`, `rootK_pow`, `transitionK`, and `transitionK_finiteEtale`.
* `GenericLimit` is the direct limit of these covers. `plus` is the
  integral closure of A in it, and `Completed` is its p-adic completion.
  `genericAction`, `plusAction`, and `completedAction` are the respective
  actions of the product of Tate modules. `reindex` acts on all three.
* `frame_range` and `frame_plus` identify the power-bounded elements on
  the original étale tower. `frameNormalization` identifies that tower
  with the frame-only completed integral closure.
* For a very small frame F use A = stage zero, b = `coeff c F`, and
  U = `periodUnits c F s` for any s in the filtered system from
  `VerySmallFrame.period_verySmall`. The comparison `periodComparison`
  commutes both with the action and with enlargement.
* `perfectoid_iff` identifies the exact remaining condition on the
  enlarged closure, `ClosureFrobenius`. None of the constructions
  requires that condition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Generic

section

variable {D A B : Type} [CommRing D] [CommRing A] [CommRing B]

private theorem cancel_finiteEtale (u : D →+* A) (f : A →+* B)
    (hu : u.Etale) (h : (f.comp u).Finite ∧ (f.comp u).Etale) : f.Finite ∧ f.Etale := by
  let := u.toAlgebra
  let := f.toAlgebra
  let := (f.comp u).toAlgebra
  have : Algebra.Etale D A := hu
  have : Algebra.Etale D B := h.2
  have : Module.Finite D B := h.1
  have : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨Module.Finite.of_restrictScalars_finite D A B, Algebra.Etale.of_restrictScalars D A B⟩

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)

local notation "ι" n:max => localMap q (GenericRing q A) (K n) (base c b U n)

theorem generic_finiteEtale (n : ℕ) : (ι n).Finite ∧ (ι n).Etale := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h := torsor c b U n
  exact ⟨h.finite, h.etale⟩

theorem transitionK_base {m n : ℕ} (h : m ≤ n) :
    (transitionK c b U m n h).comp (ι m) = ι n := by
  apply generic_ext q
  intro a
  rw [RingHom.comp_apply, localMap_apply, transitionK_apply, advance_base, localMap_apply]

theorem transitionK_finiteEtale {m n : ℕ} (h : m ≤ n) :
    (transitionK c b U m n h).Finite ∧ (transitionK c b U m n h).Etale := by
  apply cancel_finiteEtale (ι m) _ (generic_finiteEtale c b U m).2
  rw [transitionK_base]
  exact generic_finiteEtale c b U n

/-- The specified root in the finite generic cover. -/
def rootK (n : ℕ) (i : Fin d) : K n :=
  algebraMap (S n) (K n) (unitRoot c b U n i)

theorem rootK_pow (n : ℕ) (i : Fin d) :
    rootK c b U n i ^ (q ^ n) = (ι n) (algebraMap A _ (U i).val) := by
  rw [rootK, ← map_pow, unitRoot_pow, localMap_apply]

theorem rootK_next (n : ℕ) (i : Fin d) :
    rootK c b U (n+1) i ^ q = transitionK c b U n (n+1) n.le_succ (rootK c b U n i) := by
  rw [rootK, rootK, transitionK_apply, advance_root, map_pow]

theorem rootK_action (n : ℕ) (t : Fin d → rootsOfUnity (q ^ n) O) (i : Fin d) :
    letI := awayAction q (K n) (finiteTwist c b U n)
    t • rootK c b U n i =
      (ι n) (algebraMap A _ (b (t i).val.val)) * rootK c b U n i := by
  let := awayAction q (K n) (finiteTwist c b U n)
  rw [rootK, awayAction_apply, finiteTwist_root, map_mul, localMap_apply]

/-- Scalar map of the generic extension. -/
def genericBase : GenericRing q A →+* GenericLimit c b U :=
  (intoK c b U 0).comp (ι 0)

theorem genericBase_stage (n : ℕ) (x : GenericRing q A) :
    intoK c b U n ((ι n) x) = genericBase c b U x := by
  rw [← transitionK_base c b U (Nat.zero_le n), RingHom.comp_apply, intoK_transition]
  rfl

theorem genericBase_formal (x : A) :
    genericBase c b U (algebraMap A _ x) = algebraMap A _ x := by
  rw [← genericBase_stage c b U 0, localMap_apply, ← modelToK_apply, modelToK_base]

section Reindex

variable {e : ℕ} (V : Fin e → Aˣ) (j : Fin d → Fin e)

theorem rootK_reindex (h : ∀ i, V (j i) = U i) (n : ℕ) (i : Fin d) :
    (reindex c b U V j h).atK n (rootK c b U n i) = rootK c b V n (j i) := by
  rw [rootK, rootK, TowerMap.atK_apply, reindex_root]

/-- Finite equivariance for an arbitrary tuple of roots of unity. -/
theorem finiteTwist_reindex (h : ∀ i, V (j i) = U i) (n : ℕ)
    (t : Fin e → rootsOfUnity (q ^ n) O) (x : S n) :
    finiteTwist c b V n t ((reindex c b U V j h).app n x) =
      (reindex c b U V j h).app n (finiteTwist c b U n (t ∘ j) x) := by
  let r := (reindex c b U V j h).app n
  suffices (finiteTwist c b V n t).toAlgHom.toRingHom.comp r =
      r.comp (finiteTwist c b U n (t ∘ j)).toAlgHom.toRingHom from DFunLike.congr_fun this x
  apply aux_ext c b U n
  · intro a
    change finiteTwist c b V n t (r (base c b U n a)) =
      r (finiteTwist c b U n (t ∘ j) (base c b U n a))
    rw [finiteTwist_base, show r (base c b U n a) = _ from
      (reindex c b U V j h).over n a, finiteTwist_base]
  · intro i
    change finiteTwist c b V n t (r (unitRoot c b U n i)) =
      r (finiteTwist c b U n (t ∘ j) (unitRoot c b U n i))
    dsimp only [r]
    rw [reindex_root, finiteTwist_root, finiteTwist_root, map_mul, TowerMap.over,
      reindex_root, Function.comp_apply]

end Reindex

section Continuity

open Filter Topology

local notation "H" => gamma q d O
local notation "T" => Completed c b U

/-- A single finite quotient of the Tate module product controls the
orbit of an integral element, even if it is outside the auxiliary models. -/
theorem plusAction_finite (x : plus c b U) :
    ∃ n, ∀ t s : H, t.val n = s.val n → plusAction c b U t x = plusAction c b U s x := by
  obtain ⟨n,y,hy⟩ := exists_stage c b U x.val
  refine ⟨n, fun t s h => Subtype.ext ?_⟩
  let := awayAction q (K n) (finiteTwist c b U n)
  rw [plusAction_val, plusAction_val, ← hy, genericAction_stage, genericAction_stage, h]

/-- Joint continuity for the p-adic topology on the completed closure
and the inverse limit topology on the product of Tate modules. -/
theorem continuousCompleted :
    letI := (span {(q : T)}).adicTopology
    Continuous (fun z : H × T => completedAction c b U z.1 z.2) := by
  let := (span {(q : T)}).adicTopology
  have had : IsAdic (span {(q : T)}) := rfl
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,x⟩
  apply (had.hasBasis_nhds _).tendsto_right_iff.mpr
  intro k _
  obtain ⟨y,hy⟩ : ∃ y, (q : T) ^ k ∣ x - finish c b U y := by
    rw [finish_def]
    exact approx q k x
  obtain ⟨n,hn⟩ := plusAction_finite c b U y
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : DiscreteTopology (Fin d → rootsOfUnity (q ^ n) O) := inferInstance
  have hc : Continuous (fun z : H × T => z.1.val n) :=
    (continuous_apply n).comp (continuous_subtypeVal.comp continuous_fst)
  have hg : ∀ᶠ z : H × T in 𝓝 (g,x), z.1.val n = g.val n :=
    (hc.tendsto (g,x)) ((isOpen_discrete {g.val n}).mem_nhds (Set.mem_singleton _))
  have hx := (continuous_snd.tendsto (g,x)).eventually
    ((had.hasBasis_nhds x).eventually_iff.mpr ⟨k, trivial, fun _ h => h⟩)
  filter_upwards [hg, hx] with z ht hu
  obtain ⟨a,ha,he⟩ := hu
  change x + a = z.2 at he
  refine ⟨completedAction c b U z.1 z.2 - completedAction c b U g x, ?_, add_sub_cancel _ _⟩
  rw [SetLike.mem_coe, span_singleton_pow, mem_span_singleton] at ha ⊢
  have hz : (q : T) ^ k ∣ z.2 - finish c b U y := by
    rw [← he, add_comm, add_sub_assoc]
    exact dvd_add ha hy
  have e := dvd_sub (map_dvd (completedAction c b U z.1) hz)
    (show completedAction c b U z.1 ((q : T) ^ k) ∣
        completedAction c b U g (x - finish c b U y) by
      simpa only [map_pow, map_natCast] using map_dvd (completedAction c b U g) hy)
  simpa only [map_pow, map_natCast, map_sub, completedAction_finish,
    hn z.1 g ht, sub_sub_sub_cancel_right] using e

end Continuity

end Generic

section Lists

variable {α : Type} {s t v : Finset α}

/-- Inclusion of finite sets written in the chosen finite enumerations. -/
def slots (h : s ⊆ t) (i : Fin s.card) : Fin t.card :=
  t.equivFin ⟨(s.equivFin.symm i).val, h (s.equivFin.symm i).property⟩

theorem slots_val (h : s ⊆ t) (i : Fin s.card) :
    (t.equivFin.symm (slots h i)).val = (s.equivFin.symm i).val := by
  rw [slots, Equiv.symm_apply_apply]

theorem slots_injective (h : s ⊆ t) : Function.Injective (slots h) := by
  intro i j e
  apply s.equivFin.symm.injective
  apply Subtype.ext
  rw [← slots_val h i, ← slots_val h j, e]

theorem slots_id : slots (Finset.Subset.refl s) = id := by
  funext i
  apply s.equivFin.symm.injective
  exact Subtype.ext (slots_val _ i)

theorem slots_comp (h : s ⊆ t) (l : t ⊆ v) : slots l ∘ slots h = slots (h.trans l) := by
  funext i
  apply v.equivFin.symm.injective
  apply Subtype.ext
  rw [Function.comp_apply, slots_val, slots_val, slots_val]

end Lists

section Period

open CategoryTheory

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s t v : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "b" => coeff c F

/-- Identify the period model with the formal base of the tower. -/
def formalEquiv : A ≃+* Model := groundEquiv c F.d F.torus

theorem formalEquiv_functions (x : E.obj) :
    formalEquiv c F (functions q (stageMap c F.d 0) F.torus x) =
      integralInput (.period c) E x :=
  groundEquiv_function c F.d F.torus x

/-- The entire generating set, transported along the level-zero
identification. Its cardinality determines the number of root groups. -/
def periodUnits (i : Fin s.val.card) : Aˣ :=
  Units.map (formalEquiv c F).symm.toMonoidHom (s.val.equivFin.symm i).val

local notation "U" x:max => periodUnits c F x

theorem periodUnits_val (i : Fin s.val.card) :
    formalEquiv c F ((U s) i).val = (s.val.equivFin.symm i).val.val :=
  (formalEquiv c F).apply_symm_apply _

theorem periodUnits_slots (h : s ≤ t) (i : Fin s.val.card) :
    (U t) (slots (s := s.val) (t := t.val) h i) = (U s) i := by
  apply Units.ext
  apply (formalEquiv c F).injective
  rw [periodUnits_val, periodUnits_val, slots_val]

/-- The coordinate labels in the completed generating list. -/
def frameSlots (i : Fin F.d) : Fin s.val.card :=
  s.val.equivFin ⟨_, s.property (VerySmallFrame.unitImage_mem
    (integralInput (.period c) E) (F.coord_mem i).choose_spec.1)⟩

theorem periodUnits_frame (i : Fin F.d) : (U s) (frameSlots c F s i) = frameUnits c F i := by
  apply Units.ext
  apply (formalEquiv c F).injective
  rw [periodUnits_val, frameSlots, Equiv.symm_apply_apply, frameUnits_val, formalEquiv_functions]
  exact congrArg (integralInput (.period c) E) (F.coord_mem i).choose_spec.2

theorem slots_frame (h : s ≤ t) :
    slots (s := s.val) (t := t.val) h ∘ frameSlots c F s = frameSlots c F t := by
  funext i
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  rw [Function.comp_apply, slots_val, frameSlots, frameSlots, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- The map of towers for inclusion of two generating sets. -/
def enlarge (h : s ≤ t) : TowerMap c b (U s) (U t) :=
  reindex c b (U s) (U t) _ (periodUnits_slots c F s t h)

theorem enlarge_action (h : s ≤ t) (g : gamma q t.val.card O) (x : Completed c b (U s)) :
    completedAction c b (U t) g ((enlarge c F s t h).completed x) =
      (enlarge c F s t h).completed (completedAction c b (U s)
        (project c (slots (s := s.val) (t := t.val) h) g) x) :=
  completedAction_reindex c b (U s) (U t) _ (periodUnits_slots c F s t h) g x

theorem enlarge_id : enlarge c F s s le_rfl = TowerMap.identity c b (U s) := by
  apply TowerMap.ext_roots
  intro n i
  rw [enlarge, reindex_root, TowerMap.identity_apply, slots_id, id_eq]

theorem enlarge_comp (h : s ≤ t) (l : t ≤ v) :
    (enlarge c F t v l).comp (enlarge c F s t h) = enlarge c F s v (h.trans l) := by
  apply TowerMap.ext_roots
  intro n i
  unfold enlarge
  rw [TowerMap.comp_apply, reindex_root, reindex_root, reindex_root]
  exact congrArg (unitRoot c b (U v) n) (congrFun (slots_comp (s := s.val) (t := t.val)
    (v := v.val) h l) i)

/-- Paper: BS Theorem 17.2, p. 118, and BMS Theorem 14.1, p. 119.
The comparison to the completed closure for the generating set s. -/
def periodComparison : B →+* Completed c b (U s) :=
  comparison c F (U s) _ (periodUnits_frame c F s)

theorem periodComparison_apply (x : B) :
    periodComparison c F s x = comparison c F (U s) _ (periodUnits_frame c F s) x := by rfl

theorem periodComparison_action (g : gamma q t.val.card O) (x : B) :
    completedAction c b (U t) g (periodComparison c F t x) =
      periodComparison c F t (onLimit c F.d F.torus (project c (frameSlots c F t) g) x) :=
  comparison_action c F (U t) _ (periodUnits_frame c F t) g x

theorem periodComparison_enlarge (h : s ≤ t) (x : B) :
    (enlarge c F s t h).completed (periodComparison c F s x) = periodComparison c F t x := by
  have e := comparison_reindex c F (U s) _ (periodUnits_frame c F s)
    (U t) _ (periodUnits_slots c F s t h) x
  refine e.trans ?_
  unfold periodComparison
  congr 2
  exact slots_frame c F s t h

/-- The only input to perfectoidness for the enlarged generating set. -/
theorem period_perfectoid_iff :
    IsIntegralPerfectoid q (Completed c b (U s)) ↔ ClosureFrobenius c b (U s) :=
  perfectoid_iff c b (U s)

/-- The level-zero identification is the ground equivalence. -/
theorem formalEquiv_eq : formalEquiv c F = groundEquiv c F.d F.torus := by rfl

/-- The map on the enlarged tower is the map induced by its slots. -/
theorem enlarge_eq (h : s ≤ t) :
    enlarge c F s t h = reindex c b (U s) (U t) _ (periodUnits_slots c F s t h) := by rfl

end Period

end Masullo.Foundations.PrismaticSite.EnlargedKummer
