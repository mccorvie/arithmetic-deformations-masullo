module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Data.Finsupp.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! Complete III.4.4.1.1, p. 338, referring to (III.4.2.2.2), p. 313.
Integral cut calculation. We eliminate cuts in order of the largest coordinate
in the first block. On a block of weight greater than one we cut off one copy
of this coordinate. On a singleton block we proceed to the tail of the word. -/

noncomputable section
namespace Masullo.ADIII.HTCuts

variable {l n : ℕ} {B : Type} [AddCommGroup B]

/-- A nonconstant divided monomial on one edge. -/
public def Letter (l : ℕ) := {x : Fin l →₀ ℕ // x ≠ 0}

/-- Exponents of a block. -/
public def exps (x : Letter l) : Fin l →₀ ℕ := x.val

/-- The linear monomial in one direction. -/
public def atom (i : Fin l) : Letter l :=
  ⟨Finsupp.single i 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩

/-- Merge consecutive blocks. -/
public def join (x y : Letter l) : Letter l :=
  ⟨x.val + y.val, fun h => x.property (add_eq_zero_iff_of_nonneg
    zero_le zero_le |>.mp h).1⟩

public theorem exps_ne (x : Letter l) : exps x ≠ 0 := x.property

public theorem exists_letter (z : Fin l →₀ ℕ) (hz : z ≠ 0) : ∃ x, exps x = z := ⟨⟨z,hz⟩,by rfl⟩

public theorem exps_atom (i : Fin l) : exps (atom i) = Finsupp.single i 1 := by rfl

public theorem exps_join (x y : Letter l) : exps (join x y) = exps x + exps y := by rfl

public theorem exps_injective : Function.Injective (exps (l := l)) :=
  fun _ _ h => Subtype.ext h

public theorem atom_injective : Function.Injective (atom (l := l)) :=
  fun _ _ h => Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (congrArg exps h)

private def top (x : Letter l) := (exps x).support.max'
  (Finsupp.support_nonempty_iff.mpr (exps_ne x))

private theorem top_atom (i : Fin l) : top (atom i) = i := by
  simp [top, exps_atom]

private theorem top_join (x y : Letter l) : top (join x y) = max (top x) (top y) := by
  have h : (exps (join x y)).support = (exps x).support ∪ (exps y).support := by
    ext i
    simp [exps_join, Finsupp.mem_support_iff]
    tauto
  unfold top
  simp only [h, Finset.max'_union (Finsupp.support_nonempty_iff.mpr (exps_ne x))
    (Finsupp.support_nonempty_iff.mpr (exps_ne y))]

private theorem join_ne (x y : Letter l) (i : Fin l) : join x y ≠ atom i := by
  intro h
  have eq := congrArg exps h
  rw [exps_join, exps_atom] at eq
  have hz (j : Fin l) (hj : j ≠ i) : exps x j = 0 ∧ exps y j = 0 := by
    have := DFunLike.congr_fun eq j
    simpa [Finsupp.single_eq_of_ne hj] using this
  have he := DFunLike.congr_fun eq i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at he
  rcases (show exps x i = 0 ∨ exps y i = 0 by omega) with h|h
  · exact exps_ne x (Finsupp.ext fun j => if hj : j = i then hj.symm ▸ h else (hz j hj).1)
  · exact exps_ne y (Finsupp.ext fun j => if hj : j = i then hj.symm ▸ h else (hz j hj).2)

private theorem split_top (x : Letter l) (i : Fin l) (h : top x = i) (hx : x ≠ atom i) :
    ∃ y, top y ≤ i ∧ join (atom i) y = x := by
  subst i
  have hp : 1 ≤ exps x (top x) :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
  obtain ⟨z,hz⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hp)
  have hn : z ≠ 0 := fun e => hx (exps_injective (by rw [hz, e, add_zero, exps_atom]))
  let y : Letter l := ⟨z,hn⟩
  have hy : join (atom (top x)) y = x := exps_injective hz.symm
  exact ⟨y, by simpa only [top_join, top_atom, max_eq_left_iff] using congrArg top hy, hy⟩

local notation "W" k => Fin (k) → Letter l
local notation "F" k => (Fin (k) → Letter l) → B

private def slice (f : F (n+1)) (x : Letter l) : F n := fun w => f (Fin.cons x w)

private def push (x : Letter l) (f : F (n+1)) : F (n+1) :=
  fun w => f (Fin.cons (join x (w 0)) (Fin.tail w))

/-- Coefficients of minus the normalized cochain differential. The first
internal coface has sign minus in the cochain differential. -/
public def cut : {n : ℕ} → (F n) → F (n+1)
  | 0, _ => 0
  | _+1, f => fun w => push (w 0) f (Fin.tail w) - cut (slice f (w 0)) (Fin.tail w)

public theorem cut_zero_degree (f : F 0) : cut f = 0 := by rfl

public theorem cut_cons (f : F (n+1)) (x y : Letter l) (w : W n) :
    cut f (Fin.cons x (Fin.cons y w)) =
      f (Fin.cons (join x y) w) - cut (fun v => f (Fin.cons x v)) (Fin.cons y w) := by
  simp only [cut, push, Fin.cons_zero, Fin.tail_cons]
  rfl

private theorem slice_cut (f : F (n+1)) (x : Letter l) :
    slice (cut f) x = push x f - cut (slice f x) := by
  funext w
  simp only [slice, cut, Fin.cons_zero, Fin.tail_cons, Pi.sub_apply]

private theorem slice_push (f : F (n+1)) (x y : Letter l) :
    slice (push x f) y = slice f (join x y) := by
  funext w
  simp only [slice, push, Fin.cons_zero, Fin.tail_cons]

private theorem cut_sub (f g : F n) : cut (f - g) = cut f - cut g := by
  induction n with
  | zero => exact (sub_zero _).symm
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      change slice (cut _) x w = slice (cut f) x w - slice (cut g) x w
      rw [slice_cut, slice_cut, slice_cut, show slice (f-g) x = slice f x - slice g x from rfl,
        ih, show push x (f-g) = push x f - push x g from rfl]
      simp only [Pi.sub_apply]
      abel

private theorem cut_zero : cut (0 : F n) = 0 := by
  simpa only [sub_self] using cut_sub (0 : F n) 0

private theorem cut_push (x : Letter l) (f : F (n+1)) : cut (push x f) = push x (cut f) := by
  funext w
  induction w using Fin.consCases with
  | cons y w =>
    change slice (cut _) y w = slice (push x (cut f)) y w
    rw [slice_cut, slice_push, slice_push, slice_cut]
    have : push y (push x f) = push (join x y) f := by
      funext v
      simp only [push, Fin.cons_zero, Fin.tail_cons]
      rw [show join x (join y (v 0)) = join (join x y) (v 0) from
        exps_injective (add_assoc _ _ _).symm]
    rw [this]

private theorem cut_cut (f : F n) : cut (cut f) = 0 := by
  induction n with
  | zero => exact cut_zero
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      change slice (cut (cut f)) x w = 0
      rw [slice_cut, slice_cut, cut_sub, cut_push, ih, sub_zero, sub_self]
      rfl

/-- A word of distinct linear factors in increasing order. -/
public def ordered (w : W n) : Prop := ∃ I : Fin n ↪o Fin l, w = atom ∘ I

public theorem ordered_iff (w : W n) : ordered w ↔ ∃ I : Fin n ↪o Fin l, w = atom ∘ I := by rfl

private theorem ordered_cons {x : Letter l} {w : W n} :
    ordered (Fin.cons x w) ↔
      (∃ i, x = atom i ∧ ∀ j, i < top (w j)) ∧ ordered w := by
  constructor
  · rintro ⟨I,h⟩
    have hx : x = atom (I 0) := by simpa using congrFun h 0
    have hw (j : Fin n) : w j = atom (I j.succ) := by simpa using congrFun h j.succ
    exact ⟨⟨_,hx,fun j => by rw [hw, top_atom]; exact I.strictMono (Fin.succ_pos j)⟩,
      ⟨(Fin.succOrderEmb n).trans I, funext hw⟩⟩
  · rintro ⟨⟨i,rfl,hi⟩, I,rfl⟩
    have hs : StrictMono (Fin.cons i (⇑I)) := Fin.strictMono_cons.mpr
      ⟨fun j => by simpa only [Function.comp_apply, top_atom] using hi j, I.strictMono⟩
    refine ⟨OrderEmbedding.ofStrictMono _ hs, ?_⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      simp only [Function.comp_apply, OrderEmbedding.coe_ofStrictMono, Fin.cons_zero, Fin.cons_succ]

/-- For blocks whose largest index is at least `r`, only strictly increasing
words of singletons can contribute. Lower values of `r` impose more conditions. -/
private def Normal (r : ℕ) (f : F (n+1)) : Prop :=
  ∀ (x : Letter l), r ≤ (top x).val → ∀ w, slice f x w ≠ 0 → ordered (Fin.cons x w)

private theorem normal_push {r : ℕ} {f : F (n+1)} (hf : Normal r f)
    (x : Letter l) (hx : r ≤ (top x).val) : push x f = 0 := by
  funext w
  by_contra hn
  have h := hf (join x (w 0)) (by rw [top_join]; exact hx.trans (Fin.le_def.mp (le_max_left ..)))
    (Fin.tail w) hn
  obtain ⟨i,hi,_⟩ := (ordered_cons.mp h).1
  exact join_ne _ _ _ hi

private theorem ordered_closed {f : F n} (hf : ∀ w, f w ≠ 0 → ordered w) : cut f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      have h : Normal 0 f := fun x _ w hn => hf _ hn
      change slice (cut f) x w = 0
      rw [slice_cut, normal_push h x (Nat.zero_le _), ih (f := slice f x)
        (fun w hn => (ordered_cons.mp (hf _ hn)).2), sub_zero]
      rfl

private theorem normal_cut {r : ℕ} {f : F (n+1)} (hf : Normal r f)
    (x : Letter l) (hx : r ≤ (top x).val) : slice (cut f) x = 0 := by
  rw [slice_cut, normal_push hf x hx, ordered_closed (f := slice f x)
    (fun w hn => (ordered_cons.mp (hf x hx _ hn)).2), sub_zero]

private theorem atom_normal {i : Fin l} {f : F (n+1)}
    (_h : Normal (i.val+1) f) (hd : Normal i.val (cut f)) :
    Normal (i.val+1) (slice (cut f) (atom i)) := by
  intro y hy w hn
  have ho := hd (atom i) (by rw [top_atom]) (Fin.cons y w) hn
  exact (ordered_cons.mp ho).2

private theorem tail_normal {i : Fin l} {f : F (n+2)}
    (h : Normal (i.val+1) f) (hd : Normal i.val (cut f)) :
    Normal (i.val+1) (cut (slice f (atom i))) := by
  intro y hy w hn
  have he : slice f (join (atom i) y) w = 0 := by
    by_contra hne
    have ho := h _ (by rw [top_join]; exact hy.trans (Fin.le_def.mp (le_max_right ..))) w hne
    obtain ⟨j,hj,_⟩ := (ordered_cons.mp ho).1
    exact join_ne _ _ _ hj
  apply atom_normal h hd y hy w
  rw [slice_cut, show slice (push (atom i) f - cut (slice f (atom i))) y =
    slice (push (atom i) f) y - slice (cut (slice f (atom i))) y from rfl, slice_push,
    Pi.sub_apply, he, zero_sub]
  exact neg_ne_zero.mpr hn

open Classical in
/-- Correct the tail at the singleton `i` using `g`. For every longer first
block with largest index `i`, remove one copy of `i` and use the remaining
block to read the coefficient from the corrected tail `p`. -/
private def correct (i : Fin l) (p : F (n+1)) (g : F n) : F (n+1) := fun w =>
  if w 0 = atom i then -g (Fin.tail w)
  else if h : ∃ y, top y ≤ i ∧ join (atom i) y = w 0 then
    slice p h.choose (Fin.tail w) else 0

private theorem correct_atom (i : Fin l) (p : F (n+1)) (g : F n) :
    slice (correct i p g) (atom i) = -g := by
  funext w
  simp [slice, correct]

private theorem correct_high (i : Fin l) (p : F (n+1)) (g : F n)
    (x : Letter l) (hx : i < top x) : slice (correct i p g) x = 0 := by
  have hn : x ≠ atom i := by rintro rfl; simp [top_atom] at hx
  have he : ¬ ∃ y, top y ≤ i ∧ join (atom i) y = x := by
    rintro ⟨y,hy,rfl⟩
    rw [top_join, top_atom, max_eq_left hy] at hx
    exact lt_irrefl _ hx
  funext w
  simp [slice, correct, hn, he]

private theorem correct_join (i : Fin l) (p : F (n+1)) (g : F n)
    (x : Letter l) (hx : top x ≤ i) :
    slice (correct i p g) (join (atom i) x) = slice p x := by
  have h : ∃ y, top y ≤ i ∧ join (atom i) y = join (atom i) x := ⟨x,hx,rfl⟩
  have he : h.choose = x := exps_injective (add_left_cancel
    (show exps (atom i) + exps h.choose = exps (atom i) + exps x from congrArg exps h.choose_spec.2))
  funext w
  simp [correct, join_ne, h, he, slice]

private theorem correct_fixed (i : Fin l) (p : F (n+1)) (g : F n)
    (x : Letter l) (hx : i < top x) : slice (cut (correct i p g)) x = 0 := by
  have he : push x (correct i p g) = 0 := by
    funext w
    exact congrFun (correct_high i p g (join x (w 0))
      (by rw [top_join]; exact hx.trans_le (le_max_left ..))) (Fin.tail w)
  rw [slice_cut, he, correct_high i p g x hx, cut_zero, sub_zero]

private theorem correct_value (i : Fin l) (f : F (n+2)) (g : F n)
    (x : Letter l) (w : W n) :
    let p := slice f (atom i) - cut g
    slice (f - cut (correct i p g)) (atom i) (Fin.cons x w) =
      slice p x w - slice (correct i p g) (join (atom i) x) w := by
  intro p
  let a := correct i p g
  have he : cut (-g) = -cut g := by
    simpa only [zero_sub, cut_zero] using cut_sub (0 : F n) g
  change slice f (atom i) _ - slice (cut a) (atom i) _ = _
  rw [slice_cut, correct_atom, he, Pi.sub_apply, Pi.neg_apply]
  have hp : push (atom i) a (Fin.cons x w) = slice a (join (atom i) x) w :=
    congrFun (slice_push a (atom i) x) w
  rw [hp]
  change _ = (slice f (atom i) (Fin.cons x w) - cut g (Fin.cons x w)) - slice a _ _
  abel

private theorem cut_ordered_low {i : Fin l} {f : F (n+1)} (hd : Normal i.val (cut f))
    (x : Letter l) (hx : top x ≤ i) (w : W n) :
    slice (cut f) (atom i) (Fin.cons x w) = 0 := by
  by_contra hn
  obtain ⟨j,hj,hl⟩ := (ordered_cons.mp (hd (atom i) (by rw [top_atom]) _ hn)).1
  have := hl 0
  rw [Fin.cons_zero, ← atom_injective hj] at this
  exact hx.not_gt this

private theorem next_normal {i : Fin l} {f : F (n+1)} (h : Normal (i.val+1) f)
    (hd : Normal i.val (cut f))
    (ha : ∀ w, slice f (atom i) w ≠ 0 → ordered (Fin.cons (atom i) w)) :
    Normal i.val f := by
  have he : cut (slice f (atom i)) = 0 :=
    ordered_closed (fun w hn => (ordered_cons.mp (ha w hn)).2)
  intro x hx w hn
  rcases hx.eq_or_lt with hx|hx
  · by_cases e : x = atom i
    · exact e ▸ ha w (e ▸ hn)
    obtain ⟨y,hy,rfl⟩ := split_top x i (Fin.ext hx.symm) e
    have hz := cut_ordered_low hd y hy w
    rw [slice_cut, he, sub_zero] at hz
    exact (hn ((congrFun (slice_push f (atom i) y) w).symm.trans hz)).elim
  · exact h x hx w hn

private theorem correction_normal {i : Fin l} {f : F (n+2)} (hf : Normal (i.val+1) f)
    (hd : Normal i.val (cut f)) {g : F n}
    (hg : Normal (i.val+1) (slice f (atom i) - cut g)) :
    Normal i.val (f - cut (correct i (slice f (atom i) - cut g) g)) := by
  let p := slice f (atom i) - cut g
  let a := correct i p g
  apply next_normal
  · intro x hx w hn
    apply hf x hx w
    change slice f x w - slice (cut a) x w ≠ 0 at hn
    rwa [correct_fixed i p g x hx, Pi.zero_apply, sub_zero] at hn
  · rw [cut_sub, cut_cut, sub_zero]
    exact hd
  intro v hn
  induction v using Fin.consCases with
  | cons x w =>
    rw [correct_value] at hn
    rcases le_or_gt (top x) i with hx | hx
    · rw [correct_join i p g x hx, sub_self] at hn
      contradiction
    have hix : i < top (join (atom i) x) := by
      rw [top_join]; exact hx.trans_le (le_max_right ..)
    rw [correct_high i p g _ hix, Pi.zero_apply, sub_zero] at hn
    have ho := hg x hx w hn
    refine ordered_cons.mpr ⟨⟨i,rfl,?_⟩,ho⟩
    obtain ⟨j,hj,hl⟩ := (ordered_cons.mp ho).1
    rw [hj, top_atom] at hx
    intro k
    refine Fin.cases ?_ (fun m => ?_) k
    · rwa [Fin.cons_zero, hj, top_atom]
    · rw [Fin.cons_succ]
      exact hx.trans (hl m)

/-- Descend in the largest index of the first block. The inductive call
on the shorter tail only has to normalize indices strictly above that index.
Allow all coefficient functions here and restore finite support by weight later. -/
private theorem reduce {n : ℕ} (r : ℕ) (f : F (n+1)) (hd : Normal r (cut f)) :
    ∃ g : F n, Normal r (f - cut g) := by
  induction n generalizing r with
  | zero =>
    refine ⟨0, ?_⟩
    rw [cut_zero, sub_zero]
    intro x hx w hn
    by_cases e : x = atom (top x)
    · exact ordered_cons.mpr ⟨⟨_,e,fun j => Fin.elim0 j⟩,
        ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => Fin.elim0 i), Subsingleton.elim ..⟩⟩
    obtain ⟨y,hy,he⟩ := split_top x _ rfl e
    have hz := cut_ordered_low (i := top x) (f := f)
      (fun z h => hd z (hx.trans h)) y hy w
    rw [slice_cut, cut_zero_degree, sub_zero] at hz
    exact (hn (by rw [← he, ← slice_push]; exact hz)).elim
  | succ n ih =>
    by_cases hr : l ≤ r
    · exact ⟨0, fun x hx => False.elim ((top x).isLt.not_ge (hr.trans hx))⟩
    have aux (k : ℕ) (hk : k ≤ l) (h : Normal k (cut f)) : ∃ g : F (n+1), Normal k (f - cut g) := by
      induction hk using Nat.decreasingInduction with
      | self => exact ⟨0, fun x hx => False.elim ((top x).isLt.not_ge hx)⟩
      | of_succ k hk step =>
        let i : Fin l := ⟨k,hk⟩
        obtain ⟨a,ha⟩ := step (fun x hx => h x (Nat.le_of_succ_le hx))
        have hd' : Normal i.val (cut (f - cut a)) := by
          rw [cut_sub, cut_cut, sub_zero]
          exact h
        obtain ⟨g,hg⟩ := ih _ _ (tail_normal (i := i) ha hd')
        let b := correct i (slice (f - cut a) (atom i) - cut g) g
        refine ⟨a - -b, ?_⟩
        have hn : cut (-b) = -cut b := by
          simpa only [zero_sub, cut_zero] using cut_sub (0 : F (n+1)) b
        rw [cut_sub, hn, sub_neg_eq_add, ← sub_sub]
        exact correction_normal ha hd' hg
    exact aux r (le_of_not_ge hr) hd

private theorem all_normal {f : F (n+1)} (h : ∀ w, f w ≠ 0 → ordered w) : Normal 0 f :=
  fun _ _ _ hn => h _ hn

/-- An ordered linear combination in the image of the cut differential is zero. -/
public theorem boundary_zero (g : F n) (h : ∀ w, cut g w ≠ 0 → ordered w) : cut g = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨a,ha⟩ := reduce 0 g (all_normal h)
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      have hz := normal_cut ha x (Nat.zero_le _)
      rw [cut_sub, cut_cut, sub_zero] at hz
      exact congrFun hz w

private def weight (w : W n) := ∑ j, exps (w j)

private theorem cut_weight (f : F n) (d : (Fin l →₀ ℕ) → Prop) [DecidablePred d] :
    cut (fun w => if d (weight w) then f w else 0) =
      fun w => if d (weight w) then cut f w else 0 := by
  induction n generalizing d with
  | zero => simp only [cut_zero_degree, Pi.zero_apply, ite_self]; rfl
  | succ n ih =>
    funext w
    induction w using Fin.consCases with
    | cons x w =>
      induction w using Fin.consCases with
      | cons y w =>
        rw [cut_cons, cut_cons f]
        have he : ∀ v : W n, weight (Fin.cons x v) = exps x + weight v := by
          intro v
          simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp only [he]
        rw [ih (fun v => f (Fin.cons x v)) (fun z => d (exps x + z))]
        have hw : weight (Fin.cons (join x y) w) = weight (Fin.cons x (Fin.cons y w)) := by
          simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, exps_join, add_assoc]
        have hw' : exps x + weight (Fin.cons y w) = weight (Fin.cons x (Fin.cons y w)) := by
          simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp only [hw, hw']
        split <;> simp only [sub_zero]

/-- In positive length a finitely supported cocycle is cohomologous to
an ordered sum. Truncate the primitive in total multidegree so it also
has finite support, even over a ring with torsion. -/
public theorem cycle_reduce (f : (W (n+1)) →₀ B) (hf : cut f = 0) :
    ∃ g : (W n) →₀ B, ∀ w, f w - cut g w ≠ 0 → ordered w := by
  classical
  have hn : Normal 0 (cut f) := by
    rw [hf]
    exact fun _ _ _ h => (h rfl).elim
  obtain ⟨a,ha⟩ := reduce 0 f hn
  let m := ∑ w ∈ f.support, weight w
  let d := fun z : Fin l →₀ ℕ => z ≤ m
  let g : F n := fun w => if d (weight w) then a w else 0
  have hfin : (Function.support g).Finite := by
    refine Set.Finite.of_injOn (f := fun w j => exps (w j)) ?_ ?_
      (Set.Finite.pi' (fun _ => Set.finite_Iic m))
    · intro w hw j
      have he : weight w ≤ m := by
        by_contra h
        exact hw (by simp [g, d, h])
      exact (Finset.single_le_sum (f := fun k => exps (w k))
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans he
    · exact fun _ _ _ _ h => funext fun i => exps_injective (congrFun h i)
  refine ⟨Finsupp.ofSupportFinite g hfin, fun w hw => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, cut_weight a d] at hw
  by_cases he : d (weight w)
  · simp only [he, ↓reduceIte] at hw
    induction w using Fin.consCases with
    | cons x w => exact ha x (Nat.zero_le _) w hw
  · simp only [he, ↓reduceIte, sub_zero] at hw
    exact (he (Finset.single_le_sum (f := weight) (fun _ _ => zero_le)
      (Finsupp.mem_support_iff.mpr hw))).elim

end Masullo.ADIII.HTCuts
