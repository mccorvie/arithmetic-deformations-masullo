module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_DigitOperators
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Contraction_Imports

/-! Complete Theorem III.4.5.2.1, p. 346. The anticommutator for a fixed
initial pair. All identities are first checked on unrestricted coefficients.
At a fixed monomial only a finite set of terms of the differential acts. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

section Contraction

variable {V A B : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
  [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Ext" => Finset Idx
local notation "Mult" => (Idx →₀ ℕ)
local notation "Mon" => (Ext × Mult)
local notation "Op" => Module.End V (Mon → A)

private def toggle (i : Idx) (E : Ext) := if i ∈ E then E.erase i else insert i E

private theorem toggle_other {i j : Idx} (h : i ≠ j) (E : Ext) :
    i ∈ toggle j E ↔ i ∈ E := by
  rw [toggle]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_erase, h, ne_eq, not_false_eq_true,
    true_and, false_or]

private theorem toggle_self (i : Idx) (E : Ext) :
    i ∈ toggle i E ↔ i ∉ E := by
  rw [toggle]
  split_ifs <;> simp_all only [Finset.notMem_erase, Finset.mem_insert_self, not_true_eq_false,
    not_false_eq_true]

private theorem toggle_twice (i : Idx) (E : Ext) : toggle i (toggle i E) = E := by
  by_cases h : i ∈ E
  · rw [show toggle i E = E.erase i from ite_eq_left h, toggle, ite_eq_right (Finset.notMem_erase _ _),
      Finset.insert_erase h]
  · rw [show toggle i E = insert i E from ite_eq_right h, toggle, ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert h]

private theorem toggle_comm {i j : Idx} (h : i ≠ j) (E : Ext) :
    toggle i (toggle j E) = toggle j (toggle i E) := by
  ext k
  by_cases hi : k = i
  · subst k
    rw [toggle_self, toggle_other h, toggle_other h, toggle_self]
  by_cases hj : k = j
  · subst k
    rw [toggle_other hi, toggle_self, toggle_self, toggle_other hi]
  rw [toggle_other hi, toggle_other hj, toggle_other hj, toggle_other hi]

private theorem sign_toggle (i j : Idx) (E : Ext) :
    tateSign (toggle i E) j =
      if i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2 then -tateSign E j else tateSign E j := by
  have hin (F : Ext) (h : i ∉ F) : tateSign (insert i F) j =
      if i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2 then -tateSign F j else tateSign F j := by
    rw [tateSign, tateSign, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun hh => h (Finset.mem_filter.mp hh).1),
        pow_succ, mul_neg_one]
    · rfl
  rw [toggle]
  split_ifs with hi h h'
  · have he := hin _ (Finset.notMem_erase i E)
    rw [Finset.insert_erase hi, ite_eq_left h] at he
    rw [he, neg_neg]
  · have he := hin _ (Finset.notMem_erase i E)
    rwa [Finset.insert_erase hi, ite_eq_right h, eq_comm] at he
  · rw [hin _ hi, ite_eq_left h']
  · rw [hin _ hi, ite_eq_right h']

private theorem sign_anti {i j : Idx} (h : i ≠ j) (E : Ext) :
    tateSign E i * tateSign (toggle i E) j = -(tateSign E j * tateSign (toggle j E) i) := by
  have h' : (i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2) ↔ ¬(j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2) := by
    have hn : i.1 = j.1 → i.2 ≠ j.2 := fun hi hj => h (Prod.ext hi hj)
    omega
  rw [sign_toggle, sign_toggle]
  split_ifs with ha hb hc
  · exact (h'.mp ha hb).elim
  · rw [mul_neg, mul_comm]
  · rw [mul_neg, neg_neg, mul_comm]
  · exact (ha (h'.mpr hc)).elim

private def extOp (c : Bool) (i : Idx) (G : Module.End V A) : Op where
  toFun f b := if decide (i ∈ b.1) = c then
    tateSign b.1 i • G (f (toggle i b.1,b.2)) else 0
  map_add' f g := by
    funext b
    simp only [Pi.add_apply, map_add, smul_add]
    split_ifs <;> simp only [add_zero]
  map_smul' a f := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    split_ifs
    · exact smul_comm _ _ _
    · exact (smul_zero _).symm

private theorem ext_apply (c : Bool) (i : Idx) (G : Module.End V A) (f : Mon → A) (b : Mon) :
    extOp c i G f b = if decide (i ∈ b.1) = c then
      tateSign b.1 i • G (f (toggle i b.1,b.2)) else 0 := rfl

private theorem ext_anti (c d : Bool) {i j : Idx} (h : i ≠ j) {G H : Module.End V A}
    (hc : Commute G H) :
    extOp c i G * extOp d j H = -(extOp d j H * extOp c i G) := by
  refine LinearMap.ext fun f => funext fun b => ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, Pi.neg_apply, ext_apply,
    toggle_other h, toggle_other (Ne.symm h)]
  split_ifs <;> try simp only [map_zero, smul_zero, neg_zero]
  rw [map_zsmul, map_zsmul, smul_smul, smul_smul, sign_anti h, neg_smul, toggle_comm h,
    ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]

private theorem ext_square (c : Bool) (i : Idx) (G H : Module.End V A) :
    extOp c i G * extOp c i H = 0 := by
  refine LinearMap.ext fun f => funext fun b => ?_
  cases c <;> by_cases h : i ∈ b.1 <;>
    simp only [mul_apply_eq_comp, ext_apply, toggle_self, h, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      map_zero, smul_zero, LinearMap.zero_apply, Pi.zero_apply]

private theorem ext_pair (c : Bool) (i : Idx) (G H : Module.End V A) (f : Mon → A) (b : Mon) :
    (extOp c i G * extOp (!c) i H) f b = if decide (i ∈ b.1) = c then (G*H) (f b) else 0 := by
  have hs : tateSign b.1 i * tateSign b.1 i = 1 := by
    rw [tateSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [mul_apply_eq_comp, ext_apply, toggle_self, decide_not,
    toggle_twice, sign_toggle, lt_self_iff_false, and_false, or_self, ite_false]
  split_ifs with h h'
  · rw [map_zsmul, smul_smul, hs, one_smul]
  · exact (h' (congrArg Bool.not h)).elim
  · rfl

private def up (i : Idx) : Op where
  toFun f b := if b.2 i = 0 then 0 else f (b.1,b.2 - Finsupp.single i 1)
  map_add' f g := by funext b; simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
  map_smul' a f := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp only [smul_zero]

private def down (i : Idx) : Op where
  toFun f b := f (b.1,b.2 + Finsupp.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem up_apply (i : Idx) (f : Mon → A) (b : Mon) :
    up (V := V) i f b = if b.2 i = 0 then 0 else f (b.1,b.2 - Finsupp.single i 1) := rfl

private theorem down_apply (i : Idx) (f : Mon → A) (b : Mon) :
    down (V := V) i f b = f (b.1,b.2 + Finsupp.single i 1) := rfl

private theorem up_down (i : Idx) (f : Mon → A) (b : Mon) :
    (up i * down i : Op) f b = if b.2 i = 0 then 0 else f b := by
  rw [mul_apply_eq_comp, up_apply, down_apply]
  split_ifs with h
  · rfl
  have he : b.2 - Finsupp.single i 1 + Finsupp.single i 1 = b.2 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst j
      omega
    · omega
  rw [he]

private theorem down_up (i : Idx) : (down i * up i : Op) = 1 := by
  refine LinearMap.ext fun f => funext fun b => ?_
  rw [mul_apply_eq_comp, down_apply, up_apply]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.succ_ne_zero, ite_false,
    add_tsub_cancel_right, one_apply_eq_self]

private theorem up_down_ne {i j : Idx} (h : i ≠ j) :
    Commute (up i : Op) (down j) := by
  refine LinearMap.ext fun f => funext fun b => ?_
  have he : b.2 + Finsupp.single j 1 - Finsupp.single i 1 =
      b.2 - Finsupp.single i 1 + Finsupp.single j 1 := by
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> first | omega | grind
  simp only [mul_apply_eq_comp, up_apply, down_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne h, Nat.add_zero, he]

private theorem up_comm (i j : Idx) (c : Bool) (G : Module.End V A) :
    Commute (up i) (extOp c j G) := by
  refine LinearMap.ext fun f => funext fun b => ?_
  simp only [mul_apply_eq_comp, up_apply, ext_apply]
  split_ifs <;> simp only [map_zero, smul_zero]

private theorem down_comm (i j : Idx) (c : Bool) (G : Module.End V A) :
    Commute (down i) (extOp c j G) := rfl

private def localD (p : ℕ) (lam : ℕ → V) (X : Idx → Module.End V A) (j : Idx) : Op :=
  extOp true j (X j) + up j * extOp false j (X j ^ (p-1)) -
    lam j.2 • (up j * extOp false (tateNext j) 1)

private def localH (i : Idx) (U W : Module.End V A) : Op :=
  extOp false i U + down i * extOp true i W

private theorem anti_up {i : Idx} {F G : Op}
    (h : F * G = -(G * F)) (hc : Commute (up i) G) :
    (up i * F) * G = -(G * (up i * F)) := by
  rw [mul_assoc, h, mul_neg, ← mul_assoc, hc.eq, mul_assoc]

private theorem anti_down {i : Idx} {F G : Op}
    (h : F * G = -(G * F)) (hc : Commute F (down i)) :
    F * (down i * G) = -(down i * G * F) := by
  rw [← mul_assoc, hc.eq, mul_assoc, h, mul_neg, mul_assoc]

private theorem anti_add {F G H : Op} (h : F * H = -(H * F)) (h' : G * H = -(H * G)) :
    (F + G) * H = -(H * (F + G)) := by rw [add_mul, mul_add, h, h', neg_add]

private theorem anti_initial (i : Idx) (U W : Module.End V A) {j : Idx} (c : Bool)
    (hne : j ≠ i) {G : Module.End V A} (hu : Commute U G) (hw : Commute W G) :
    extOp c j G * localH i U W = -(localH i U W * extOp c j G) := by
  rw [localH, mul_add, add_mul, neg_add]
  exact congrArg₂ (· + ·) (ext_anti _ _ hne hu.symm)
    (anti_down (ext_anti _ _ hne hw.symm) (down_comm _ _ _ _).symm)

private theorem anti_other (p : ℕ) (lam : ℕ → V) (X : Idx → Module.End V A)
    (i : Fin l) (U W : Module.End V A) (j : Idx) (hne : j ≠ (i,0))
    (hu : Commute U (X j)) (hw : Commute W (X j)) :
    localD p lam X j * localH (i,0) U W = -(localH (i,0) U W * localD p lam X j) := by
  have hc : Commute (up j) (localH (i,0) U W) :=
    (up_comm _ _ _ _).add_right ((up_down_ne hne).mul_right (up_comm _ _ _ _))
  have hn : tateNext j ≠ (i,0) := fun e => Nat.succ_ne_zero j.2 (congrArg Prod.snd e)
  have he := anti_add (anti_initial _ _ _ true hne hu hw)
    (anti_up (anti_initial _ _ _ false hne (hu.pow_right (p-1)) (hw.pow_right (p-1))) hc)
  have hb := anti_up (anti_initial _ _ _ false hn (Commute.one_right U) (Commute.one_right W)) hc
  rw [localD, sub_mul, mul_sub, he, smul_mul_assoc, mul_smul_comm, hb, smul_neg, neg_sub, sub_neg_eq_add,
    add_comm, sub_eq_add_neg]

private theorem both_poly (i : Idx) (G W : Op) (hd : Commute (down i) G) (hu : Commute (up i) W) :
    (up i * G) * (down i * W) + (down i * W) * (up i * G) =
      up i * down i * (G * W) + W * G := by
  rw [mul_assoc, ← mul_assoc G, ← hd.eq, mul_assoc (down i), ← mul_assoc,
    mul_assoc (down i) W, ← mul_assoc W, ← hu.eq, mul_assoc (up i), ← mul_assoc (down i),
    mul_assoc (up i) W G, ← mul_assoc (down i) (up i), down_up, one_mul]

private theorem expand_local (i : Idx) (G L U W : Module.End V A) (a : V) :
    let J := extOp true i G
    let C := extOp false i L
    let K := extOp false (tateNext i) (1 : Module.End V A)
    let H := extOp false i U
    let N := extOp true i W
    let F := J + up i * C - a • (up i * K)
    F * localH i U W + localH i U W * F =
      (J*H + H*J) + (up i * down i * (C*N) + N*C) -
        a • (N*K - up i * down i * (N*K)) := by
  intro J C K H N F
  have hn : tateNext i ≠ i := fun h => Nat.succ_ne_self i.2 (congrArg Prod.snd h)
  have h₁ : J * (down i * N) + down i * N * J = 0 := by
    rw [← mul_assoc, ← (down_comm _ _ _ _).eq, mul_assoc, mul_assoc,
      ext_square, ext_square, mul_zero, add_zero]
  have h₂ : up i * C * H + H * (up i * C) = 0 := by
    rw [mul_assoc, ← mul_assoc H, ← (up_comm _ _ _ _).eq, mul_assoc (up i) H,
      ext_square, ext_square, mul_zero, add_zero]
  have h₃ : up i * K * H + H * (up i * K) = 0 := by
    rw [anti_up (ext_anti false false hn (Commute.one_left U)) (up_comm _ _ _ _), neg_add_cancel]
  have h₄ : up i * K * (down i * N) + down i * N * (up i * K) =
      N*K - up i * down i * (N*K) := by
    rw [both_poly _ _ _ (down_comm _ _ _ _) (up_comm _ _ _ _),
      ext_anti false true hn (Commute.one_left W), mul_neg, add_comm, sub_eq_add_neg]
  have h₅ := both_poly i C N (down_comm _ _ _ _) (up_comm _ _ _ _)
  have he : localH i U W = H + down i * N := rfl
  rw [he]
  change (J + up i * C - a • (up i * K)) * _ + _ * (J + up i * C - a • (up i * K)) = _
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_add, add_mul,
    mul_add, add_mul, mul_add H, mul_add (down i * N), ← h₄, ← h₅]
  rw [show up i * K * H + up i * K * (down i * N) =
    (up i * K * H + H * (up i * K)) + (up i * K * (down i * N)) - H * (up i * K) by abel,
    h₃, zero_add, smul_sub, smul_add, smul_add]
  rw [add_eq_zero_iff_eq_neg.mp h₁, add_eq_zero_iff_eq_neg.mp h₂]
  abel

private theorem ext_swap (i : Idx) (W : Module.End V A) (f : Mon → A) (b : Mon) :
    (extOp true i W * extOp false (tateNext i) 1 : Op) f b =
      if i ∈ b.1 ∧ tateNext i ∉ b.1 then
        W (f (insert (tateNext i) (b.1.erase i), b.2)) else 0 := by
  have hn : tateNext i ≠ i := fun h => Nat.succ_ne_self i.2 (congrArg Prod.snd h)
  simp only [mul_apply_eq_comp, ext_apply, toggle_other hn, decide_eq_true_eq,
    decide_eq_false_iff_not, one_apply_eq_self]
  by_cases hi : i ∈ b.1
  swap
  · simp only [hi, ite_false, false_and]
  by_cases hk : tateNext i ∈ b.1
  · simp only [hi, hk, ite_true, not_true_eq_false, ite_false, map_zero, smul_zero, and_false]
  have hs : tateSign b.1 (tateNext i) = -tateSign b.1 i := by
    rw [tateSign_next, ite_eq_left hi]
  have hs' : tateSign b.1 i * tateSign b.1 i = 1 := by
    rw [tateSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have ht : toggle (tateNext i) (toggle i b.1) = insert (tateNext i) (b.1.erase i) := by
    rw [toggle, ite_eq_right (fun h => hk ((toggle_other hn _).mp h)), toggle, ite_eq_left hi]
  simp only [hi, hk, not_false_eq_true, and_self, ite_true, ht, sign_toggle, hs,
    show i.2 < (tateNext i).2 from Nat.lt_succ_self _, show (tateNext i).1 = i.1 from rfl,
    or_true, neg_neg, map_zsmul, smul_smul, hs', one_smul]

variable {p : ℕ} {b : V} {X : Fin l × ℕ → Module.End V A} {Z : Fin l × ℕ → Module.End V B}
  (u : DigitReduction p b X Z)

/-- The projector on a direction. When the initial exterior index is present,
the coefficient comes from replacing it by its successor. -/
@[expose] def directionProject (c : V) (i : Fin l) (f : Mon → A) (z : Mon) : A :=
  if z.2 (i,0) = 0 then
    if (i,0) ∈ z.1 then
      if (i,1) ∈ z.1 then 0 else c • u.inverses.W i (f (insert (i,1) (z.1.erase (i,0)),z.2))
    else u.Q i (f z)
  else 0

/-- The two components of the homotopy. In the second case the input has
one more polynomial factor and lacks the initial exterior generator. -/
@[expose] def directionH (i : Fin l) (f : Mon → A) (z : Mon) : A :=
  if (i,0) ∈ z.1 then
    tateSign z.1 (i,0) • u.inverses.W i (f (z.1.erase (i,0),z.2 + Finsupp.single (i,0) 1))
  else tateSign z.1 (i,0) • u.inverses.U i (f (insert (i,0) z.1,z.2))

private theorem directionH_def (i : Fin l) (f : Mon → A) :
    directionH u i f = localH (i,0) (u.inverses.U i) (u.inverses.W i) f := by
  funext z
  by_cases h : (i,0) ∈ z.1 <;>
    simp only [directionH, localH, LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, down_apply,
      ext_apply, toggle, h, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, add_zero, zero_add]

private theorem initial_local (lam : ℕ → V) (c : V) (hl : lam 0 = b*c)
    (i : Fin l) (f : Mon → A) (z : Mon) :
    let D := localD p lam X (i,0)
    let H := localH (i,0) (u.inverses.U i) (u.inverses.W i)
    (D * H + H * D) f z = b • (f z - directionProject u c i f z) := by
  intro D H
  have h := expand_local (i,0) (X (i,0)) (X (i,0) ^ (p-1)) (u.inverses.U i)
    (u.inverses.W i) (lam 0)
  dsimp only at h
  change ((localD p lam X (i,0) * localH (i,0) (u.inverses.U i) (u.inverses.W i) +
    localH (i,0) (u.inverses.U i) (u.inverses.W i) * localD p lam X (i,0)) f) z = _
  rw [localD, h]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply]
  have ht (G L : Module.End V A) : (extOp true (i,0) G * extOp false (i,0) L : Op) f z =
      if decide ((i,0) ∈ z.1) = true then (G*L) (f z) else 0 := ext_pair true _ G L f z
  have hf (G L : Module.End V A) : (extOp false (i,0) G * extOp true (i,0) L : Op) f z =
      if decide ((i,0) ∈ z.1) = false then (G*L) (f z) else 0 := ext_pair false _ G L f z
  rw [ht, hf, mul_apply_eq_comp (up _ * down _ : Op), up_down, hf, ht, ext_swap,
    mul_apply_eq_comp (up _ * down _ : Op), up_down, ext_swap]
  have hx (a : A) : (X (i,0) * u.inverses.U i) a +
      (u.inverses.W i * X (i,0)^(p-1)) a = b • a :=
    DFunLike.congr_fun (u.inverses.xu i) a
  have hn : tateNext (i,0) = (i,1) := rfl
  rw [u.inverses.ux, u.inverses.xw, hn, hl]
  by_cases h₀ : z.2 (i,0) = 0 <;> by_cases he : (i,0) ∈ z.1 <;> by_cases hk : (i,1) ∈ z.1 <;>
    simp only [directionProject, h₀, he, hk, ite_true, ite_false, not_false_eq_true,
      not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
      and_self, true_and, false_and, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
      add_zero, zero_add, sub_zero, sub_self, smul_zero, hx, smul_sub, mul_smul, sub_add_cancel]

private theorem update_eq_sub (m : Mult) (j : Idx) :
    m.update j (m j - 1) = m - Finsupp.single j 1 := by
  ext k
  simp only [Finsupp.update_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : k = j
  · subst k; simp only [ite_true]
  · simp only [h, Ne.symm h, ite_false, Nat.sub_zero]

private theorem sum_localD (lam : ℕ → V) (f : Mon → A) (z : Mon) (S : Ext)
    (h₁ : z.1 ⊆ S) (h₂ : z.2.support ⊆ S) :
    (∑ j ∈ S, localD p lam X j) f z = tateDiffCoeff p X lam f z := by
  simp only [LinearMap.sum_apply, Finset.sum_apply, localD, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    mul_apply_eq_comp, add_sub_assoc, Finset.sum_add_distrib]
  rw [tateDiffCoeff]
  congr 1
  · refine (Finset.sum_subset h₁ ?_).symm.trans ?_
    · intro j _ hj
      simp only [ext_apply, hj, decide_false, Bool.false_eq_true, ite_false]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [ext_apply, hj, decide_true, toggle, ite_true]
  · refine (Finset.sum_subset h₂ ?_).symm.trans ?_
    · intro j _ hj
      have he : z.2 j = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hj)
      rw [up_apply, up_apply, ite_eq_left he, ite_eq_left he, smul_zero, sub_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := Finsupp.mem_support_iff.mp hj
    by_cases h : j ∈ z.1 <;> by_cases h' : tateNext j ∈ z.1 <;>
      simp only [up_apply, ext_apply, toggle, he, h, h', decide_true, decide_false, ite_true,
        ite_false, Bool.true_eq_false, one_apply_eq_self, smul_zero, update_eq_sub,
        smul_comm (lam j.2)]

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. The two inverse arrows give
the scalar homotopy of the complement of the zero-weight section, including
the boundary term at polynomial exponent zero. -/
theorem directionH_identity (lam : ℕ → V) (c : V) (hl : lam 0 = b*c)
    (i : Fin l) (f : Mon → A) (z : Mon) :
    tateDiffCoeff p X lam (directionH u i f) z +
      directionH u i (tateDiffCoeff p X lam f) z = b • (f z - directionProject u c i f z) := by
  let S := insert (i,0) (z.1 ∪ z.2.support)
  have hi : (i,0) ∈ S := Finset.mem_insert_self _ _
  have h₁ : z.1 ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have h₂ : z.2.support ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  let D := ∑ j ∈ S, localD p lam X j
  let H := localH (i,0) (u.inverses.U i) (u.inverses.W i)
  have hh : directionH u i (tateDiffCoeff p X lam f) z = directionH u i (D f) z := by
    rw [directionH, directionH]
    split_ifs
    · have hsub : (z.2 + Finsupp.single (i,0) 1).support ⊆ S := by
        refine Finset.Subset.trans Finsupp.support_add (Finset.union_subset h₂ ?_)
        rw [Finsupp.support_single _ one_ne_zero, Finset.singleton_subset_iff]
        exact hi
      rw [← sum_localD lam _ _ S (Finset.Subset.trans (Finset.erase_subset _ _) h₁) hsub]
    · rw [← sum_localD lam _ (insert (i,0) z.1,z.2) S (Finset.insert_subset hi h₁) h₂]
  rw [hh, ← sum_localD lam _ z S h₁ h₂, directionH_def, directionH_def]
  change (D*H + H*D) f z = _
  have he : D*H + H*D = localD p lam X (i,0)*H + H*localD p lam X (i,0) := by
    dsimp only [D]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem _ hi]
    intro j _ hj
    obtain ⟨hu,hw⟩ := u.inverses.other i j hj
    exact add_eq_zero_iff_eq_neg.mpr (anti_other p lam X i _ _ j hj hu hw)
  rw [he]
  exact initial_local u lam c hl i f z

private def restrictOne (i : Fin l) (f : Mon → A) (z : Mon) : A :=
  if z.2 (i,0) = 0 ∧ (i,0) ∉ z.1 then u.Q i (f z) else 0

private theorem proj_restrict (c : V) (i : Fin l) (f : Mon → A) :
    directionProject u c i (restrictOne u i f) = directionProject u c i f := by
  funext z
  have hq (x : A) : u.Q i (u.Q i x) = u.Q i x := DFunLike.congr_fun (u.idem i) x
  have hw (x : A) : u.inverses.W i (u.Q i x) = u.inverses.W i x :=
    DFunLike.congr_fun (u.inverses.wq i) x
  by_cases h : z.2 (i,0) = 0 <;> by_cases hj : (i,0) ∈ z.1 <;>
    simp only [directionProject, restrictOne, h, hj, Finset.mem_insert, Prod.mk.injEq, true_and,
      Finset.notMem_erase, Nat.zero_ne_one, or_self, not_false_eq_true, not_true_eq_false,
      ite_false, ite_true, hq, hw]

private theorem restrict_proj (c : V) (i : Fin l) (f : Mon → A) :
    restrictOne u i (directionProject u c i f) = restrictOne u i f := by
  funext z
  rw [restrictOne, restrictOne]
  split_ifs with h
  · rw [directionProject, ite_eq_left h.1, ite_eq_right h.2]
    exact DFunLike.congr_fun (u.idem i) _
  · rfl

private theorem restrict_comm (c : V) (i j : Fin l) (h : i ≠ j) (f : Mon → A) :
    restrictOne u i (directionProject u c j f) = directionProject u c j (restrictOne u i f) := by
  funext z
  have he : (i,0) ∈ insert (j,1) (z.1.erase (j,0)) ↔ (i,0) ∈ z.1 := by
    simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, h, false_and, ne_eq,
      not_false_eq_true, true_and, false_or]
  have hQ (x : A) : u.Q i (u.Q j x) = u.Q j (u.Q i x) := DFunLike.congr_fun (u.commute i j).eq x
  have hW (x : A) : u.Q i (u.inverses.W j x) = u.inverses.W j (u.Q i x) :=
    DFunLike.congr_fun (u.inverses.disjoint j i (Ne.symm h)).symm.eq x
  simp only [restrictOne, directionProject, he]
  split_ifs <;> simp only [map_zero, map_smul, smul_zero, hQ, hW]

private def restrictMany (s : List (Fin l)) (f : Mon → A) := s.foldr (restrictOne u) f

/-- Apply the initial-pair projectors in the given order. -/
@[expose] def projectMany (c : V) (s : List (Fin l)) (f : Mon → A) :=
  s.foldr (directionProject u c) f

private theorem many_proj_restrict (c : V) (s : List (Fin l)) (hs : s.Nodup) (f : Mon → A) :
    projectMany u c s (restrictMany u s f) = projectMany u c s f := by
  have comm (i : Fin l) (w : List (Fin l)) (hi : i ∉ w) (g : Mon → A) :
      projectMany u c w (restrictOne u i g) = restrictOne u i (projectMany u c w g) := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [List.mem_cons, not_or] at hi
      change directionProject _ _ _ (projectMany _ _ _ _) = restrictOne _ _ (directionProject _ _ _ _)
      rw [ih hi.2, restrict_comm u c i j hi.1]
      rfl
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    change directionProject u c i (projectMany u c s (restrictOne u i (restrictMany u s f))) = _
    rw [comm i s hi, proj_restrict, ih hs]
    rfl

private theorem many_restrict_proj (c : V) (s : List (Fin l)) (hs : s.Nodup) (f : Mon → A) :
    restrictMany u s (projectMany u c s f) = restrictMany u s f := by
  have comm (i : Fin l) (w : List (Fin l)) (hi : i ∉ w) (g : Mon → A) :
      restrictMany u w (directionProject u c i g) = directionProject u c i (restrictMany u w g) := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [List.mem_cons, not_or] at hi
      change restrictOne u j (restrictMany u w (directionProject u c i g)) = _
      rw [ih hi.2, restrict_comm u c j i (Ne.symm hi.1)]
      rfl
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    change restrictOne u i (restrictMany u s (directionProject u c i (projectMany u c s f))) = _
    rw [comm i s hi, restrict_proj, ih hs]
    rfl

private def nextIndex : Idx ↪ Idx where
  toFun := tateNext
  inj' := fun i j h => by
    simpa only [tateNext, Prod.mk.injEq, Nat.add_right_cancel_iff, Prod.ext_iff] using h

/-- Reindex all remaining exterior and polynomial generators by their successors. -/
def shiftMon : Mon ↪ Mon where
  toFun z := (z.1.map nextIndex,z.2.embDomain nextIndex)
  inj' := fun _ _ h => Prod.ext (Finset.map_injective nextIndex (congrArg Prod.fst h))
    (Finsupp.embDomain_injective nextIndex (congrArg Prod.snd h))

private theorem shiftMon_apply (z : Mon) : shiftMon z = (z.1.map nextIndex,z.2.embDomain nextIndex) := rfl

theorem shiftMon_degree (z : Mon) : tateDegree (shiftMon z) = tateDegree z := by
  simp only [shiftMon_apply, tateDegree, Finset.card_map,
    Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map, Finsupp.embDomain_apply_self]

private theorem range_shift (z : Mon) : z ∈ Set.range shiftMon ↔
    ∀ i : Fin l, z.2 (i,0) = 0 ∧ (i,0) ∉ z.1 := by
  constructor
  · rintro ⟨w,rfl⟩ i
    have hi : (i,0) ∉ Set.range nextIndex :=
      fun ⟨j,h⟩ => Nat.succ_ne_zero j.2 (congrArg Prod.snd h)
    exact ⟨Finsupp.embDomain_of_notMem_range _ _ _ hi, fun h => by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact hi ⟨j,hj⟩⟩
  · intro h
    have hr (i : Idx) (hi : i.2 ≠ 0) : i ∈ Set.range nextIndex :=
      ⟨(i.1,i.2-1),Prod.ext rfl (show i.2-1+1 = i.2 by omega)⟩
    have hs : (z.2.support : Set Idx) ⊆ Set.range nextIndex := by
      rintro ⟨i,j⟩ hi
      exact hr _ (fun hj => Finsupp.mem_support_iff.mp hi (by rw [show j = 0 from hj, (h i).1]))
    obtain ⟨m,hm⟩ := (Finsupp.mem_range_embDomain_iff _ _).mpr hs
    refine ⟨(z.1.preimage nextIndex nextIndex.injective.injOn,m),Prod.ext ?_ hm⟩
    change Finset.map nextIndex _ = z.1
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (Finset.mem_preimage (hf := nextIndex.injective.injOn)).mp hj
    · intro hi
      obtain ⟨j,rfl⟩ := hr i (fun hi' => (h i.1).2 (by rwa [← hi']))
      exact ⟨j,(Finset.mem_preimage (hf := nextIndex.injective.injOn)).mpr hi,rfl⟩

/-- Projection and reindexing of cochains. -/
@[expose] def dropInitial (f : Mon → A) (z : Mon) := u.P (f (shiftMon z))

/-- Extension by zero, before the correction by the next contraction. -/
@[expose] def putInitial (g : Mon → B) : Mon → A :=
  Function.extend shiftMon (u.I ∘ g) 0

theorem putInitial_shift (g : Mon → B) (z : Mon) :
    putInitial u g (shiftMon z) = u.I (g z) :=
  shiftMon.injective.extend_apply _ _ _

theorem putInitial_zero (g : Mon → B) (z : Mon) (hz : z ∉ Set.range shiftMon) :
    putInitial u g z = 0 := Function.extend_apply' _ _ z hz

private theorem restrict_all (f : Mon → A) :
    restrictMany u (List.finRange l) f = putInitial u (dropInitial u f) := by
  classical
  funext z
  have he (s : List (Fin l)) :
      restrictMany u s f z =
        if ∀ i ∈ s, z.2 (i,0) = 0 ∧ (i,0) ∉ z.1 then s.foldr (fun i a => u.Q i a) (f z)
        else 0 := by
    induction s with
    | nil => simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, ite_true]; rfl
    | cons i s ih =>
      change restrictOne u i (restrictMany u s f) z = _
      rw [restrictOne, ih, List.foldr_cons]
      simp only [List.forall_mem_cons, ite_and]
      split_ifs <;> simp only [map_zero]
  rw [he]
  simp only [List.mem_finRange, forall_const, ← range_shift, u.total]
  split_ifs with hz
  · obtain ⟨z,rfl⟩ := hz
    rw [putInitial_shift, dropInitial]
  exact (putInitial_zero u _ _ hz).symm

theorem projectMany_put (c : V) (f : Mon → A) :
    projectMany u c (List.finRange l) (putInitial u (dropInitial u f)) =
      projectMany u c (List.finRange l) f := by
  rw [← restrict_all, many_proj_restrict _ _ _ (List.nodup_finRange l)]

theorem dropInitial_projectMany (c : V) (f : Mon → A) :
    dropInitial u (projectMany u c (List.finRange l) f) = dropInitial u f := by
  have h := many_restrict_proj u c _ (List.nodup_finRange l) f
  rw [restrict_all, restrict_all] at h
  funext z
  have he := congrArg u.P (congrFun h (shiftMon z))
  rwa [putInitial_shift, putInitial_shift, u.pi, u.pi] at he

private theorem next_sign (E : Ext) (j : Idx) :
    tateSign (E.map nextIndex) (nextIndex j) = tateSign E j := by
  rw [tateSign, tateSign, Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def, show ∀ a : Idx, nextIndex a = tateNext a from fun _ => rfl,
    tateNext, Nat.add_lt_add_iff_right]

private theorem next_power (j : Idx) (n : ℕ) (a : B) :
    (X (nextIndex j) ^ n) (u.I a) = u.I ((Z j ^ n) a) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact u.next j _

/-- On the reindexed monomials the projected differential is the shifted Tate
differential on the coefficient summand of digit zero. -/
theorem dropInitial_diff (lam : ℕ → V) (g : Mon → B) :
    dropInitial u (tateDiffCoeff p X lam (putInitial u g)) =
      tateDiffCoeff p Z (fun n => lam (n+1)) g := by
  funext z
  have hg (E : Ext) (m : Mult) :
      putInitial u g (E.map nextIndex,m.embDomain nextIndex) = u.I (g (E,m)) :=
    putInitial_shift u g (E,m)
  simp only [dropInitial, tateDiffCoeff, shiftMon_apply,
    Finsupp.support_embDomain, Finset.sum_map, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.map_erase, next_sign, hg, map_zsmul]
    exact congrArg (tateSign z.1 j • ·) ((congrArg u.P (u.next j _)).trans (u.pi _))
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : tateNext (nextIndex j) = nextIndex (tateNext j) := rfl
  simp only [update_eq_sub, hn, Finset.mem_map', ← Finset.map_insert, next_sign,
    ← Finsupp.embDomain_single, ← Finsupp.embDomain_tsub, hg, next_power, map_sub]
  split_ifs <;> simp only [map_zsmul, map_zero, map_smul, u.pi, show (nextIndex j).2 = j.2+1 from rfl]

/- At a fixed output it suffices to use the polynomial indices in its support
and the exterior indices appearing there, in its exterior part, or as successors.
Using distinct finite index sets keeps the last relation in the square. -/

private def polyTerm (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V) (i : Idx) : Op :=
  up i * extOp false i (X i ^ (p-1)) - lam i.2 • (up i * extOp false (tateNext i) 1)

private theorem up_up (i j : Idx) : Commute (up i : Op) (up j) := by
  by_cases h : i = j
  · rw [h]
  refine LinearMap.ext fun f => funext fun b => ?_
  have he : b.2 - Finsupp.single j 1 - Finsupp.single i 1 =
      b.2 - Finsupp.single i 1 - Finsupp.single j 1 := by
    ext k
    simp only [Finsupp.tsub_apply]
    omega
  simp only [mul_apply_eq_comp,up_apply,Finsupp.tsub_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),Nat.sub_zero,he]
  split_ifs <;> rfl

private theorem shifted_mul (i j k m : Idx) (G H : Module.End V A) :
    (up i * extOp false j G) * (up k * extOp false m H) =
      (up i * up k) * (extOp false j G * extOp false m H) := by
  rw [mul_assoc,← mul_assoc (extOp _ _ _),← (up_comm _ _ _ _).eq, mul_assoc, mul_assoc]

private theorem shifted_anti (i j k m : Idx) {G H : Module.End V A} (h : Commute G H) :
    (up i * extOp false j G) * (up k * extOp false m H) =
      - ((up k * extOp false m H) * (up i * extOp false j G)) := by
  rw [shifted_mul,shifted_mul,(up_up i k).eq]
  by_cases he : j = m
  · subst j
    rw [ext_square,ext_square,mul_zero,neg_zero]
  rw [ext_anti _ _ he h,mul_neg]

private theorem sub_anti {F G H : Op} (a : V)
    (hf : F * H = -(H * F)) (hg : G * H = -(H * G)) :
    (F - a • G) * H = -(H * (F - a • G)) := by
  rw [sub_mul, mul_sub, smul_mul_assoc,mul_smul_comm,hf,hg,smul_neg,neg_sub_neg,neg_sub]

private theorem anti_rev {F G : Op} (h : F * G = -(G * F)) : G * F = -(F * G) := by
  rw [h,neg_neg]

private theorem poly_anti (lam : ℕ → V) (hc : ∀ i j, Commute (X i) (X j)) (i j : Idx) :
    polyTerm p X lam i * polyTerm p X lam j = - (polyTerm p X lam j * polyTerm p X lam i) := by
  unfold polyTerm
  apply sub_anti <;> apply anti_rev <;> apply sub_anti
  · exact shifted_anti _ _ _ _ (((hc _ _).pow_left _).pow_right _)
  · exact shifted_anti _ _ _ _ (Commute.one_left _)
  · exact shifted_anti _ _ _ _ (Commute.one_right _)
  · exact shifted_anti _ _ _ _ (Commute.one_left _)

private theorem poly_square (lam : ℕ → V) (i : Idx) :
    polyTerm p X lam i * polyTerm p X lam i = 0 := by
  let F := up i * extOp false i (X i ^ (p-1))
  let G := up i * extOp false (tateNext i) (1 : Module.End V A)
  have hf : F * F = 0 := by unfold F; rw [shifted_mul, ext_square,mul_zero]
  have hg : G * G = 0 := by unfold G; rw [shifted_mul, ext_square,mul_zero]
  have ha : F * G = -(G * F) := shifted_anti _ _ _ _ (Commute.one_right _)
  change (F - lam i.2 • G) * (F - lam i.2 • G) = _
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,hf,hg,ha,smul_zero,smul_neg,zero_sub,neg_neg,smul_zero,sub_zero,sub_self]

private theorem square_sum (F : Idx → Op) (S : Ext)
    (hf : ∀ i, F i * F i = 0) (ha : ∀ i j, i ≠ j → F i * F j = -(F j * F i)) :
    (∑ i ∈ S, F i) * (∑ i ∈ S, F i) = 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_mul]
  | @insert i S hi ih =>
    have h : F i * (∑ j ∈ S, F j) = -((∑ j ∈ S, F j) * F i) := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => ha i j (by rintro rfl;exact hi hj)
    rw [Finset.sum_insert hi, add_mul,mul_add,mul_add,hf,ih,h,zero_add,add_zero,neg_add_cancel]

private theorem ext_mixed (X : Idx → Module.End V A) (S : Ext) (i j : Idx) (hj : j ∈ S)
    (G : Module.End V A) (hc : ∀ k, Commute (X k) G) :
    let W := ∑ k ∈ S, extOp true k (X k)
    W * (up i * extOp false j G) + (up i * extOp false j G) * W =
      up i * (LinearMap.compLeft (X j * G) Mon) := by
  intro W
  have hu : Commute (up i : Op) W := by
    change up i * W = W * up i
    unfold W
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (up_comm _ _ _ _).eq
  rw [← mul_assoc,← hu.eq,mul_assoc,mul_assoc,← mul_add]
  congr 1
  unfold W
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem _ hj]
  · apply LinearMap.ext
    intro f
    funext z
    have ht := ext_pair true j (X j) G f z
    have hf := ext_pair false j G (X j) f z
    change (extOp true j (X j) * extOp false j G) f z = _ at ht
    change (extOp false j G * extOp true j (X j)) f z = _ at hf
    change (extOp true j (X j) * extOp false j G) f z + (extOp false j G * extOp true j (X j)) f z = (X j * G) (f z)
    rw [ht,hf,← (hc j).eq]
    cases decide (j ∈ z.1) <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,
      add_zero,zero_add]
  intro k _ hk
  exact add_eq_zero_iff_eq_neg.mpr (ext_anti _ _ hk (hc k))

private def finiteD (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V) (S T : Ext) : Op :=
  (∑ j ∈ S, extOp true j (X j)) + ∑ i ∈ T, polyTerm p X lam i

private theorem finiteD_square (lam : ℕ → V) (hc : ∀ i j, Commute (X i) (X j))
    (hr : ∀ i, X i ^ p = lam i.2 • X (tateNext i)) (hp : 1 < p)
    (S T : Ext) (hs : T ⊆ S) (ht : ∀ i ∈ T, tateNext i ∈ S) :
    finiteD p X lam S T * finiteD p X lam S T = 0 := by
  let W := ∑ j ∈ S, extOp true j (X j)
  have hw : W * W = 0 := square_sum _ S (fun i => ext_square true i _ _)
    (fun i j h => ext_anti true true h (hc i j))
  have hP := square_sum (polyTerm p X lam) T (poly_square lam)
    (fun i j _ => poly_anti lam hc i j)
  unfold finiteD
  rw [add_mul,mul_add,mul_add,hw,hP,zero_add,add_zero,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he : X i * X i ^ (p-1) = lam i.2 • X (tateNext i) := by
    rw [← pow_succ',Nat.sub_add_cancel hp.le,hr]
  have hx : LinearMap.compLeft (lam i.2 • X (tateNext i)) Mon =
      lam i.2 • LinearMap.compLeft (X (tateNext i)) Mon := rfl
  rw [polyTerm,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,sub_add_sub_comm,← smul_add,
    ext_mixed X S i i (hs hi) _ (fun k => (hc k i).pow_right _),
    ext_mixed X S i _ (ht i hi) _ (fun _ => Commute.one_right _),he,mul_one,hx,
    mul_smul_comm,sub_self]

private theorem finiteD_apply (lam : ℕ → V) (f : Mon → A) (z : Mon) (S T : Ext)
    (h₁ : z.1 ⊆ S) (h₂ : z.2.support ⊆ T) :
    finiteD p X lam S T f z = tateDiffCoeff p X lam f z := by
  simp only [finiteD, LinearMap.sum_apply, Finset.sum_apply, polyTerm, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    mul_apply_eq_comp]
  rw [tateDiffCoeff]
  congr 1
  · refine (Finset.sum_subset h₁ ?_).symm.trans ?_
    · intro j _ hj
      simp only [ext_apply, hj, decide_false, Bool.false_eq_true, ite_false]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [ext_apply, hj, decide_true, toggle, ite_true]
  · refine (Finset.sum_subset h₂ ?_).symm.trans ?_
    · intro j _ hj
      have he : z.2 j = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hj)
      rw [up_apply, up_apply, ite_eq_left he, ite_eq_left he, smul_zero, sub_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := Finsupp.mem_support_iff.mp hj
    by_cases h : j ∈ z.1 <;> by_cases h' : tateNext j ∈ z.1 <;>
      simp only [up_apply, ext_apply, toggle, he, h, h', decide_true, decide_false, ite_true,
        ite_false, Bool.true_eq_false, one_apply_eq_self, smul_zero, update_eq_sub,
        smul_comm (lam j.2)]

/-- Paper: Complete (III.4.5.2.3), p. 345. The Tate relations make the
differential square to zero on arbitrary families of coefficients. -/
theorem tateDiffCoeff_square (lam : ℕ → V) (hc : ∀ i j, Commute (X i) (X j))
    (hr : ∀ i, X i ^ p = lam i.2 • X (tateNext i)) (hp : 1 < p)
    (f : Mon → A) (z : Mon) : tateDiffCoeff p X lam (tateDiffCoeff p X lam f) z = 0 := by
  let T := z.2.support
  let S := (z.1 ∪ T) ∪ T.image tateNext
  have hs : T ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have he : z.1 ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have ht (i) (h : i ∈ T) : tateNext i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  let D := finiteD p X lam S T
  have hz : D (D f) z = 0 := congrFun (DFunLike.congr_fun (finiteD_square lam hc hr hp S T hs ht) f) z
  rw [← hz,show D (D f) z = _ from finiteD_apply lam (D f) z S T he (Finset.Subset.refl T)]
  conv_lhs => rw [tateDiffCoeff]
  conv_rhs => rw [tateDiffCoeff]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [← finiteD_apply lam f (z.1.erase i,z.2) S T
        (Finset.Subset.trans (Finset.erase_subset _ _) he) (Finset.Subset.refl T)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsub : (z.2.update i (z.2 i - 1)).support ⊆ T := by
    rw [update_eq_sub]
    exact Finsupp.support_tsub
  dsimp only
  rw [← finiteD_apply lam f (insert i z.1,z.2.update i (z.2 i - 1)) S T (Finset.insert_subset (hs hi) he) hsub,
    ← finiteD_apply lam f (insert (tateNext i) z.1,z.2.update i (z.2 i - 1)) S T
      (Finset.insert_subset (ht i hi) he) hsub]

end Contraction

end Masullo.ADIII.IntegralTate
