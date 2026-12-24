module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Coordinates

/-!
# Cutting a shuffle at a vertex

A shuffle cut at a vertex is exactly a pair of cuts in the inputs with a
shuffle on each side. The inversions crossing the cut give the Koszul sign
of the middle interchange.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.ShuffleCut
open SimplicialShuffle

variable {p q n : ℕ}

private def steps : {p q n : ℕ} → Path p q n → List Bool
  | _, _, _, .nil => []
  | _, _, _, .h s => true :: steps s
  | _, _, _, .v s => false :: steps s

private theorem size (s : Path p q n) : (steps s).length = n := by
  induction s <;> simp [steps, *]

private theorem hor (s : Path p q n) : (steps s).count true = p := by
  induction s <;> simp [steps, *]

private theorem ver (s : Path p q n) : (steps s).count false = q := by
  induction s <;> simp [steps, *]

private theorem ext (s t : Path p q n) (h : steps s = steps t) : s = t := by
  induction s with
  | nil => cases t; rfl
  | h _ ih | v _ ih =>
    cases t <;> simp only [steps, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    exact congrArg _ (ih _ h)

private theorem realize (w : List Bool) (hp : w.count true = p) (hq : w.count false = q)
    (hn : w.length = n) : ∃ s : Path p q n, steps s = w := by
  subst p q n
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | cons a w ih =>
    obtain ⟨s,hs⟩ := ih
    cases a
    · rw [List.count_cons_of_ne (by decide : false ≠ true), List.count_cons_self]
      exact ⟨s.v,by rw [steps, hs]⟩
    · rw [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self]
      exact ⟨s.h,by rw [steps, hs]⟩

private def parity : List Bool → ℤ
  | [] => 1
  | true :: w => parity w
  | false :: w => (-1)^(w.count true) * parity w

private theorem parity_steps (s : Path p q n) : parity (steps s) = s.sign := by
  induction s <;> simp only [parity, steps, Path.sign, hor, *]

private theorem parity_append (u v : List Bool) :
    parity (u ++ v) = (-1)^(v.count true * u.count false) * (parity u * parity v) := by
  induction u with
  | nil => simp [parity]
  | cons a u ih =>
    cases a
    · rw [List.cons_append, parity, List.count_append, List.count_cons_self, parity,
        ih, Nat.mul_succ, pow_add, pow_add]
      ring
    · rw [List.cons_append, parity, List.count_cons_of_ne (by decide : true ≠ false), parity, ih]

private theorem coord₁ (s : Path p q n) (i : Fin (n+1)) :
    (s.fst.toOrderHom i).val = ((steps s).take i.val).count true := by
  induction s with
  | nil => simp [steps]
  | h s ih | v s ih =>
    cases i using Fin.cases with
    | zero => rw [Path.fst_zero]; rfl
    | succ i => simp [Path.fst_h_succ, Path.fst_v_succ, steps, ih]

private theorem coord₂ (s : Path p q n) (i : Fin (n+1)) :
    (s.snd.toOrderHom i).val = ((steps s).take i.val).count false := by
  induction s with
  | nil => simp [steps]
  | h s ih | v s ih =>
    cases i using Fin.cases with
    | zero => rw [← Path.swap_fst, Path.fst_zero]; rfl
    | succ i =>
      simp [snd_h_succ, snd_v_succ, steps, ih]

variable (i : Fin (p+1)) (j : Fin (q+1))
  (u : Path i j (i+j)) (v : Path (p-i) (q-j) (p-i+(q-j)))

/-- Concatenation at the specified vertex. -/
def join : Path p q (p+q) :=
  (realize (steps u ++ steps v) (by rw [List.count_append, hor, hor]; omega)
    (by rw [List.count_append, ver, ver]; omega)
    (by rw [List.length_append, size, size]; omega)).choose

private theorem joined : steps (join i j u v) = steps u ++ steps v :=
  (realize (steps u ++ steps v) (by rw [List.count_append, hor, hor]; omega)
    (by rw [List.count_append, ver, ver]; omega)
    (by rw [List.length_append, size, size]; omega)).choose_spec

theorem sign :
    (join i j u v).sign = (-1)^((p-i)*j.val) * (u.sign * v.sign) := by
  rw [← parity_steps, joined, parity_append, hor, ver, parity_steps, parity_steps]

theorem front (k : Fin (i.val+j.val+1)) :
    let l : Fin (p+q+1) := ⟨k.val,by omega⟩
    ((join i j u v).fst.toOrderHom l).val = (u.fst.toOrderHom k).val ∧
    ((join i j u v).snd.toOrderHom l).val = (u.snd.toOrderHom k).val := by
  dsimp only
  rw [coord₁, coord₂, joined, List.take_append_of_le_length (by rw [size]; dsimp only; omega),
    coord₁, coord₂]
  exact ⟨rfl,rfl⟩

theorem back (k : Fin (p-i+(q-j)+1)) :
    let l : Fin (p+q+1) := ⟨k.val+(i.val+j.val),by omega⟩
    ((join i j u v).fst.toOrderHom l).val = (v.fst.toOrderHom k).val + i.val ∧
    ((join i j u v).snd.toOrderHom l).val = (v.snd.toOrderHom k).val + j.val := by
  dsimp only
  rw [coord₁, coord₂, joined, List.take_append, size,
    List.take_of_length_le (by rw [size]; dsimp only; omega), Nat.add_sub_cancel, List.count_append,
    List.count_append, hor, ver, coord₁, coord₂]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

/-- The four indices for the operation of shuffling the two fronts and the two backs. -/
@[expose] def Pieces (p q : ℕ) := Σ i : Fin (p+1), Σ j : Fin (q+1),
  Path i j (i.val+j.val) × Path (p-i) (q-j) (p-i+(q-j))

@[expose] def stitch : Pieces p q → Path p q (p+q) × Fin (p+q+1)
  | ⟨i,j,u,v⟩ => ⟨join i j u v, ⟨i.val+j.val, by omega⟩⟩

private theorem stitch_injective : Function.Injective (@stitch p q) := by
  rintro ⟨i,j,u,v⟩ ⟨a,b,s,t⟩ h
  have h₁ := congrArg (fun z => steps z.1) h
  have h₂ := congrArg (fun z => z.2.val) h
  dsimp only [stitch] at h₁ h₂
  rw [joined, joined] at h₁
  have hu := congrArg (List.take (i.val+j.val)) h₁
  have hv := congrArg (List.drop (i.val+j.val)) h₁
  have heu := List.take_left (l₁ := steps u) (l₂ := steps v)
  have hes := List.take_left (l₁ := steps s) (l₂ := steps t)
  have hev := List.drop_left (l₁ := steps u) (l₂ := steps v)
  have het := List.drop_left (l₁ := steps s) (l₂ := steps t)
  rw [size] at heu hev
  rw [size] at hes het
  conv at hu => rhs; arg 1; rw [h₂]
  rw [heu, hes] at hu
  conv at hv => rhs; arg 1; rw [h₂]
  rw [hev, het] at hv
  have hi : i = a := Fin.ext ((hor u).symm.trans ((congrArg (List.count true) hu).trans (hor s)))
  have hj : j = b := Fin.ext ((ver u).symm.trans ((congrArg (List.count false) hu).trans (ver s)))
  subst a b
  rw [ext u s hu, ext v t hv]

private theorem counts (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp <;> omega

private theorem stitch_surjective : Function.Surjective (@stitch p q) := by
  rintro ⟨s,k⟩
  let a := (steps s).take k.val
  let b := (steps s).drop k.val
  have hab : a ++ b = steps s := List.take_append_drop _ _
  have hp : a.count true + b.count true = p := by rw [← List.count_append, hab, hor]
  have hq : a.count false + b.count false = q := by rw [← List.count_append, hab, ver]
  have ha : a.length = k.val := List.length_take_of_le (by rw [size]; omega)
  let i : Fin (p+1) := ⟨a.count true, by omega⟩
  let j : Fin (q+1) := ⟨a.count false, by omega⟩
  obtain ⟨u,hu⟩ := realize (p := i.val) (q := j.val) a rfl rfl (counts a).symm
  obtain ⟨v,hv⟩ := realize (p := p-i) (q := q-j) (n := p-i+(q-j)) b
    (by dsimp [i]; omega) (by dsimp [j]; omega) (by rw [← counts]; dsimp [i,j]; omega)
  refine ⟨⟨i,j,u,v⟩, Prod.ext (ext _ _ ?_) (Fin.ext ?_)⟩
  · dsimp only [stitch]
    rw [joined, hu, hv, hab]
  · exact (counts a).trans ha

/-- Each term in the diagonal of the shuffle is obtained once. -/
def equiv (p q : ℕ) : Pieces p q ≃ Path p q (p+q) × Fin (p+q+1) :=
  Equiv.ofBijective stitch ⟨stitch_injective, stitch_surjective⟩

theorem equiv_apply (z : Pieces p q) : equiv p q z = stitch z := by rfl

end Masullo.Complete.EInfinity.ShuffleCut
