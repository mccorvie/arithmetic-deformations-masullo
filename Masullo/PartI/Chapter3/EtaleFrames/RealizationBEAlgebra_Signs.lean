module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad

/-! # Comparing the two indexings of the Koszul signs -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex Equiv
open Masullo.ADII.Higher BarrattEccles InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}} {r m : ℕ} {k : Fin r → ℕ}
local notation "H" n:max => Homogeneous (BarrattEccles.N R (Perm (Fin n)))
local notation "V" A:max => Functor.obj (realization R) A
local notation "El" X:max => Element (R := R) X

open Labelled

section
private lemma range_sum (p : Fin r → ℤ) :
    ((List.finRange r).map p).sum = ∑ i, p i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
      Fin.sum_univ_succ, ih]
    rfl

private lemma degree_sum (p : Fin m → ℤ) (g : Fin r → Fin m) :
    inversionDegree p ((List.finRange r).map g) =
      ∑ i, ∑ j, if i < j ∧ g j < g i then p (g i) * p (g j) else 0 := by
  induction r with
  | zero => simp [inversionDegree]
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, inversionDegree,
      List.map_map, range_sum, ih, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, lt_self_iff_false, false_and, ↓reduceIte, zero_add,
      Fin.succ_pos, true_and, Fin.not_lt_zero, Fin.succ_lt_succ_iff, Function.comp_apply]

private lemma sign_sum {ι : Type} [Fintype ι] {f : ι → ℤ} {g : ι → ℕ}
    (h : ∀ i, (f i).negOnePow = (g i : ℤ).negOnePow) :
    (∑ i, f i).negOnePow = ((∑ i, g i : ℕ) : ℤ).negOnePow := by
  classical
  rw [Nat.cast_sum]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Int.negOnePow_add, Int.negOnePow_add, h, ih]

private lemma sign_mul (x y : ℤ) :
    (x*y).negOnePow = ((x.natAbs*y.natAbs : ℕ) : ℤ).negOnePow := by
  rw [← Int.natAbs_mul, Int.negOnePow_eq_iff, Int.even_sub]
  simp only [Int.even_natCast, Int.natAbs_even]

private lemma sign_reorder (p : Fin m → ℤ) (g : Fin r ≃ Fin m) :
    (inversionDegree p ((List.finRange r).map g)).negOnePow =
      ((∑ a, ∑ b, if a < b ∧ g.symm b < g.symm a then (p a).natAbs * (p b).natAbs
        else 0 : ℕ) : ℤ).negOnePow := by
  rw [degree_sum, Finset.sum_comm, ← g.sum_comp]
  apply sign_sum
  intro i
  rw [← g.sum_comp]
  apply sign_sum
  intro j
  simp only [symm_apply_apply, and_comm (a := j < i), mul_comm (p (g j))]
  split <;> simp only [sign_mul, Nat.cast_zero]

/-- Simultaneous permutation on the tensor versus right action on the parameter. -/
theorem permutation_sign (g : Perm (Fin r)) (p : Fin r → ℤ) :
    (inversionDegree (fun i ↦ p (g.symm i)) ((List.finRange r).map g)).negOnePow =
      (inversions g.symm (fun i ↦ (p i).natAbs) : ℤ).negOnePow :=
  sign_reorder _ g

private lemma leaf_sign (p : Fin m → ℤ) (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (inversionDegree p (leafOrder b)).negOnePow =
      ((∑ a, ∑ a', if a < a' ∧ slots k (b.symm a') < slots k (b.symm a)
        then (p a).natAbs * (p a').natAbs else 0 : ℕ) : ℤ).negOnePow := by
  let g := (slots k).symm.trans b
  have he : (List.finRange (∑ i, k i)).map g = leafOrder b := by
    rw [← slotOrder k]
    simp only [leafOrder, List.map_flatMap, List.map_map, Function.comp_def, g,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← he]
  exact sign_reorder p g
end

section
variable (A : ChainAlgebra R)
local notation "X" => replacement A
local notation "L" => El (V A)

private lemma gathered (y : ∀ i, H (k i)) :
    (realizeWord R (gather R y)).deg = -↑(∑ i, (y i).deg) := by
  induction r with
  | zero => rw [gather_nil, Fin.sum_univ_zero]; rfl
  | succ r ih =>
    rw [gather_cons, Fin.sum_univ_succ, Nat.cast_add, neg_add]
    exact congrArg (fun u ↦ -((y 0).deg : ℤ) + u) (ih (k := fun i ↦ k i.succ) (fun i ↦ y i.succ))

private lemma parent_sign (y : ∀ i, H (k i)) (x : ∀ i, Fin (k i) → L) :
    (InjectionBar.crossings A k y x).negOnePow =
      ((∑ j, ∑ i, if j < i then ∑ a, (y i).deg * (x j a).deg.natAbs else 0 : ℕ) : ℤ).negOnePow := by
  induction r with
  | zero => simp [InjectionBar.crossings]
  | succ r ih =>
    erw [InjectionBar.crossings, batch_degree (simplicialTotal R) (replacement A) (x 0), gathered, mul_neg,
      Int.negOnePow_add,
      Int.negOnePow_neg, Fin.sum_univ_succ, Nat.cast_add, Int.negOnePow_add]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.succ_pos]
      rw [Nat.cast_sum (f := fun i : Fin r ↦ (y i.succ).deg), mul_comm, Finset.sum_mul]
      apply sign_sum
      intro i
      rw [Finset.mul_sum]
      apply sign_sum
      intro a
      simpa only [Int.natAbs_natCast] using sign_mul (↑(y i.succ).deg) (x 0 a).deg
    · simp only [Fin.sum_univ_succ, Fin.not_lt_zero, ↓reduceIte, zero_add,
        Fin.succ_lt_succ_iff]
      exact ih (k := fun i ↦ k i.succ) (fun i ↦ y i.succ) (fun i ↦ x i.succ)

/-- The interleaving and leaf signs together give the operadic substitution sign. -/
theorem substitution_sign (b : (Σ i, Fin (k i)) ≃ Fin m)
    (y : ∀ i, H (k i)) (z : Fin m → L) :
    (inversionDegree (fun i ↦ (z i).deg) (leafOrder b)).negOnePow *
      (InjectionBar.crossings A k y (fun i j ↦ z (b ⟨i,j⟩))).negOnePow =
    (BarrattEccles.crossings b (fun i ↦ (y i).deg) (fun i ↦ (z i).deg.natAbs) : ℤ).negOnePow := by
  rw [leaf_sign, parent_sign, BarrattEccles.crossings, Nat.cast_add, Int.negOnePow_add, mul_comm]
  congr 3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [symm_apply_apply]
  split <;> simp_all only [Finset.sum_const_zero]

end

end RealizationBE
end Masullo.Complete.EInfinity
