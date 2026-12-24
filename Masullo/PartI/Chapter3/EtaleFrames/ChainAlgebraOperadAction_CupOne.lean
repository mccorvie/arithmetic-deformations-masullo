module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Vertices

/-!
# The binary one-simplex of Barratt–Eccles

For the edge from the identity permutation to the transposition, the
interval word is 121. The outer input omits the interior of a block and
the inner input occupies that block. We compute the differential using
the two endpoint terms and the cancellation of the interior terms.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory SimplexCategory
open Masullo.Foundations.ChartSite Masullo.ADIV.PrimeComparison HodgeTateCup
open scoped Simplicial

variable {R : Type} [CommRing R] {p q n : ℕ}

namespace CupOne

/-- The outer face for the word 121. It traverses the gap in a single step. -/
@[expose] def outside (e : p+q = n+1) (a : Fin p) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom {
    toFun v := ⟨if v.val ≤ a.val then v.val else v.val + q - 1, by
      split <;> omega⟩
    monotone' := by
      intro i j hij
      change (if i.val ≤ a.val then i.val else i.val+q-1) ≤
        (if j.val ≤ a.val then j.val else j.val+q-1)
      split_ifs <;> omega }

/-- The contiguous middle interval of the word 121. -/
@[expose] def inside (e : p+q = n+1) (a : Fin p) : ⦋q⦌ ⟶ ⦋n⦌ :=
  subinterval a.val q (by omega)

section Faces

private def skipAt (k t : ℕ) := if t < k then t else t + 1

private def jump (q a v : ℕ) := if v ≤ a then v else v+q-1

private theorem val_out (e : p+q = n+1) (a : Fin p) (v : Fin (p+1)) :
    ((outside e a).toOrderHom v).val = jump q a.val v.val := rfl

private theorem val_in (e : p+q = n+1) (a : Fin p) (v : Fin (q+1)) :
    ((inside e a).toOrderHom v).val = v.val + a.val := rfl

private theorem val_face (i : Fin (n+2)) (v : Fin (n+1)) :
    ((δ i).toOrderHom v).val = skipAt i.val v.val := by
  unfold skipAt
  change (i.succAbove v).val = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem val_interval {l : ℕ} (j : ℕ) (h : j + l ≤ n) (v : Fin (l+1)) :
    ((subinterval j l h).toOrderHom v).val = v.val + j := rfl

local notation "eL" => (by omega : p+1+q = n+1+1)
local notation "eR" => (by omega : p+(q+1) = n+1+1)

private theorem left_faces (e : p+q = n+1) (a : Fin p) (i : Fin (p+2)) (j : Fin (n+2))
    (hi : i.val ≤ a.val) (hj : j.val = i.val) :
    δ i ≫ outside eL a.succ = outside e a ≫ δ j ∧ inside eL a.succ = inside e a ≫ δ j := by
  constructor <;> ext v : 3 <;> apply Fin.ext <;>
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_in,
      val_face, Fin.val_succ] <;> simp only [skipAt, jump] <;> split_ifs <;> omega

private theorem right_faces (e : p+q = n+1) (a : Fin p) (i : Fin (p+2)) (j : Fin (n+2))
    (hi : a.val+1 < i.val) (hj : j.val + 1 = i.val + q) :
    δ i ≫ outside eL a.castSucc = outside e a ≫ δ j ∧
      inside eL a.castSucc = inside e a ≫ δ j := by
  constructor <;> ext v : 3 <;> apply Fin.ext <;>
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_in,
      val_face, Fin.val_castSucc] <;> simp only [skipAt, jump] <;> split_ifs <;> omega

private theorem middle_faces (e : p+q = n+1) (a : Fin p) (i : Fin (q+2)) (j : Fin (n+2))
    (hi : 1 ≤ i.val) (hu : i.val ≤ q) (hj : j.val = a.val + i.val) :
    outside eR a = outside e a ≫ δ j ∧ δ i ≫ inside eR a = inside e a ≫ δ j := by
  constructor <;> ext v : 3 <;> apply Fin.ext <;>
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_in,
      val_face] <;> simp only [skipAt, jump] <;> split_ifs <;> omega

private theorem middle_start (e : p+q = n+1) (a : Fin p) (i : Fin (p+2)) (hi : i.val = a.val+1) :
    δ i ≫ outside eL a.succ = outside eR a ∧
      inside eL a.succ = δ 0 ≫ inside eR a := by
  constructor <;> ext v : 3 <;> apply Fin.ext <;>
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_in,
      val_face, Fin.val_zero, Fin.val_succ] <;> simp only [skipAt, jump] <;> split_ifs <;> omega

private theorem middle_end (e : p+q = n+1) (a : Fin p) (i : Fin (p+2)) (hi : i.val = a.val+1) :
    δ i ≫ outside eL a.castSucc = outside eR a ∧
      inside eL a.castSucc = δ (Fin.last (q+1)) ≫ inside eR a := by
  constructor <;> ext v : 3 <;> apply Fin.ext <;>
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_in,
      val_face, Fin.val_last, Fin.val_castSucc] <;> simp only [skipAt, jump] <;> split_ifs <;> omega

private theorem endpoint_start (h : p+q = n) :
    δ 0 ≫ outside (by omega : p+1+q = n+1) 0 = subinterval q p (by omega : q+p ≤ n) ∧
    inside (by omega : p+1+q = n+1) 0 = subinterval 0 q (by omega : 0+q ≤ n) := by
  constructor
  · ext v : 3
    apply Fin.ext
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_interval,
      val_face, Fin.val_zero]
    simp only [skipAt, jump]
    split_ifs <;> omega
  · rfl

private theorem endpoint_end (h : p+q = n) :
    δ (Fin.last (p+1)) ≫ outside (by omega : p+1+q = n+1) (Fin.last p) =
      subinterval 0 p (by omega : 0+p ≤ n) ∧
    inside (by omega : p+1+q = n+1) (Fin.last p) = subinterval p q h.le := by
  constructor
  · ext v : 3
    apply Fin.ext
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out, val_interval,
      val_face, Fin.val_last]
    simp only [skipAt, jump]
    split_ifs <;> omega
  · rfl

end Faces


section Cancellation

variable {M : Type} [AddCommGroup M]

private theorem blocks {a b c : ℕ} (e : a+b = c) (f : Fin c → M) :
    ∑ i, f i = (∑ i : Fin a, f ⟨i.val, by omega⟩) +
      ∑ i : Fin b, f ⟨a+i.val, by omega⟩ := by
  subst c
  exact Fin.sum_univ_add f

variable (L : Fin (p+1) → Fin (p+2) → M)
  (U : Fin p → Fin (q+2) → M) (D : Fin p → Fin (n+2) → M)

private def low (a : Fin (p+1)) := ∑ i : Fin (a.val+1), L a ⟨i.val, by omega⟩

private def high (a : Fin (p+1)) :=
  ∑ i : Fin (p+1-a.val), L a ⟨a.val+1+i.val, by omega⟩

private theorem high_split (a : Fin p) :
    high L a.castSucc = L a.castSucc ⟨a.val+1, by omega⟩ +
      ∑ i : Fin (p-a.val), L a.castSucc ⟨a.val+1+(1+i.val), by omega⟩ := by
  unfold high
  rw [blocks (by simp only [Fin.val_castSucc]; omega : 1+(p-a.val) = p+1-a.castSucc.val),
    Fintype.sum_unique]
  rfl

private theorem row_cancel (e : p+q = n+1) (a : Fin p)
    (hl : ∀ (i : Fin (p+2)) (j : Fin (n+2)), i.val ≤ a.val → j.val = i.val →
      L a.succ i = -D a j)
    (hr : ∀ (i : Fin (p+2)) (j : Fin (n+2)), a.val+1 < i.val → j.val+1 = i.val+q →
      L a.castSucc i = -D a j)
    (hm : ∀ (i : Fin (q+2)) (j : Fin (n+2)), 1 ≤ i.val → i.val ≤ q →
      j.val = a.val+i.val → U a i = -D a j)
    (hs : ∀ (i : Fin (p+2)), i.val = a.val+1 → L a.succ i = -U a 0)
    (ht : ∀ (i : Fin (p+2)), i.val = a.val+1 → L a.castSucc i = -U a (Fin.last (q+1))) :
    low L a.succ + high L a.castSucc + (∑ i, U a i) + (∑ i, D a i) = 0 := by
  have left (i : Fin (a.val+1)) := hl ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ (by dsimp; omega) rfl
  have right (i : Fin (p-a.val)) := hr ⟨a.val+1+(1+i.val), by omega⟩
    ⟨a.val+1+q+i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have mid (i : Fin q) := hm i.castSucc.succ ⟨a.val+1+i.val, by omega⟩
    (by simp) (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  rw [low, Fin.sum_univ_castSucc, high_split, Fin.sum_univ_succ (U a),
    Fin.sum_univ_castSucc (n := q), blocks (by omega : a.val+1+q+(p-a.val) = n+2) (D a),
    blocks (rfl : a.val+1+q = a.val+1+q)]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, left, right, mid, hs ⟨a.val+1, by omega⟩ rfl,
    ht ⟨a.val+1, by omega⟩ rfl,
    Fin.succ_last, Finset.sum_neg_distrib]
  abel

private theorem cancel_rows
    (h : ∀ a : Fin p, low L a.succ + high L a.castSucc +
      (∑ i, U a i) + (∑ i, D a i) = 0) :
    (∑ a, ∑ i, D a i) + (∑ a, ∑ i, L a i) + (∑ a, ∑ i, U a i) =
      L 0 0 + L (Fin.last p) (Fin.last (p+1)) := by
  have eq (a : Fin (p+1)) : ∑ i, L a i = low L a + high L a :=
    blocks (by omega : a.val+1+(p+1-a.val) = p+2) (L a)
  have start : low L 0 = L 0 0 := by
    unfold low
    rw [blocks (by simp : 1+0 = (0 : Fin (p+1)).val+1), Fintype.sum_unique, Fintype.sum_empty, add_zero]
    rfl
  have finish : high L (Fin.last p) = L (Fin.last p) (Fin.last (p+1)) := by
    unfold high
    rw [blocks (by simp : 1+0 = p+1-(Fin.last p).val), Fintype.sum_unique, Fintype.sum_empty, add_zero]
    rfl
  have hh := Finset.sum_eq_zero (s := Finset.univ) (fun a _ ↦ h a)
  simp only [Finset.sum_add_distrib] at hh
  simp only [eq, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (low L), Fin.sum_univ_castSucc (high L), start, finish]
  conv_rhs => rw [← add_zero (L 0 0 + _), ← hh]
  abel

end Cancellation


section Signs

/-- Sign of the cut with the middle interval starting at vertex `a`. -/
@[expose] def cutSign (p q a : ℕ) : ℤ := (-1 : ℤ)^((p+1)*q+(q+1)*a)

private theorem plus_two (i k : ℕ) : (-1 : ℤ)^(i+2*k) = (-1 : ℤ)^i := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem sign_eq (i j k : ℕ) (h : i+1 = j+2*k) :
    (-1 : ℤ)^i = -(-1 : ℤ)^j := by
  have e := congrArg (fun t : ℕ ↦ (-1 : ℤ)^t) h
  rw [plus_two, pow_succ, mul_neg, mul_one] at e
  rw [← e, neg_neg]

private theorem sign_left (p q a i : ℕ) :
    cutSign (p+1) q (a+1) * (-1 : ℤ)^i = -(cutSign p q a * (-1)^i) := by
  rw [cutSign, cutSign, ← pow_add, ← pow_add]
  apply sign_eq _ _ (q+1)
  ring

private theorem sign_right (p q a i j : ℕ) (h : j+1 = i+q) :
    cutSign (p+1) q a * (-1 : ℤ)^i = -(cutSign p q a * (-1)^j) := by
  rw [cutSign, cutSign, ← pow_add, ← pow_add]
  apply sign_eq _ _ 1
  rw [show (p+1+1)*q = (p+1)*q + q by ring]
  omega

private theorem sign_middle (p q a i : ℕ) :
    (-1 : ℤ)^p * (cutSign p (q+1) a * (-1)^i) = -(cutSign p q a * (-1)^(a+i)) := by
  rw [cutSign, cutSign, ← pow_add, ← pow_add, ← pow_add]
  apply sign_eq _ _ (p+1)
  ring

private theorem sign_start (p q a : ℕ) :
    cutSign (p+1) q (a+1) * (-1 : ℤ)^(a+1) = -((-1)^p * (cutSign p (q+1) a * (-1)^0)) := by
  rw [sign_left, sign_middle]
  simp only [Nat.add_zero, neg_neg, pow_succ, mul_neg, mul_one]

private theorem sign_end (p q a : ℕ) :
    cutSign (p+1) q a * (-1 : ℤ)^(a+1) = -((-1)^p * (cutSign p (q+1) a * (-1)^(q+1))) := by
  rw [sign_middle, neg_neg, cutSign, cutSign, ← pow_add, ← pow_add]
  congr 1
  ring

private theorem sign_first (p q : ℕ) : cutSign (p+1) q 0 * (-1 : ℤ)^0 = (-1 : ℤ)^(p*q) := by
  rw [cutSign, pow_zero, mul_one, show (p+1+1)*q+(q+1)*0 = p*q+2*q by ring, plus_two]

private theorem sign_last (p q : ℕ) : cutSign (p+1) q p * (-1 : ℤ)^(p+1) = -1 := by
  rw [cutSign, ← pow_add, show (p+1+1)*q+(q+1)*p+(p+1) = 1+2*(p*q+q+p) by ring, plus_two, pow_one]

end Signs


variable (A : CosimplicialObject (CommAlgCat.{0} R))

/-- A signed three-interval term. -/
@[expose] def term (e : p+q = n+1) (a : Fin p) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌) :
    A.obj ⦋n⦌ :=
  cutSign p q a.val • ((A.map (outside e a)).hom x * (A.map (inside e a)).hom y)

/-- The word 121, extended to alternating cochains. -/
@[expose] def raw (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌) : A.obj ⦋n⦌ :=
  ∑ a, term A e a x y

section Boundary

private def lterm (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    (a : Fin (p+1)) (i : Fin (p+2)) : A.obj ⦋n+1⦌ :=
  (cutSign (p+1) q a.val * (-1 : ℤ)^i.val) •
    ((A.map (δ i ≫ outside (by omega : p+1+q = n+1+1) a)).hom x *
      (A.map (inside (by omega : p+1+q = n+1+1) a)).hom y)

private def uterm (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    (a : Fin p) (i : Fin (q+2)) : A.obj ⦋n+1⦌ :=
  ((-1 : ℤ)^p * (cutSign p (q+1) a.val * (-1)^i.val)) •
    ((A.map (outside (by omega : p+(q+1) = n+1+1) a)).hom x *
      (A.map (δ i ≫ inside (by omega : p+(q+1) = n+1+1) a)).hom y)

private def dterm (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    (a : Fin p) (j : Fin (n+2)) : A.obj ⦋n+1⦌ :=
  (cutSign p q a.val * (-1 : ℤ)^j.val) •
    ((A.map (outside e a ≫ δ j)).hom x * (A.map (inside e a ≫ δ j)).hom y)

private theorem row (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    (a : Fin p) :
    low (lterm A e x y) a.succ + high (lterm A e x y) a.castSucc +
      (∑ i, uterm A e x y a i) + (∑ j, dterm A e x y a j) = 0 := by
  apply row_cancel _ _ _ e a
  · intro i j hi hj
    obtain ⟨h,g⟩ := left_faces e a i j hi hj
    rw [lterm, dterm, h, g, hj, Fin.val_succ, sign_left, neg_smul]
  · intro i j hi hj
    obtain ⟨h,g⟩ := right_faces e a i j hi hj
    rw [lterm, dterm, h, g, Fin.val_castSucc, sign_right p q _ _ _ hj, neg_smul]
  · intro i j hi hu hj
    obtain ⟨h,g⟩ := middle_faces e a i j hi hu hj
    rw [uterm, dterm, h, g, hj, sign_middle, neg_smul]
  · intro i hi
    obtain ⟨h,g⟩ := middle_start e a i hi
    rw [lterm, uterm, h, g, hi, Fin.val_zero, Fin.val_succ, sign_start, neg_smul]
  · intro i hi
    obtain ⟨h,g⟩ := middle_end e a i hi
    rw [lterm, uterm, h, g, hi, Fin.val_last, Fin.val_castSucc, sign_end, neg_smul]

private theorem comp_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (z : A.obj a) :
    (A.map g).hom ((A.map f).hom z) = (A.map (f ≫ g)).hom z :=
  ConcreteCategory.congr_hom (A.map_comp f g).symm z

private theorem expand_d (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    :
    diagonalDifferential A n (raw A e x y) = ∑ a, ∑ i, dterm A e x y a i := by
  rw [raw, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [diagonalDifferential_apply]
  simp only [term, dterm, map_zsmul, map_mul, comp_apply, ← mul_smul,
    mul_comm (cutSign p q a.val)]

private theorem expand_l (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    :
    raw A (by omega : p+1+q = n+1+1) (diagonalDifferential A p x) y =
      ∑ a, ∑ i, lterm A e x y a i := by
  simp only [raw, term, diagonalDifferential_apply, map_sum, map_zsmul, Finset.sum_mul,
    smul_mul_assoc, Finset.smul_sum, ← mul_smul, comp_apply, lterm]

private theorem expand_u (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    :
    (-1 : ℤ)^p • raw A (by omega : p+(q+1) = n+1+1) x (diagonalDifferential A q y) =
      ∑ a, ∑ i, uterm A e x y a i := by
  simp only [raw, term, diagonalDifferential_apply, map_sum, map_zsmul, Finset.mul_sum,
    mul_smul_comm, Finset.smul_sum, ← mul_smul, comp_apply, uterm]

theorem raw_d (e : p+q = n+1) (x : A.obj ⦋p⦌) (y : A.obj ⦋q⦌)
    :
    diagonalDifferential A n (raw A e x y) +
      raw A (by omega : p+1+q = n+1+1) (diagonalDifferential A p x) y +
      (-1 : ℤ)^p • raw A (by omega : p+(q+1) = n+1+1) x (diagonalDifferential A q y) =
    (-1 : ℤ)^(p*q) • aw A (by omega : q+p = n+1) y x - aw A e x y := by
  rw [expand_d, expand_l A e, expand_u A e, cancel_rows _ _ _ (row A e x y)]
  obtain ⟨h₀, g₀⟩ := endpoint_start e
  obtain ⟨h₁, g₁⟩ := endpoint_end e
  rw [lterm, lterm, h₀, g₀, h₁, g₁, Fin.val_zero, Fin.val_zero, Fin.val_last, Fin.val_last,
    sign_first, sign_last, neg_one_zsmul, aw, aw, sub_eq_add_neg,
    mul_comm ((A.map (subinterval q p (by omega : q+p ≤ n+1))).hom x)]

end Boundary


section Normalized

private def mergeAt (k t : ℕ) := if t ≤ k then t else t-1

private theorem val_codeg (i : Fin (n+1)) (v : Fin (n+2)) :
    ((σ i).toOrderHom v).val = mergeAt i.val v.val := by
  change (i.predAbove v).val = _
  unfold mergeAt
  split
  next h => rw [Fin.predAbove_of_le_castSucc i v h]; rfl
  next h => rw [Fin.predAbove_of_castSucc_lt i v (lt_of_not_ge h)]; rfl

private theorem outside_codeg (e : p+q = n+1+1) (a : Fin p) (t : Fin (n+1))
    (h : ¬ (a.val ≤ t.val ∧ t.val < a.val+q)) (x : normalized A p) :
    (A.map (outside e a ≫ σ t)).hom x.val = 0 := by
  cases p with
  | zero => exact Fin.elim0 a
  | succ p =>
    let v : Fin (p+1) := ⟨if q = 0 then a.val else if t.val < a.val then t.val else t.val+1-q,
      by split_ifs <;> omega⟩
    have he : (outside e a ≫ σ t).toOrderHom v.castSucc =
        (outside e a ≫ σ t).toOrderHom v.succ := by
      apply Fin.ext
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_out,
        val_codeg, Fin.val_castSucc, Fin.val_succ]
      simp only [mergeAt, jump, v]
      split_ifs <;> omega
    obtain ⟨g, hg⟩ := eq_σ_comp_of_not_injective' _ v he
    have hx : (A.map (σ v)).hom x.val = 0 :=
      (mem_cosimplicialNormSubmodule_succ (modules A) p _).mp x.property v
    rw [hg, ← comp_apply, hx, map_zero]

/-- In a degenerate output every summand has a degenerate input. -/
theorem raw_mem (e : p+q = n+1) (x : normalized A p) (y : normalized A q) :
    raw A e x.val y.val ∈ normalized A n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_cosimplicialNormSubmodule_succ (modules A) n _).mpr fun t ↦ ?_
    change (A.map (σ t)).hom (raw A e x.val y.val) = 0
    rw [raw, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [term, map_zsmul, map_mul, comp_apply, comp_apply]
    by_cases h : a.val ≤ t.val ∧ t.val < a.val+q
    · rw [inside, collapse_interval A _ t h.1 h.2 y, mul_zero, smul_zero]
    · rw [outside_codeg A e a t h x, zero_mul, smul_zero]

end Normalized

end CupOne

variable (A : CosimplicialObject (CommAlgCat.{0} R))

open CupOne

/-- The degree `-1` operation of the edge from the identity to the transposition. -/
@[expose] def cupOne (e : p+q = n+1) : normalized A p →ₗ[R] normalized A q →ₗ[R] normalized A n := by
  refine LinearMap.mk₂ R (fun x y ↦ ⟨raw A e x.val y.val, raw_mem A e x y⟩) ?_ ?_ ?_ ?_
  · intro x x' y
    apply Subtype.ext
    simp only [Submodule.coe_add, raw, term, map_add, add_mul, smul_add, Finset.sum_add_distrib]
  · intro c x y
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, raw, term, map_smul, smul_mul_assoc, Finset.smul_sum,
      smul_comm c]
  · intro x y y'
    apply Subtype.ext
    simp only [Submodule.coe_add, raw, term, map_add, mul_add, smul_add, Finset.sum_add_distrib]
  · intro c x y
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, raw, term, map_smul, mul_smul_comm, Finset.smul_sum,
      smul_comm c]

theorem cupOne_val (e : p+q = n+1) (x : normalized A p) (y : normalized A q) :
    (cupOne A e x y).val = raw A e x.val y.val := rfl

theorem cupOne_natural {B : CosimplicialObject (CommAlgCat.{0} R)} (f : A ⟶ B)
    (e : p+q = n+1) (x : normalized A p) (y : normalized A q) :
    normMap f n (cupOne A e x y) = cupOne B e (normMap f p x) (normMap f q y) := by
  apply Subtype.ext
  have h {u v : SimplexCategory} (g : u ⟶ v) (z : A.obj u) :
      (f.app v).hom ((A.map g).hom z) = (B.map g).hom ((f.app u).hom z) :=
    ConcreteCategory.congr_hom (f.naturality g) z
  simp only [normMap_val, cupOne_val, raw, term, map_sum, map_zsmul, map_mul, h]

/-- Differential of the cup-one operation, including both input differentials. -/
theorem cupOne_d (e : p+q = n+1) (x : normalized A p) (y : normalized A q) :
    differential A n (cupOne A e x y) +
      cupOne A (by omega : p+1+q = n+1+1) (differential A p x) y +
      (-1 : ℤ)^p • cupOne A (by omega : p+(q+1) = n+1+1) x (differential A q y) =
    (-1 : ℤ)^(p*q) • product A (by omega : q+p = n+1) y x - product A e x y := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sub, differential_val,
    cupOne_val, product_val]
  exact raw_d A e x.val y.val

section Commutativity

local notation "H(" n ")" => ModuleCat.carrier (HomologicalComplex.homology (Functor.obj (totalization _) A) (n : ℤ))

private theorem products_mod_boundaries (e : p+q = n) (x : normalized A p) (y : normalized A q)
    (hx : differential A p x = 0) (hy : differential A q y = 0) :
    (-1 : ℤ)^(p*q) • residue A n (product A (by omega : q+p = n) y x) =
      residue A n (product A e x y) := by
  cases n with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [Nat.zero_mul, pow_zero, one_zsmul]
    apply congrArg
    apply Subtype.ext
    rw [product_val, product_val, aw, aw, mul_comm]
  | succ n =>
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, residue_zero_iff]
    refine ⟨cupOne A e x y, ?_⟩
    have h := cupOne_d A e x y
    rw [hx, hy, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero, add_zero] at h
    exact h

/-- Graded commutativity on the cohomology of the normalized totalization. -/
theorem cup_comm (e : p+q = n) (a : H(p)) (b : H(q)) :
    cup A e a b = (-1 : ℤ)^(p*q) • cup A (by omega : q+p = n) b a := by
  obtain ⟨x,hx⟩ := representative A p a
  obtain ⟨y,hy⟩ := representative A q b
  apply classInclusion_injective
  rw [map_zsmul, cup_apply A e a b x y hx hy, cup_apply A _ b a y x hy hx]
  exact (products_mod_boundaries A e x y ((represents_iff A p x).mp ⟨a, hx⟩)
    ((represents_iff A q y).mp ⟨b,hy⟩)).symm

end Commutativity

section Edge

open BarrattEccles Equiv

/-- The normalized one-simplex connecting the two orders of the inputs. -/
@[expose] def binaryEdge (R : Type) [CommRing R] : (BE R 2).X 1 :=
  («EΣ» 2).ιNormalizedChainComplex (R := ModuleCat.of R R)
    ((word _ _).symm (fun i ↦ if i = 0 then 1 else swap 0 1)) 1

theorem binaryEdge_boundary (R : Type) [CommRing R] :
    (BE R 2).d 1 0 (binaryEdge R) = vertex R (swap (0 : Fin 2) 1) 1 -
      vertex R (1 : Perm (Fin 2)) 1 := by
  let t := (word (Perm (Fin 2)) (Opposite.op ⦋1⦌)).symm
    (fun i ↦ if i = 0 then 1 else swap 0 1)
  have h₀ : («EΣ» 2).δ 0 t = (word _ _).symm (fun _ ↦ swap 0 1) := by
    apply (word _ _).injective
    funext i
    fin_cases i
    rfl
  have h₁ : («EΣ» 2).δ 1 t = (word _ _).symm (fun _ ↦ 1) := by
    apply (word _ _).injective
    funext i
    fin_cases i
    rfl
  have h := SSet.ιNormalizedChainComplex_d («EΣ» 2) (R := ModuleCat.of R R) t
  rw [Fin.sum_univ_two, h₀, h₁, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul] at h
  exact (ConcreteCategory.congr_hom h 1).trans (sub_eq_add_neg _ _).symm

theorem actionZero_swap (v : Fin 2 → ℕ) (e : v 0 + v 1 = n)
    (x : ∀ i, normalized A (v i)) :
    actionZero A v ((Fin.sum_univ_two v).trans e) (vertex R (swap 0 1) 1) x =
    (-1 : ℤ)^(v 0 * v 1) • product A (by omega : v 1 + v 0 = n) (x 1) (x 0) := by
  have h₀ : offset (swap 0 1) v 0 = v 1 := by simp [offset, Fin.sum_univ_two]
  have h₁ : offset (swap 0 1) v 1 = 0 := by simp [offset]
  have hs : koszul (swap 0 1) v = (-1 : ℤ)^(v 0 * v 1) := by
    simp [koszul, changeSign, Fin.prod_univ_two]
  rw [actionZero_vertex]
  apply Subtype.ext
  rw [vertexOp_val, hs, Fin.prod_univ_two, Submodule.coe_smul_of_tower, product_val,
    aw, mul_comm ((A.map (interval _ _ _ 0)).hom _)]
  simp only [interval, h₀, h₁]

/-- The dg action equation on the edge `(id,(01))`, with arbitrary inputs. -/
theorem binaryEdge_action (v : Fin 2 → ℕ) (e : v 0 + v 1 = n+1)
    (x : ∀ i, normalized A (v i)) :
    differential A n (cupOne A e (x 0) (x 1)) +
      cupOne A (by omega : v 0+1+v 1 = n+1+1) (differential A _ (x 0)) (x 1) +
      (-1 : ℤ)^(v 0) • cupOne A (by omega : v 0+(v 1+1) = n+1+1) (x 0)
        (differential A _ (x 1)) =
    actionZero A v ((Fin.sum_univ_two v).trans e) ((BE R 2).d 1 0 (binaryEdge R)) x := by
  rw [cupOne_d, binaryEdge_boundary]
  erw [map_sub, sub_apply, actionZero_swap A v e, actionZero_binary A v e]

end Edge

section BinaryChains

open BarrattEccles Equiv

local notation "τ" => swap (0 : Fin 2) 1

section

private theorem two_orders (g : Perm (Fin 2)) : g = 1 ∨ g = τ := by
  have h : g 0 ≠ g 1 := g.injective.ne (by decide)
  rcases show g 0 = 0 ∨ g 0 = 1 by omega with h₀ | h₀
  · left
    have h₁ : g 1 = 1 := by omega
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · right
    have h₁ : g 1 = 0 := by omega
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁

private theorem τ_ne : τ ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp at this

private def forward : («EΣ» 2).nonDegenerate 1 :=
  ⟨(word _ _).symm (fun i ↦ if i = 0 then 1 else τ), by
    apply ((«EΣ» 2).mem_nonDegenerate_iff_notMem_degenerate _).mpr
    erw [SSet.degenerate_eq_iUnion_range_σ (n := 0)]
    rintro ⟨_,⟨i,rfl⟩,y,h⟩
    fin_cases i
    have h₀ := congrFun (congrArg (word _ _) h) 0
    have h₁ := congrFun (congrArg (word _ _) h) 1
    exact τ_ne (h₁.symm.trans h₀)⟩

private theorem edge_cases (t : («EΣ» 2).nonDegenerate 1) :
    t = forward ∨ t = actND τ forward := by
  have hne : word _ _ t.val 0 ≠ word _ _ t.val 1 := by
    intro he
    apply ((«EΣ» 2).mem_nonDegenerate_iff_notMem_degenerate _).mp t.property
    let y := (word (Perm (Fin 2)) (Opposite.op ⦋0⦌)).symm (fun _ ↦ word _ _ t.val 0)
    have h : t.val = («EΣ» 2).σ 0 y := by
      apply (word _ _).injective
      funext i
      fin_cases i
      · rfl
      · exact he.symm
    rw [h]
    exact SSet.σ_mem_degenerate _ _ _
  rcases two_orders (word _ _ t.val 0) with h₀|h₀ <;>
    rcases two_orders (word _ _ t.val 1) with h₁|h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · left
    apply Subtype.ext
    apply (word _ _).injective
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · right
    apply Subtype.ext
    apply (word _ _).injective
    funext i
    fin_cases i
    · exact h₀.trans (one_mul τ).symm
    · exact h₁.trans (show τ * τ = 1 by simp).symm
  · exact (hne (h₀.trans h₁.symm)).elim

private theorem induction_edge {P : (BE R 2).X 1 → Prop}
    (hz : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (hsmul : ∀ (c : R) a, P a → P (c • a))
    (hf : P (binaryEdge R)) (hr : P ((dgAct R τ).f 1 (binaryEdge R)))
    (a : (BE R 2).X 1) : P a := by
  obtain ⟨a,rfl⟩ := (simplexCoordinates R 2 1).symm.surjective a
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact hz
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | single t c =>
    rw [← simplexCoordinates_generator, LinearEquiv.symm_apply_apply]
    have hc : generator R t c = c • generator R t 1 := by
      apply (simplexCoordinates R 2 1).injective
      rw [map_smul, simplexCoordinates_generator, simplexCoordinates_generator,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc]
    apply hsmul
    rcases edge_cases t with rfl|rfl
    · exact hf
    · rw [← generator_act]
      exact hr

end

/-- The arity-two action in homological degree one, linear in the chain
and in each input. The two possible orders give the words 121 and 212. -/
@[expose] def actionOne (e : p+q = n+1) :
    (BE R 2).X 1 →ₗ[R] normalized A p →ₗ[R] normalized A q →ₗ[R] normalized A n :=
  (Finsupp.linearCombination R (fun t : («EΣ» 2).nonDegenerate 1 ↦
    if first t = 1 then cupOne A e else
      (-1 : ℤ)^(p*q) • (cupOne A (by omega : q+p = n+1)).flip)).comp
        (simplexCoordinates R 2 1).toLinearMap

theorem actionOne_edge (e : p+q = n+1) :
    actionOne A e (binaryEdge R) = cupOne A e := by
  change actionOne A e (generator R forward 1) = _
  rw [actionOne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, simplexCoordinates_generator,
    Finsupp.linearCombination_single, one_smul, ite_eq_left (show first forward = 1 by rfl)]

theorem actionOne_reverse (e : p+q = n+1) :
    actionOne A e ((dgAct R τ).f 1 (binaryEdge R)) =
      (-1 : ℤ)^(p*q) • (cupOne A (by omega : q+p = n+1)).flip := by
  change actionOne A e ((dgAct R τ).f 1 (generator R forward 1)) = _
  rw [generator_act, actionOne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    simplexCoordinates_generator, Finsupp.linearCombination_single, one_smul,
    first_act, show first forward = 1 by rfl, one_mul, ite_eq_right τ_ne]


theorem actionOne_natural {B : CosimplicialObject (CommAlgCat.{0} R)} (f : A ⟶ B)
    (e : p+q = n+1) (a : (BE R 2).X 1) (x : normalized A p) (y : normalized A q) :
    normMap f n (actionOne A e a x y) = actionOne B e a (normMap f p x) (normMap f q y) := by
  induction a using induction_edge with
  | hz => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hf => rw [actionOne_edge, actionOne_edge, cupOne_natural]
  | hr => simp only [actionOne_reverse, LinearMap.smul_apply, LinearMap.flip_apply, map_zsmul,
      cupOne_natural]

section

private theorem sign_square (p q : ℕ) : (-1 : ℤ)^(p*q) * (-1)^(q*p) = 1 := by
  rw [Nat.mul_comm q, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

private theorem double_swap (a : (BE R 2).X 1) :
    (dgAct R τ).f 1 ((dgAct R τ).f 1 a) = a := by
  change ((dgAct R τ ≫ dgAct R τ).f 1) a = a
  rw [dgAct_mul, show τ * τ = 1 by simp, dgAct_one]
  rfl

end

/-- Equivariance for the generator of the symmetric group on two letters. -/
theorem actionOne_swap (e : p+q = n+1) (a : (BE R 2).X 1) (x : normalized A p)
    (y : normalized A q) :
    actionOne A e ((dgAct R τ).f 1 a) x y =
      (-1 : ℤ)^(p*q) • actionOne A (by omega : q+p = n+1) a y x := by
  induction a using induction_edge with
  | hz => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, smul_add]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_comm c]
  | hf => simp only [actionOne_reverse, actionOne_edge, LinearMap.smul_apply, LinearMap.flip_apply]
  | hr =>
    rw [double_swap, actionOne_edge, actionOne_reverse, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, smul_smul, sign_square, one_zsmul]

section

private theorem reverse_boundary (R : Type) [CommRing R] :
    (BE R 2).d 1 0 ((dgAct R τ).f 1 (binaryEdge R)) = -((BE R 2).d 1 0 (binaryEdge R)) := by
  have hv (g : Perm (Fin 2)) : (dgAct R τ).f 0 (vertex R g 1) = vertex R (g * τ) 1 :=
    ConcreteCategory.congr_hom (vertex_push R g (· * τ)) 1
  refine (ConcreteCategory.congr_hom ((dgAct R τ).comm 1 0) (binaryEdge R)).trans ?_
  rw [ConcreteCategory.comp_apply, binaryEdge_boundary]
  erw [map_sub, hv, hv, one_mul, show τ * τ = 1 by simp, neg_sub]

private theorem reverse_d (e : p+q = n+1) (x : normalized A p) (y : normalized A q) :
    differential A n (actionOne A e ((dgAct R τ).f 1 (binaryEdge R)) x y) +
      actionOne A (by omega : p+1+q = n+1+1) ((dgAct R τ).f 1 (binaryEdge R))
        (differential A p x) y +
      (-1 : ℤ)^p • actionOne A (by omega : p+(q+1) = n+1+1) ((dgAct R τ).f 1 (binaryEdge R))
        x (differential A q y) =
    -((-1 : ℤ)^(p*q) • product A (by omega : q+p = n+1) y x - product A e x y) := by
  have h := congrArg (fun z ↦ (-1 : ℤ)^(p*q) • z) (cupOne_d A (by omega : q+p = n+1) y x)
  have hs : (-1 : ℤ)^p * (-1)^(p*(q+1)) = (-1)^(p*q) := by
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_left_comm, ← pow_two, ← pow_mul,
      Nat.mul_comm p 2, pow_mul]
    simp
  simp only [smul_add, smul_sub, smul_smul, sign_square, one_zsmul] at h
  simp only [actionOne_reverse, LinearMap.smul_apply, LinearMap.flip_apply, map_zsmul,
    smul_smul, hs, Nat.add_mul, Nat.one_mul, pow_add, neg_sub]
  rw [add_right_comm]
  exact h

end

/-- The chain map equation on the entire degree-one module in arity two. -/
theorem actionOne_d (v : Fin 2 → ℕ) (e : v 0 + v 1 = n+1)
    (a : (BE R 2).X 1) (x : ∀ i, normalized A (v i)) :
    differential A n (actionOne A e a (x 0) (x 1)) +
      actionOne A (by omega : v 0+1+v 1 = n+1+1) a (differential A _ (x 0)) (x 1) +
      (-1 : ℤ)^(v 0) • actionOne A (by omega : v 0+(v 1+1) = n+1+1) a
        (x 0) (differential A _ (x 1)) =
    actionZero A v ((Fin.sum_univ_two v).trans e) ((BE R 2).d 1 0 a) x := by
  induction a using induction_edge with
  | hz => simp
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, add_apply, smul_add, ← ha, ← hb]
    abel
  | hsmul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, smul_apply, ← ha, smul_add,
      smul_comm c]
  | hf =>
    simp only [actionOne_edge]
    exact binaryEdge_action A v e x
  | hr =>
    rw [reverse_boundary, map_neg, _root_.neg_apply, ← binaryEdge_action A v e x,
      cupOne_d]
    exact reverse_d A e (x 0) (x 1)

section

private theorem cupOne_empty (e : p+q = n+1) (h : p = 0 ∨ q = 0)
    (x : normalized A p) (y : normalized A q) : cupOne A e x y = 0 := by
  apply Subtype.ext
  rw [cupOne_val, raw, Submodule.coe_zero]
  apply Finset.sum_eq_zero
  intro a _
  rcases h with rfl|rfl
  · exact Fin.elim0 a
  rw [Nat.add_zero] at e
  subst p
  have he : outside (by omega : n+1+0 = n+1) a = σ a := by
    ext i : 3
    apply Fin.ext
    rw [val_out, val_codeg]
    simp only [jump, mergeAt, Nat.add_zero]
  have hx : (A.map (σ a)).hom x.val = 0 :=
    (mem_cosimplicialNormSubmodule_succ (modules A) n _).mp x.property a
  rw [term, he, hx, zero_mul, smul_zero]

end

/-- No degree-one binary operation survives an input in degree zero. -/
theorem actionOne_empty (e : p+q = n+1) (h : p = 0 ∨ q = 0) (a : (BE R 2).X 1)
    (x : normalized A p) (y : normalized A q) : actionOne A e a x y = 0 := by
  induction a using induction_edge with
  | hz => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]
  | hf => rw [actionOne_edge, cupOne_empty A e h]
  | hr => rw [actionOne_reverse, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      cupOne_empty A _ h.symm, smul_zero]

/-- The remaining chain equation when both inputs have degree zero.
The term from differentiating the output vanishes in negative degree. -/
theorem actionOne_d_zero (a : (BE R 2).X 1) (x : Fin 2 → normalized A 0) :
    actionOne A (rfl : 1+0 = 0+1) a (differential A 0 (x 0)) (x 1) +
      actionOne A (rfl : 0+1 = 0+1) a (x 0) (differential A 0 (x 1)) =
    actionZero A (fun _ : Fin 2 ↦ 0) (by simp : ∑ _ : Fin 2, 0 = (0 : ℕ)) ((BE R 2).d 1 0 a) x := by
  rw [actionOne_empty A _ (.inr rfl), actionOne_empty A _ (.inl rfl), add_zero]
  have he : actionZero A (fun _ : Fin 2 ↦ 0) (by simp : ∑ _ : Fin 2, 0 = (0 : ℕ))
      ((BE R 2).d 1 0 (binaryEdge R)) x = 0 := by
    let v : Fin 2 → ℕ := fun _ ↦ 0
    rw [binaryEdge_boundary]
    erw [map_sub, sub_apply, actionZero_swap A v (rfl : v 0 + v 1 = 0),
      actionZero_binary A v (rfl : v 0 + v 1 = 0)]
    rw [show v 0 * v 1 = 0 by rfl, pow_zero, one_zsmul, sub_eq_zero]
    apply Subtype.ext
    rw [product_val, product_val, aw, aw, mul_comm]
  induction a using induction_edge with
  | hz => simp
  | hadd a b ha hb => rw [map_add, map_add, add_apply, ← ha, ← hb, add_zero]
  | hsmul c a ha => rw [map_smul, map_smul, smul_apply, ← ha, smul_zero]
  | hf => exact he.symm
  | hr => rw [reverse_boundary, map_neg, _root_.neg_apply, he, neg_zero]

end BinaryChains

end Masullo.Complete.EInfinity
