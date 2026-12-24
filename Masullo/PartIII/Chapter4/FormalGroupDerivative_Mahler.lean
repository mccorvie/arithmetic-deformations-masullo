module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
import Masullo.PartIII.Chapter4.FormalGroupDerivative_Mahler_Imports

/-! Adic evaluation of functions of a nonnegative integer.

The operators `B j` satisfy the recursion for `n.choose j`. Finite differences
recover the coefficients of a binomial polynomial, so uniform congruence of
polynomials implies congruence of their evaluations. For a function periodic
modulo `I^n` with period `p^t`, all differences of order at least `n*p^t`
vanish modulo `I^n`. This gives the approximations needed for the weight
projections in Complete (III.4.1.2.3–4), pp. 305–306. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open scoped Pointwise
open Finset

variable {S A : Type*} [CommRing S] [Ring A] [Algebra S A]

/-- Divided falling factorials of one endomorphism. -/
public structure BinomialSystem (S A : Type*) [CommRing S] [Ring A] [Algebra S A] where
  B : ℕ → A
  zero : B 0 = 1
  step : ∀ j, B j * B 1 = ((j+1 : ℕ) : S) • B (j+1) + (j : S) • B j
  torsionS : ∀ j : ℕ, j ≠ 0 → IsSMulRegular S (j : S)
  torsion : ∀ j : ℕ, j ≠ 0 → IsSMulRegular A (j : S)

namespace BinomialSystem
variable (E : BinomialSystem S A)

@[expose] public def bin (S : Type*) [CommRing S] (j n : ℕ) : S := n.choose j
private def dif (f : ℕ → S) (j : ℕ) := (fwdDiff 1)^[j] f 0
private def Poly (f : ℕ → S) (a : A) : Prop :=
  ∃ N, ∀ n : ℕ, N ≤ n →
    f = ∑ j ∈ range n, dif f j • bin S j ∧ a = ∑ j ∈ range n, dif f j • E.B j

variable {E} {f g : ℕ → S} {a b : A}

private theorem poly_bin (E : BinomialSystem S A) (j : ℕ) : E.Poly (bin S j) (E.B j) := by
  refine ⟨j+1,fun n hn ↦ ?_⟩
  have he (k : ℕ) : dif (bin S j) k = if k = j then 1 else 0 :=
    fwdDiff_iter_choose_zero j k
  simp only [he, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_range.mpr hn, ite_true,
    and_self]

private theorem Poly.add (u : E.Poly f a) (v : E.Poly g b) : E.Poly (f+g) (a+b) := by
  obtain ⟨m,hm⟩ := u
  obtain ⟨l,hl⟩ := v
  refine ⟨max m l,fun n hn ↦ ?_⟩
  have h (j : ℕ) : dif (f+g) j = dif f j + dif g j := by
    simp only [dif, fwdDiff_iter_add, Pi.add_apply]
  simp only [h, add_smul, sum_add_distrib]
  obtain ⟨h₁,h₂⟩ := hm n (le_of_max_le_left hn)
  obtain ⟨h₃,h₄⟩ := hl n (le_of_max_le_right hn)
  exact ⟨congrArg₂ (· + ·) h₁ h₃, congrArg₂ (· + ·) h₂ h₄⟩

private theorem Poly.smul (u : E.Poly f a) (r : S) : E.Poly (r • f) (r • a) := by
  obtain ⟨m,hm⟩ := u
  refine ⟨m,fun n hn ↦ ?_⟩
  have he (j : ℕ) : dif (r • f) j = r * dif f j := by
    simp only [dif, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  simp only [he, mul_smul, ← Finset.smul_sum]
  exact ⟨congrArg (r • ·) (hm n hn).1,congrArg (r • ·) (hm n hn).2⟩

private theorem poly_sum {ι : Type*} (u : Finset ι) {F : ι → ℕ → S} {T : ι → A}
    (h : ∀ i, E.Poly (F i) (T i)) : E.Poly (∑ i ∈ u, F i) (∑ i ∈ u, T i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    simpa only [zero_smul] using (poly_bin E 0).smul (0 : S)
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

private theorem poly_div {j : ℕ} (hj : j ≠ 0)
    (u : E.Poly ((j : S) • f) ((j : S) • a)) : E.Poly f a := by
  obtain ⟨m,hm⟩ := u
  refine ⟨m,fun n hn ↦ ?_⟩
  have he (i : ℕ) : dif ((j : S) • f) i = (j : S) * dif f i := by
    simp only [dif, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  have h := hm n hn
  simp only [he, mul_smul, ← Finset.smul_sum] at h
  exact ⟨IsSMulRegular.pi (fun _ ↦ E.torsionS j hj) h.1,E.torsion j hj h.2⟩

private theorem bin_step (j : ℕ) :
    bin S j * bin S 1 = ((j+1 : ℕ) : S) • bin S (j+1) + (j : S) • bin S j := by
  funext n
  simp only [Pi.mul_apply,bin,Nat.choose_one_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he := Nat.add_one_mul_choose_eq n j
  rw [Nat.choose_succ_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul] at he
  have h : n.choose j * n = (j+1) * n.choose (j+1) + j * n.choose j := by
    rw [Nat.mul_comm (j+1), Nat.mul_comm j, Nat.mul_comm _ n]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_one j] at he
    omega
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using congrArg (Nat.cast (R := S)) h

private theorem Poly.euler (u : E.Poly f a) : E.Poly (f * bin S 1) (a * E.B 1) := by
  obtain ⟨m,hm⟩ := u
  obtain ⟨hf,ha⟩ := hm m le_rfl
  rw [hf, ha, Finset.sum_mul, Finset.sum_mul]
  apply poly_sum
  intro j
  rw [smul_mul_assoc, smul_mul_assoc, E.step, bin_step]
  exact (((poly_bin E (j+1)).smul _) |>.add ((poly_bin E j).smul _)).smul _

private theorem Poly.mul_bin (u : E.Poly f a) (j : ℕ) : E.Poly (f * bin S j) (a * E.B j) := by
  induction j with
  | zero =>
    rw [E.zero, mul_one, show bin S 0 = 1 by ext; simp only [bin,Nat.choose_zero_right,
      Nat.cast_one,Pi.one_apply], mul_one]
    exact u
  | succ j ih =>
    have h := ih.euler.add (ih.smul (-(j : S)))
    rw [mul_assoc, mul_assoc, bin_step, E.step, mul_add, mul_add, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, neg_smul, neg_smul, add_neg_cancel_right,
      add_neg_cancel_right] at h
    exact poly_div j.succ_ne_zero h

private theorem Poly.mul (u : E.Poly f a) (v : E.Poly g b) : E.Poly (f * g) (a * b) := by
  obtain ⟨m,hm⟩ := v
  obtain ⟨hg,hb⟩ := hm m le_rfl
  rw [hg, hb, Finset.mul_sum, Finset.mul_sum]
  apply poly_sum
  intro j
  rw [mul_smul_comm, mul_smul_comm]
  exact (u.mul_bin j).smul _

variable {I : Ideal S}

private theorem dif_congr (h : ∀ x, f x ≡ g x [SMOD I]) (j : ℕ) :
    dif f j ≡ dif g j [SMOD I] := by
  rw [dif,dif, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  exact SModEq.sum fun _ _ ↦ (h _).zsmul _

private theorem mul_congr {x y : A}
    (h : a ≡ b [SMOD I • (⊤ : Submodule S A)]) (k : x ≡ y [SMOD I • (⊤ : Submodule S A)]) :
    a*x ≡ b*y [SMOD I • (⊤ : Submodule S A)] := by
  have aux (L : A →ₗ[S] A) : (I • (⊤ : Submodule S A)).map L ≤ I • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact ((h.map (LinearMap.mulRight S x)).mono (aux _)).trans
    ((k.map (LinearMap.mulLeft S b)).mono (aux _))

private theorem Poly.congr (u : E.Poly f a) (v : E.Poly g b) (h : ∀ x, f x ≡ g x [SMOD I]) :
    a ≡ b [SMOD I • (⊤ : Submodule S A)] := by
  obtain ⟨m,hm⟩ := u
  obtain ⟨n,hn⟩ := v
  rw [(hm _ (le_max_left m n)).2, (hn _ (le_max_right m n)).2]
  apply SModEq.sum
  intro j _
  rw [SModEq.sub_mem, ← sub_smul]
  exact Submodule.smul_mem_smul (SModEq.sub_mem.mp (dif_congr h j)) Submodule.mem_top

/-- Joint adic closure of the graph of finite binomial expansions. -/
public def Eval (E : BinomialSystem S A) (I : Ideal S) (f : ℕ → S) (a : A) : Prop :=
  ∀ n : ℕ, ∃ g b, E.Poly g b ∧ (∀ x, f x ≡ g x [SMOD I^n]) ∧
    a ≡ b [SMOD I^n • (⊤ : Submodule S A)]

private theorem Poly.eval (u : E.Poly f a) : E.Eval I f a :=
  fun _ ↦ ⟨_,_,u,fun _ ↦ SModEq.rfl,SModEq.rfl⟩

public theorem eval_bin (E : BinomialSystem S A) (I : Ideal S) (j : ℕ) :
    E.Eval I (bin S j) (E.B j) := (poly_bin E j).eval

public theorem eval_one (E : BinomialSystem S A) (I : Ideal S) :
    E.Eval I 1 1 := by
  simpa only [E.zero, show bin S 0 = 1 by ext; simp only [bin,Nat.choose_zero_right,
    Nat.cast_one,Pi.one_apply]] using E.eval_bin I 0

public theorem Eval.add (u : E.Eval I f a) (v : E.Eval I g b) : E.Eval I (f+g) (a+b) := by
  intro n
  obtain ⟨_,_,hu,hf,ha⟩ := u n
  obtain ⟨_,_,hv,hg,hb⟩ := v n
  exact ⟨_,_,hu.add hv,fun x ↦ (hf x).add (hg x), ha.add hb⟩

public theorem Eval.smul (u : E.Eval I f a) (r : S) : E.Eval I (r • f) (r • a) := by
  intro n
  obtain ⟨_,_,hu,hf,ha⟩ := u n
  exact ⟨_,_,hu.smul r,fun x ↦ (hf x).smul r, ha.smul r⟩

public theorem Eval.sub (u : E.Eval I f a) (v : E.Eval I g b) : E.Eval I (f-g) (a-b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using u.add (v.smul (-1))

public theorem Eval.mul (u : E.Eval I f a) (v : E.Eval I g b) : E.Eval I (f*g) (a*b) := by
  intro n
  obtain ⟨_,_,hu,hf,ha⟩ := u n
  obtain ⟨_,_,hv,hg,hb⟩ := v n
  exact ⟨_,_,hu.mul hv,fun x ↦ (hf x).mul (hg x), mul_congr ha hb⟩

public theorem Eval.pow (u : E.Eval I f a) (n : ℕ) : E.Eval I (f^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact E.eval_one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul u

public theorem Eval.congr (u : E.Eval I f a) (v : E.Eval I g b)
    {n : ℕ} (h : ∀ x, f x ≡ g x [SMOD I^n]) :
    a ≡ b [SMOD I^n • (⊤ : Submodule S A)] := by
  obtain ⟨_,_,hu,hf,ha⟩ := u n
  obtain ⟨_,_,hv,hg,hb⟩ := v n
  exact ha.trans ((hu.congr hv (fun x ↦ (hf x).symm.trans ((h x).trans (hg x)))).trans hb.symm)

public theorem Eval.eq [IsHausdorff I A] (u : E.Eval I f a) (v : E.Eval I g b)
    (h : ∀ x, f x = g x) : a = b := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  exact fun _ ↦ u.congr v (fun x ↦ by rw [h])

private theorem approximated [IsPrecomplete I A]
    (h : ∀ n : ℕ, ∃ g b, E.Poly g b ∧ ∀ x, f x ≡ g x [SMOD I^n]) :
    ∃ a, E.Eval I f a := by
  choose g b hb hg using h
  have hc {m n : ℕ} (hm : m ≤ n) :
      b m ≡ b n [SMOD I^m • (⊤ : Submodule S A)] :=
    (hb m).congr (hb n) fun x ↦ (hg m x).symm.trans ((hg n x).mono (Ideal.pow_le_pow_right hm))
  obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) b hc
  exact ⟨a,fun n ↦ ⟨g n,b n,hb n,hg n,(ha n).symm⟩⟩

private theorem period_decay {p t n : ℕ} (hp : p.Prime) (hi : (p : S) ∈ I)
    (h : ∀ x, f (x+p^t) ≡ f x [SMOD I^n]) (m : ℕ) (hm : m ≤ n)
    (j : ℕ) (hj : m*p^t ≤ j) (x : ℕ) : (fwdDiff 1)^[j] f x ∈ I^m := by
  induction m generalizing j x with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    let q := p^t
    have hq : 0 < q := pow_pos hp.pos _
    rw [Nat.succ_mul] at hj
    let k := j-q
    have hk : m*q ≤ k := Nat.le_sub_of_add_le hj
    have hj' : j = q+k := (Nat.add_sub_of_le (by omega : q ≤ j)).symm
    let g := (fwdDiff 1)^[k] f
    have hg : g (x+q) ≡ g x [SMOD I^(m+1)] := by
      apply SModEq.mono (Ideal.pow_le_pow_right hm)
      rw [show g (x+q) = (fwdDiff 1)^[k] (fun z ↦ f (z+q)) x from
        (fwdDiff_iter_comp_add 1 f q k x).symm, show g x = (fwdDiff 1)^[k] f x from rfl,
        fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      exact SModEq.sum fun _ _ ↦ (h _).zsmul _
    have hn := shift_eq_sum_fwdDiff_iter 1 g q x
    rw [smul_eq_mul, mul_one, sum_range_succ, Nat.choose_self, one_smul] at hn
    have hl : ∑ i ∈ range q, q.choose i • (fwdDiff 1)^[i] g x ≡
        ∑ i ∈ range q, (if i = 0 then g x else 0) [SMOD I^(m+1)] := by
      apply SModEq.sum
      intro i hi'
      by_cases he : i = 0
      · subst i
        rw [Nat.choose_zero_right, one_smul, ite_eq_left rfl]
        exact SModEq.rfl
      rw [ite_eq_right he, SModEq.sub_mem, sub_zero, pow_succ', nsmul_eq_mul]
      apply Ideal.mul_mem_mul
      · have hd := hp.dvd_choose_pow he (Finset.mem_range.mp hi').ne
        exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hd) hi
      · rw [show (fwdDiff 1)^[i] g x = (fwdDiff 1)^[i+k] f x from
          (Function.iterate_add_apply (fwdDiff 1) i k f ▸ rfl)]
        exact ih (by omega) _ (hk.trans (Nat.le_add_left _ _)) x
    rw [sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hq)] at hl
    rw [hj', Function.iterate_add_apply]
    change (fwdDiff 1)^[q] g x ∈ I^(m+1)
    have he := SModEq.sub_mem.mp (hg.trans hl.symm)
    rw [hn,add_sub_cancel_left] at he
    exact he

private theorem trunc_apply (f : ℕ → S) (m x : ℕ) (hx : x < m) :
    (∑ j ∈ range m, dif f j • bin S j) x = f x := by
  have h := shift_eq_sum_fwdDiff_iter 1 f x 0
  rw [zero_add, smul_eq_mul,mul_one] at h
  erw [Finset.sum_apply, ← sum_subset (range_mono (show x+1 ≤ m from hx))]
  · simpa only [Pi.smul_apply, smul_eq_mul,dif,bin,nsmul_eq_mul,mul_comm] using h.symm
  · intro i _ hi
    have hl : x < i := Nat.le_of_not_gt (mt mem_range.mpr hi)
    rw [Pi.smul_apply, bin, Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, smul_zero]

/-- The evaluated functions can be constructed whenever the reductions
at every precision are periodic with prime power period. -/
public theorem exists_eval (E : BinomialSystem S A) [IsPrecomplete I A]
    {p : ℕ} (hp : p.Prime) (hi : (p : S) ∈ I)
    (h : ∀ n : ℕ, ∃ t : ℕ, ∀ x, f (x+p^t) ≡ f x [SMOD I^n]) :
    ∃ a, E.Eval I f a := by
  apply approximated
  intro n
  obtain ⟨t,ht⟩ := h n
  let u := n*p^t
  refine ⟨_,_,poly_sum (range u) (fun i ↦ (poly_bin E i).smul (dif f i)),fun x ↦ ?_⟩
  let m := max u (x+1)
  have hm : u ≤ m := le_max_left _ _
  rw [← trunc_apply f m x (show x+1 ≤ m from le_max_right _ _), ← sum_range_add_sum_Ico _ hm,
    Pi.add_apply, SModEq.sub_mem, add_sub_cancel_left]
  erw [Finset.sum_apply]
  refine Submodule.sum_mem _ (fun j hj ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (period_decay hp hi ht n le_rfl j (mem_Ico.mp hj).1 0)

public theorem Eval.commutes [IsHausdorff I A] (u : E.Eval I f a)
    {z : A} (hz : ∀ j, z * E.B j = E.B j * z) : z*a = a*z := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  obtain ⟨g,b,⟨m,hm⟩,_,ha⟩ := u n
  have he : z*b = b*z := by
    rw [(hm m le_rfl).2, Finset.sum_mul, Finset.mul_sum]
    simp only [mul_smul_comm, smul_mul_assoc, hz]
  apply (mul_congr (SModEq.refl z) ha).trans
  rw [he]
  exact mul_congr ha.symm SModEq.rfl

private theorem Poly.shift {z : A} (u : E.Poly f a)
    (hz : ∀ j, E.B (j+1) * z = z * (E.B (j+1) + E.B j)) :
    ∃ b, E.Poly (fun x ↦ f (x+1)) b ∧ a*z = z*b := by
  have he (i : ℕ) : ∃ b, E.Poly (fun x ↦ bin S i (x+1)) b ∧ E.B i * z = z*b := by
    cases i with
    | zero =>
      rw [show (fun x ↦ bin S 0 (x+1)) = bin S 0 by ext; simp only [bin,Nat.choose_zero_right]]
      exact ⟨_,poly_bin E 0,by rw [E.zero,one_mul,mul_one]⟩
    | succ i =>
      have h : (fun x ↦ bin S (i+1) (x+1)) = bin S (i+1) + bin S i := by
        ext n
        simp only [Pi.add_apply, bin,Nat.choose_succ_succ',Nat.cast_add,add_comm]
      rw [h]
      exact ⟨_,(poly_bin E _).add (poly_bin E _),hz i⟩
  choose b hb hb' using he
  obtain ⟨m,hm⟩ := u
  obtain ⟨hf,ha⟩ := hm m le_rfl
  have h : (fun x ↦ f (x+1)) =
      ∑ i ∈ range m, dif f i • (fun x ↦ bin S i (x+1)) := by
    ext n
    exact (congrFun hf (n+1)).trans (by simp only [Finset.sum_apply,Pi.smul_apply])
  rw [h]
  refine ⟨_,poly_sum _ (fun i ↦ (hb i).smul (dif f i)),?_⟩
  rw [ha, Finset.sum_mul, Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, hb']

public theorem Eval.shift [IsHausdorff I A] {z : A} (u : E.Eval I f a)
    (v : E.Eval I g b) (hg : ∀ x, g x = f (x+1))
    (hz : ∀ j, E.B (j+1) * z = z * (E.B (j+1) + E.B j)) : a*z = z*b := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  obtain ⟨f',a',u',hf,ha⟩ := u n
  obtain ⟨b',v',he⟩ := u'.shift hz
  apply (mul_congr ha (SModEq.refl z)).trans
  rw [he]
  exact mul_congr SModEq.rfl (v'.eval.congr v fun x ↦ (hg x).symm ▸ (hf _).symm)

private theorem terms_congr {C : ℕ → A} {m n : ℕ} (hm : m ≤ n)
    (h : ∀ x, f x ≡ g x [SMOD I]) (hf : ∀ j ≥ m, dif f j = 0) :
    (∑ j ∈ range m, dif f j • C j) ≡ ∑ j ∈ range n, dif g j • C j
      [SMOD I • (⊤ : Submodule S A)] := by
  rw [sum_subset (range_mono hm) (f := fun j ↦ dif f j • C j) (fun i _ hi ↦ by
    rw [hf _ (Nat.le_of_not_gt (mt mem_range.mpr hi)),zero_smul])]
  refine SModEq.sum (fun j _ ↦ ?_)
  rw [SModEq.sub_mem, ← sub_smul]
  exact Submodule.smul_mem_smul (SModEq.sub_mem.mp (dif_congr h j)) Submodule.mem_top

private theorem poly_tail {N : ℕ} (h : f = ∑ j ∈ range N, dif f j • bin S j) :
    ∀ j ≥ N, dif f j = 0 := by
  intro j hj
  have ho := congrArg (fun g ↦ dif g j) h
  refine ho.trans ?_
  simp only [dif, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply,
    Pi.smul_apply]
  refine sum_eq_zero fun i hi ↦ ?_
  have he : (fwdDiff 1)^[j] (bin S i) 0 = if j = i then 1 else 0 :=
    fwdDiff_iter_choose_zero i j
  rw [he, ite_eq_right (ne_of_gt (lt_of_lt_of_le (mem_range.mp hi) hj)),smul_zero]

/-- Factor a common left divisor out of the positive binomial terms. The
quotients of the approximations converge by the same difference bounds,
so there is no closed-image hypothesis on multiplication by `z`. -/
public theorem Eval.divisible [IsAdicComplete I A] (u : E.Eval I f a)
    (hf : f 0 = 0) {z : A} (hz : ∀ j, j ≠ 0 → ∃ b, E.B j = z*b) : ∃ b, a = z*b := by
  have hC (j : ℕ) : ∃ b, j ≠ 0 → E.B j = z*b := by
    by_cases hj : j = 0
    · exact ⟨0,fun he ↦ (he hj).elim⟩
    exact (hz j hj).imp fun _ h _ ↦ h
  choose C hC using hC
  choose g x hx hg hu using u
  choose N hN using hx
  let y (n : ℕ) := ∑ j ∈ range (N n), dif (g n) j • C j
  have hy {m n : ℕ} (hm : m ≤ n) : y m ≡ y n [SMOD I^m • (⊤ : Submodule S A)] := by
    have he (i : ℕ) := (hg m i).symm.trans ((hg n i).mono (Ideal.pow_le_pow_right hm))
    rcases le_total (N m) (N n) with h|h
    · exact terms_congr h he (poly_tail (hN m _ le_rfl).1)
    · exact (terms_congr h (fun i ↦ (he i).symm) (poly_tail (hN n _ le_rfl).1)).symm
  obtain ⟨b,hb⟩ := IsPrecomplete.prec' (I := I) y hy
  refine ⟨b,(IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
  refine (hu n).trans (SModEq.trans ?_ (mul_congr (SModEq.refl z) (hb n)))
  dsimp only [y]
  rw [(hN n _ le_rfl).2, Finset.mul_sum]
  apply SModEq.sum
  intro j _
  rw [mul_smul_comm]
  by_cases hj : j = 0
  · subst j
    rw [SModEq.sub_mem, ← smul_sub]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    have h := SModEq.sub_mem.mp (hg n 0).symm
    rw [hf,sub_zero] at h
    exact h
  · rw [hC j hj]

public theorem eval_sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → S} {T : ι → A}
    (h : ∀ i, E.Eval I (F i) (T i)) : E.Eval I (∑ i ∈ s, F i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    simpa only [zero_smul] using (E.eval_one I).smul (0 : S)
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

public theorem eval_limit
    (h : ∀ n : ℕ, ∃ g b, E.Eval I g b ∧ (∀ x, f x ≡ g x [SMOD I^n]) ∧
      a ≡ b [SMOD I^n • (⊤ : Submodule S A)]) : E.Eval I f a := by
  intro n
  obtain ⟨g,b,hg,hf,ha⟩ := h n
  obtain ⟨_,_,he,hu,hv⟩ := hg n
  exact ⟨_,_,he,fun x ↦ (hf x).trans (hu x),ha.trans hv⟩

end BinomialSystem

end Masullo.ADIII.FormalGroupDerivativeAux
