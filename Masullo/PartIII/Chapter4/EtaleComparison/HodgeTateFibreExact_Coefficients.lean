module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Cuts
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Coefficients in the factorial-divided basis of (III.4.4.1.2).
Extract coefficients by repeated partial differentiation at zero. -/
noncomputable section
namespace Masullo.ADIII.HTCuts
open MvPolynomial
variable {K σ τ : Type} [CommRing K] [Fintype σ] [Fintype τ]

/-- The coefficient dual to a factorial-divided monomial. -/
public def readCoeff (p : MvPolynomial σ K) (a : σ →₀ ℕ) : K :=
  p.coeff a * ∏ i, ((a i).factorial : K)

private theorem readCoeff_step (p : MvPolynomial σ K) (a : σ →₀ ℕ) (i : σ) :
    readCoeff p (a + Finsupp.single i 1) = readCoeff (pderiv i p) a := by
  classical
  rw [readCoeff, readCoeff, coeff_pderiv, mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ((a j).factorial : K)) (Finset.mem_univ i)]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]

private theorem constant_subst (u : σ → MvPolynomial τ K) (h : ∀ i, constantCoeff (u i) = 0)
    (p : MvPolynomial σ K) : constantCoeff (aeval u p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i _ => simp only [map_mul, aeval_X, h, constantCoeff_X, mul_zero]

private theorem partial_subst (u : σ → MvPolynomial τ K)
    (j : τ) (i : σ) (h : ∀ k, pderiv j (u k) = aeval u (pderiv i (X k : MvPolynomial σ K)))
    (p : MvPolynomial σ K) :
    pderiv j (aeval u p) = aeval u (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih => simp only [map_mul, pderiv_mul, map_add, aeval_X, h, ih]

/-- Each target variable occurs once in the list of disjoint sums.
Reading the coefficient after substitution adds exponents along those sums. -/
public theorem readCoeff_subst (u : σ → MvPolynomial τ K) (φ : τ → σ)
    (h : ∀ i, constantCoeff (u i) = 0)
    (hd : ∀ j k, pderiv j (u k) = aeval u (pderiv (φ j) (X k : MvPolynomial σ K)))
    (p : MvPolynomial σ K) (b : τ →₀ ℕ) :
    readCoeff (aeval u p) b = readCoeff p (b.mapDomain φ) := by
  induction b using Finsupp.induction₂ generalizing p with
  | zero =>
    simp only [Finsupp.mapDomain_zero, readCoeff, ← constantCoeff_eq, constant_subst u h,
      Finsupp.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one]
  | add_single j n b _ hn ih =>
    clear hn
    induction n generalizing p with
    | zero => simpa using ih p
    | succ n step =>
      rw [Finsupp.single_add, ← add_assoc, readCoeff_step, partial_subst u j _ (hd j), step,
        Finsupp.mapDomain_add (v₂ := Finsupp.single j 1), Finsupp.mapDomain_single, readCoeff_step]

/-- A monomial involving an omitted edge has zero coefficient. -/
public theorem readCoeff_missing (u : σ → MvPolynomial τ K) (j : τ)
    (h : ∀ k, pderiv j (u k) = 0) (p : MvPolynomial σ K)
    (b : τ →₀ ℕ) (hb : b j ≠ 0) : readCoeff (aeval u p) b = 0 := by
  have hd : pderiv j (aeval u p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p k ih => simp only [map_mul, pderiv_mul, aeval_X, h, ih, mul_zero, zero_mul, add_zero]
  obtain ⟨a,ha⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hb))
  rw [ha, add_comm, readCoeff_step, hd, readCoeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]

variable {A D : Type} [CommRing A] [Algebra A K] [AddCommGroup D] [Module A D]

/-- The derivative formula agrees with the coordinates of the integral basis. -/
public theorem readCoeff_basis (b : Module.Basis (σ →₀ ℕ) A D)
    (e : D →ₗ[A] MvPolynomial σ K)
    (he : ∀ a, e (b a) = monomial a (∏ i ∈ a.support, Ring.inverse ((a i).factorial : K)))
    (hf : ∀ n : ℕ, IsUnit (n.factorial : K)) (x : D) (a : σ →₀ ℕ) :
    readCoeff (e x) a = algebraMap A K (b.repr x a) := by
  classical
  have hinv : (∏ i ∈ a.support, Ring.inverse ((a i).factorial : K)) *
      (∏ i, ((a i).factorial : K)) = 1 := by
    rw [← Finset.prod_subset (Finset.subset_univ a.support)
      (f := fun i => ((a i).factorial : K)) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero, Nat.cast_one]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => Ring.inverse_mul_cancel _ (hf _)
  rw [readCoeff, ← b.linearCombination_repr x]
  rw [b.repr_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, he, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, coeff_monomial]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, Algebra.smul_def, mul_assoc, hinv, mul_one]
  · intro j _ hj
    rw [ite_eq_right hj, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_smul]

variable {l m n : ℕ}
local notation "W" k => Fin (k) → Letter l
local notation "Idx" k => Fin (k) × Fin l
local notation "E" k => (Fin (k) × Fin l) →₀ ℕ

/-- Apply a map of edge sets to the first index of each variable. -/
public def edges (f : Fin n → Fin m) (p : Idx n) : Idx m := (f p.1, p.2)

public theorem edges_apply (f : Fin n → Fin m) (p : Idx n) :
    edges f p = (f p.1,p.2) := by rfl

/-- Exponents of the monomial attached to a word of nonconstant blocks. -/
public def pack (w : W n) : E n :=
  ∑ i, Finsupp.mapDomain (Prod.mk i) (exps (w i))

private theorem pack_apply (w : W n) (i : Fin n) (j : Fin l) :
    pack w (i,j) = exps (w i) j := by
  rw [pack, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) _ j
  · intro k _ hk
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_,h⟩ => hk (Prod.mk.inj h).1)
  · simp

public theorem pack_injective : Function.Injective (pack (l := l) (n := n)) := by
  intro w v h
  funext i
  apply exps_injective
  ext j
  rw [← pack_apply, ← pack_apply, h]

public theorem pack_range (a : E n) :
    a ∈ Set.range pack ↔ ∀ i : Fin n, ∃ j : Fin l, a (i,j) ≠ 0 := by
  constructor
  · rintro ⟨w,rfl⟩ i
    by_contra! h
    exact exps_ne (w i) (Finsupp.ext (fun j => (pack_apply w i j).symm.trans (h j)))
  · intro h
    have ha (i : Fin n) : ∃ x : Letter l, ∀ j, exps x j = a (i,j) := by
      let z := Finsupp.equivFunOnFinite.symm fun j => a (i,j)
      have he (j : Fin l) : z j = a (i,j) := by simp [z]
      have hn : z ≠ 0 := by
        obtain ⟨j,hj⟩ := h i
        exact fun hz => hj ((he j).symm.trans (by rw [hz]; rfl))
      obtain ⟨x,hx⟩ := exists_letter z hn
      exact ⟨x,fun j => by rw [hx,he]⟩
    choose w hw using ha
    refine ⟨w,?_⟩
    ext ⟨i,j⟩
    rw [pack_apply, hw]

public theorem monomial_ordered (I : Fin n ↪o Fin l) :
    let a := pack (atom ∘ I)
    monomial a (∏ i ∈ a.support, Ring.inverse ((a i).factorial : K)) =
      ∏ k, (X (k,I k) : MvPolynomial (Fin n × Fin l) K) := by
  intro a
  have he : (∏ i ∈ a.support, Ring.inverse ((a i).factorial : K)) = 1 := by
    apply Finset.prod_eq_one
    rintro ⟨i,j⟩ _
    simp only [a, pack_apply, Function.comp_apply, exps_atom, Finsupp.single_apply]
    split <;> simp
  rw [he, show a = ∑ k, Finsupp.single (k,I k) 1 by
    simp only [a, pack, Function.comp_apply, exps_atom, Finsupp.mapDomain_single], monomial_sum_one]
  rfl

private def prepend (x : Letter l) (a : E n) : E (n+1) :=
  Finsupp.mapDomain (Prod.mk 0) (exps x) + Finsupp.mapDomain (edges Fin.succ) a

private theorem pack_cons (x : Letter l) (w : W n) :
    pack (Fin.cons x w) = prepend x (pack w) := by
  rw [prepend, pack, pack, Fin.sum_univ_succ, Fin.cons_zero, Finsupp.mapDomain_finsetSum]
  simp only [Fin.cons_succ, ← Finsupp.mapDomain_comp]
  rfl

private theorem merge_zero (x y : Letter l) (w : W n) :
    Finsupp.mapDomain (edges (Fin.predAbove (0 : Fin (n+1)))) (pack (Fin.cons x (Fin.cons y w))) =
      pack (Fin.cons (join x y) w) := by
  have e : edges (l := l) (Fin.predAbove (0 : Fin (n+1))) ∘ edges Fin.succ = id := by
    funext ⟨i,j⟩
    simp [edges]
  rw [pack_cons, prepend, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, e, Finsupp.mapDomain_id, pack_cons, pack_cons, prepend, prepend,
    exps_join, Finsupp.mapDomain_add, add_assoc (Finsupp.mapDomain (Prod.mk (0 : Fin (n+1))) (exps x))]
  rfl

private theorem merge_succ (x : Letter l) (w : W (n+1)) (i : Fin n) :
    Finsupp.mapDomain (edges (Fin.predAbove i.succ)) (pack (Fin.cons x w)) =
      prepend x (Finsupp.mapDomain (edges (Fin.predAbove i)) (pack w)) := by
  have e : edges (l := l) (Fin.predAbove i.succ) ∘ edges Fin.succ =
      edges Fin.succ ∘ edges (Fin.predAbove i) := by
    funext ⟨j,k⟩
    simp [edges]
  rw [pack_cons, prepend, prepend, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, e, ← Finsupp.mapDomain_comp]
  rfl

/-- The signed internal faces of a divided monomial calculate the cut differential. -/
public theorem internal_sum (f : (E n) → D) (w : W (n+1)) :
    (∑ i : Fin n, (-1 : ℤ)^i.val •
      f (Finsupp.mapDomain (edges (Fin.predAbove i)) (pack w))) = cut (f ∘ pack) w := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, cut_zero_degree, Pi.zero_apply]
  | succ n ih =>
    induction w using Fin.consCases with
    | cons x w =>
      induction w using Fin.consCases with
      | cons y w =>
        rw [Fin.sum_univ_succ, cut_cons]
        simp only [Fin.val_zero, pow_zero, one_smul, merge_zero, merge_succ, Fin.val_succ,
          pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, Function.comp_apply, ← sub_eq_add_neg]
        rw [ih (fun a => f (prepend x a)) (Fin.cons y w)]
        simp only [Function.comp_def, pack_cons]
end Masullo.ADIII.HTCuts
