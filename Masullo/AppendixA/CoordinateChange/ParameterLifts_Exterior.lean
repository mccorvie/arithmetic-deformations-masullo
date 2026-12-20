module

public import Masullo.PartI.Chapter1.Jackson.PolynomialComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The exterior calculation in Complete Proposition A.3.4.14. -/

public section
noncomputable section
namespace Masullo.ADI.Transposition
open CategoryTheory
open Masullo.ADII (jacksonComplex jacksonDifferential)
open scoped Classical
local notation "S" => Polynomial ℤ

variable {r n : ℕ} {E F : Type} [AddCommGroup E] [Module S E] [AddCommGroup F] [Module S F]

/-- Coefficient identities for the integrals on dx, dy and dx ∧ dy, respectively.
The sign on the dy component is applied when forming the homotopy. -/
structure Identities (i j : Fin n) (d : Fin n → E →ₗ[S] E) (δ : Fin n → F →ₗ[S] F)
    (f g L R W : E →ₗ[S] F) : Prop where
  base : ∀ x, L (d i x) - R (d j x) = f x - g x
  left : ∀ x, δ i (L x) - W (d j x) = -g x
  right : ∀ x, W (d i x) - δ i (R x) = f x
  endL : ∀ x, δ j (L x) = f x
  endR : ∀ x, δ j (R x) = g x
  pair : ∀ x, δ j (W x) = f x + g x
  other : ∀ k, k ≠ i → k ≠ j → ∀ x,
    δ k (L x) = L (d k x) ∧ δ k (R x) = R (d k x) ∧ δ k (W x) = W (d k x)

/-- A coefficient times a wedge, allowing an arbitrary order and repetitions. -/
@[expose] def form (v : Fin r → Fin n) (x : E) : (Fin r ↪o Fin n) → E :=
  fun K ↦ (Matrix.of fun s t : Fin r ↦ if K s = v t then (1 : S) else 0).det • x

section Determinants
private def wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem wedgeDet_perm (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * wedgeDet I K := by
  rw [wedgeDet, wedgeDet, ← Matrix.det_permute']
  rfl

private theorem wedgeDet_self {K : Fin r → Fin n} (hK : Function.Injective K) :
    wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [wedgeDet, hM, Matrix.det_one]

private theorem wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    wedgeDet I K = 0 := by
  rw [wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem wedgeDet_orderEmb (K K' : Fin r ↪o Fin n) :
    wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem exists_sort {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    have := congrArg Subtype.val (e.symm.injective hab)
    exact hv this
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

private theorem sum_wedgeDet (G : (Fin r → Fin n) → S)
    (hG : ∀ K (σ : Equiv.Perm (Fin r)), G (K ∘ σ) = Equiv.Perm.sign σ * G K) {v : Fin r → Fin n}
    (hv : Function.Injective v) :
    ∑ K : Fin r ↪o Fin n, G K * wedgeDet K v = G v := by
  obtain ⟨K₀, σ, rfl⟩ := exists_sort hv
  simp only [wedgeDet_perm, wedgeDet_orderEmb, hG, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ K₀, ite_eq_left (Finset.mem_univ _), mul_comm]

private theorem form_apply (v : Fin r → Fin n) (x : E) (K : Fin r ↪o Fin n) :
    form v x K = wedgeDet K v • x := rfl

/-- Permuting a list acts by the sign of the permutation. -/
theorem form_perm (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (x : E) :
    form (v ∘ σ) x = (Equiv.Perm.sign σ : S) • form v x := by
  funext K
  rw [Pi.smul_apply, form_apply, form_apply, wedgeDet_perm, mul_smul]

private theorem form_order (J : Fin r ↪o Fin n) (x : E) :
    form J x = fun K ↦ if K = J then x else 0 := by
  funext K
  rw [form_apply, wedgeDet_orderEmb]
  split_ifs
  · exact one_smul _ _
  · exact zero_smul _ _

private theorem wedgeDet_symm (v w : Fin r → Fin n) : wedgeDet v w = wedgeDet w v := by
  rw [wedgeDet, wedgeDet, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, @eq_comm _ (v t) (w s)]

private theorem wedgeDet_repeat (v w : Fin r → Fin n) (h : ¬Function.Injective w) :
    wedgeDet v w = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
  exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp only [Matrix.of_apply, hij]

private theorem wedgeDet_contract (w v : Fin r → Fin n) :
    ∑ K : Fin r ↪o Fin n, wedgeDet K w * wedgeDet K v = wedgeDet w v := by
  simp_rw [fun K : Fin r ↪o Fin n ↦ wedgeDet_symm K w]
  by_cases hv : Function.Injective v
  · exact sum_wedgeDet (wedgeDet w) (wedgeDet_perm w) hv
  simp only [fun u ↦ wedgeDet_repeat u v hv, mul_zero, Finset.sum_const_zero]

private theorem wedgeDet_miss {v w : Fin r → Fin n} {t : Fin n}
    (ht : t ∈ Set.range v) (hw : ∀ s, w s ≠ t) : wedgeDet v w = 0 := by
  obtain ⟨a, rfl⟩ := ht
  rw [wedgeDet_symm]
  exact wedgeDet_eq_zero a hw

private theorem wedgeDet_head {t : Fin n} {v : Fin r → Fin n} (hv : ∀ s, v s ≠ t)
    (w : Fin r → Fin n) : wedgeDet (Fin.cons t w) (Fin.cons t v) = wedgeDet w v := by
  rw [wedgeDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, ite_true,
    mul_one, one_mul, fun s ↦ (hv s).symm, ite_false, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

private theorem cons_swap (i j : Fin n) (v : Fin r → Fin n) :
    Fin.cons i (Fin.cons j v) ∘ Equiv.swap 0 (Fin.succ 0) = Fin.cons j (Fin.cons i v) := by
  funext s
  refine Fin.cases ?_ (fun t ↦ Fin.cases ?_ (fun u ↦ ?_) t) s
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _))]
    simp only [Fin.cons_succ]

private theorem wedgeDet_swap (K : Fin (r+2) → Fin n) (i j : Fin n) (v : Fin r → Fin n) :
    wedgeDet K (Fin.cons i (Fin.cons j v)) = -wedgeDet K (Fin.cons j (Fin.cons i v)) := by
  rw [← cons_swap j i, wedgeDet_perm, Equiv.Perm.sign_swap (Fin.succ_ne_zero _).symm]
  simp

private theorem form_swap (i j : Fin n) (v : Fin r → Fin n) (x : E) :
    form (Fin.cons i (Fin.cons j v)) x = -form (Fin.cons j (Fin.cons i v)) x := by
  funext K
  rw [form_apply, wedgeDet_swap, Pi.neg_apply, form_apply, neg_smul]

private theorem form_repeat (i : Fin n) (v : Fin r → Fin n) (x : E) :
    form (Fin.cons i (Fin.cons i v)) x = 0 := by
  funext K
  rw [form_apply, wedgeDet_repeat, zero_smul, Pi.zero_apply]
  intro h
  exact Fin.succ_ne_zero (0 : Fin (r+1)) (h (by simp only [Fin.cons_succ, Fin.cons_zero]))

private theorem wedgeDet_expand (K : Fin (r+1) ↪o Fin n) (i : Fin n) (v : Fin r → Fin n) :
    wedgeDet K (Fin.cons i v) = ∑ t : Fin (r+1), (-1 : S) ^ (t : ℕ) *
      (if K t = i then 1 else 0) * wedgeDet (t.succAboveOrderEmb.trans K) v := by
  rw [wedgeDet, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Matrix.of_apply, Fin.cons_zero, wedgeDet]
  congr 2

private theorem jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl

private theorem differential_form (d : Fin n → E →ₗ[S] E) (v : Fin r → Fin n) (x : E) :
    jacksonDifferential d r (form v x) = ∑ k, form (Fin.cons k v) (d k x) := by
  funext K
  rw [jd_apply, Finset.sum_apply]
  simp only [form_apply, wedgeDet_expand, Finset.sum_smul, map_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (K t)]
  · rw [ite_eq_left rfl, mul_one, mul_smul]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), mul_zero, zero_mul, zero_smul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

end Determinants

section Contraction

private def insert (k : Fin n) (K : Fin r ↪o Fin n) :
    ((Fin (r+1) ↪o Fin n) → E) →ₗ[S] E :=
  ∑ J : Fin (r+1) ↪o Fin n, wedgeDet J (Fin.cons k K) • LinearMap.proj J

private theorem insert_form (k : Fin n) (K : Fin r ↪o Fin n) (v : Fin (r+1) → Fin n) (x : E) :
    insert k K (form v x) = wedgeDet (Fin.cons k K) v • x := by
  simp only [insert, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    form_apply, ← mul_smul, ← Finset.sum_smul, wedgeDet_contract]

private theorem insert_miss {k : Fin n} (K : Fin r ↪o Fin n) {v : Fin (r+1) → Fin n}
    (hv : ∀ s, v s ≠ k) (x : E) : insert k K (form v x) = 0 := by
  rw [insert_form, wedgeDet_miss (t := k) ⟨0, Fin.cons_zero ..⟩ hv, zero_smul]

private theorem insert_head {k : Fin n} (K : Fin r ↪o Fin n) {v : Fin r → Fin n}
    (hv : ∀ s, v s ≠ k) (x : E) : insert k K (form (Fin.cons k v) x) = form v x K := by
  rw [insert_form, wedgeDet_head hv, form_apply]

private theorem form_miss {t : Fin n} {K : Fin r ↪o Fin n} (ht : t ∈ Set.range K)
    {v : Fin r → Fin n} (hv : ∀ s, v s ≠ t) (x : E) : form v x K = 0 := by
  rw [form_apply, wedgeDet_miss ht hv, zero_smul]

private theorem form_head_miss {t : Fin n} {K : Fin (r+1) ↪o Fin n} (ht : t ∉ Set.range K)
    (v : Fin r → Fin n) (x : E) : form (Fin.cons t v) x K = 0 := by
  rw [form_apply, wedgeDet_eq_zero 0, zero_smul]
  exact fun s hs ↦ ht ⟨s, hs.trans (Fin.cons_zero ..)⟩

private theorem cons_ne {k t : Fin n} (h : k ≠ t) {v : Fin r → Fin n} (hv : ∀ s, v s ≠ t) :
    ∀ s, (Fin.cons k v : Fin (r+1) → Fin n) s ≠ t := by
  intro s
  refine Fin.cases ?_ (fun u ↦ ?_) s
  · simpa only [Fin.cons_zero] using h
  · simpa only [Fin.cons_succ] using hv u

variable (i j : Fin n) (L R W : E →ₗ[S] F)

/-- Evaluate the input with i or j inserted first. A surviving dy is impossible,
and a surviving dx selects the two-variable coefficient W. -/
private def lower (r : ℕ) : ((Fin (r+1) ↪o Fin n) → E) →ₗ[S] ((Fin r ↪o Fin n) → F) :=
  LinearMap.pi fun K ↦ if j ∈ Set.range K then 0 else
    L.comp (insert i K) - (if i ∈ Set.range K then W else R).comp (insert j K)

private theorem lower_apply (v : (Fin (r+1) ↪o Fin n) → E) (K : Fin r ↪o Fin n) :
    lower i j L R W r v K = if j ∈ Set.range K then 0 else
      L (insert i K v) - (if i ∈ Set.range K then W else R) (insert j K v) := by
  simp only [lower, LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem lower_none (v : Fin (r+1) → Fin n) (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W r (form v x) = 0 := by
  funext K
  rw [lower_apply, insert_miss K (fun s ↦ (hv s).1), insert_miss K (fun s ↦ (hv s).2),
    map_zero, map_zero, sub_zero, ite_self, Pi.zero_apply]

private theorem lower_left (hne : i ≠ j) (v : Fin r → Fin n)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W r (form (Fin.cons i v) x) = form v (L x) := by
  funext K
  rw [lower_apply]
  split_ifs with hj
  · exact (form_miss hj (fun s ↦ (hv s).2) _).symm
  all_goals
    rw [insert_miss K (cons_ne hne (fun s ↦ (hv s).2)), map_zero, sub_zero,
      insert_head K (fun s ↦ (hv s).1), form_apply, form_apply, map_smul]

private theorem lower_right (hne : i ≠ j) (v : Fin r → Fin n)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W r (form (Fin.cons j v) x) = -form v (R x) := by
  funext K
  rw [lower_apply, Pi.neg_apply, insert_miss K (cons_ne hne.symm (fun s ↦ (hv s).1)),
    map_zero, zero_sub, insert_head K (fun s ↦ (hv s).2)]
  split_ifs with hj hi
  · rw [form_miss hj (fun s ↦ (hv s).2), neg_zero]
  · rw [form_miss hi (fun s ↦ (hv s).1), form_miss hi (fun s ↦ (hv s).1), map_zero]
  · rw [form_apply, form_apply, map_smul]

private theorem lower_pair (hne : i ≠ j) (v : Fin r → Fin n)
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W (r+1) (form (Fin.cons i (Fin.cons j v)) x) =
      form (Fin.cons i v) (W x) := by
  funext K
  have h₁ := cons_ne hne.symm (fun s ↦ (hv s).1)
  have h₂ := cons_ne hne (fun s ↦ (hv s).2)
  rw [lower_apply]
  by_cases hj : j ∈ Set.range K
  · rw [ite_eq_left hj, form_miss hj h₂]
  rw [ite_eq_right hj, insert_head K h₁, form_head_miss hj, map_zero,
    form_swap, map_neg, insert_head K h₂, map_neg, sub_neg_eq_add, zero_add]
  split_ifs with hi
  · rw [form_apply, form_apply, map_smul]
  · rw [form_head_miss hi, map_zero, form_head_miss hi]

end Contraction

section Signs

private theorem form_tail_swap (k i j : Fin n) (v : Fin r → Fin n) (x : E) :
    form (Fin.cons k (Fin.cons i (Fin.cons j v))) x =
      -form (Fin.cons k (Fin.cons j (Fin.cons i v))) x := by
  funext K
  rw [Pi.neg_apply, form_apply, form_apply, wedgeDet_expand, wedgeDet_expand,
    ← neg_smul, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [wedgeDet_swap _ i j, mul_neg]

private theorem form_tail_repeat (k i : Fin n) (v : Fin r → Fin n) (x : E) :
    form (Fin.cons k (Fin.cons i (Fin.cons i v))) x = 0 := by
  funext K
  rw [form_apply, wedgeDet_repeat, zero_smul, Pi.zero_apply]
  intro h
  exact (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero (0 : Fin (r+1))))
    (h (by simp only [Fin.cons_succ, Fin.cons_zero]))

private theorem form_neg (v : Fin r → Fin n) (x : E) :
    form v (-x) = -form v x := by
  funext K
  rw [Pi.neg_apply, form_apply, form_apply, smul_neg]

private theorem form_sub (v : Fin r → Fin n) (x y : E) :
    form v (x - y) = form v x - form v y := by
  funext K
  rw [Pi.sub_apply, form_apply, form_apply, form_apply, smul_sub]

private theorem form_add (v : Fin r → Fin n) (x y : E) :
    form v (x + y) = form v x + form v y := by
  funext K
  rw [Pi.add_apply, form_apply, form_apply, form_apply, smul_add]

private theorem sum_pair {i j : Fin n} (hne : i ≠ j) (f : Fin n → E)
    (h : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
  · intro k hk hj
    exact h k (Finset.mem_erase.mp hk).1 hj
  · intro hj
    exact (hj (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)).elim

private theorem cons_other {k i j : Fin n} (hi : k ≠ i) (hj : k ≠ j)
    {v : Fin r → Fin n} (hv : ∀ s, v s ≠ i ∧ v s ≠ j) :
    ∀ s, (Fin.cons k v : Fin (r+1) → Fin n) s ≠ i ∧ (Fin.cons k v : Fin (r+1) → Fin n) s ≠ j :=
  fun s ↦ ⟨cons_ne hi (fun a ↦ (hv a).1) s, cons_ne hj (fun a ↦ (hv a).2) s⟩

end Signs

section Equation
variable {i j : Fin n} {L R W f g : E →ₗ[S] F} {d : Fin n → E →ₗ[S] E}
    {δ : Fin n → F →ₗ[S] F}

private theorem eq_none (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (v : Fin r → Fin n) (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W r (jacksonDifferential d r (form v x)) =
      form v (f x) - form v (g x) := by
  rw [differential_form, map_sum, sum_pair hne]
  · rw [lower_left _ _ _ _ _ hne v hv, lower_right _ _ _ _ _ hne v hv, ← sub_eq_add_neg,
      ← form_sub, h.base, form_sub]
  · exact fun k hi hj ↦ lower_none _ _ _ _ _ _ (cons_other hi hj hv) _

private theorem eq_left (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (v : Fin r → Fin n) (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W (r+1) (jacksonDifferential d (r+1) (form (Fin.cons i v) x)) +
      jacksonDifferential δ r (lower i j L R W r (form (Fin.cons i v) x)) =
      form (Fin.cons j v) (f x) - form (Fin.cons i v) (g x) := by
  rw [lower_left _ _ _ _ _ hne v hv, differential_form, differential_form, map_sum,
    ← Finset.sum_add_distrib, sum_pair hne]
  · rw [form_repeat, map_zero, zero_add, form_swap j i, map_neg, lower_pair _ _ _ _ _ hne v hv,
      h.endL, ← add_assoc, ← sub_eq_add_neg, ← form_sub, h.left, form_neg]
    abel
  · intro k hi hj
    rw [form_swap k i, map_neg, lower_left _ _ _ _ _ hne _ (cons_other hi hj hv),
      (h.other k hi hj x).1, neg_add_cancel]

private theorem eq_right (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (v : Fin r → Fin n) (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W (r+1) (jacksonDifferential d (r+1) (form (Fin.cons j v) x)) +
      jacksonDifferential δ r (lower i j L R W r (form (Fin.cons j v) x)) =
      form (Fin.cons i v) (f x) - form (Fin.cons j v) (g x) := by
  rw [lower_right _ _ _ _ _ hne v hv, map_neg, differential_form, differential_form, map_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sum_pair hne]
  · rw [lower_pair _ _ _ _ _ hne v hv, form_repeat, map_zero, zero_add, h.endR,
      ← sub_eq_add_neg, ← sub_eq_add_neg, ← form_sub, h.right]
  · intro k hi hj
    rw [form_swap k j, map_neg, lower_right _ _ _ _ _ hne _ (cons_other hi hj hv),
      (h.other k hi hj x).2.1, neg_neg, add_neg_cancel]

private theorem eq_pair (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (v : Fin r → Fin n) (hv : ∀ s, v s ≠ i ∧ v s ≠ j) (x : E) :
    lower i j L R W (r+2) (jacksonDifferential d (r+2) (form (Fin.cons i (Fin.cons j v)) x)) +
      jacksonDifferential δ (r+1) (lower i j L R W (r+1) (form (Fin.cons i (Fin.cons j v)) x)) =
      form (Fin.cons j (Fin.cons i v)) (f x) - form (Fin.cons i (Fin.cons j v)) (g x) := by
  rw [lower_pair _ _ _ _ _ hne v hv, differential_form, differential_form, map_sum,
    ← Finset.sum_add_distrib, sum_pair hne]
  · rw [form_repeat, map_zero, form_repeat, zero_add, zero_add, form_swap j i (Fin.cons j v),
      form_tail_repeat, neg_zero, map_zero, zero_add, h.pair, form_add,
      form_swap j i v (g x), sub_eq_add_neg]
  · intro k hi hj
    rw [form_swap k i (Fin.cons j v), form_tail_swap i k j, neg_neg,
      lower_pair _ _ _ _ _ hne _ (cons_other hi hj hv), (h.other k hi hj x).2.2,
      form_swap k i, add_neg_cancel]

end Equation

section ExteriorBasis
private theorem swap_move_front {r n : ℕ} (v : Fin (r+1) → Fin n) (t : Fin n)
    (hv : Function.Injective v) (ht : ∃ p, v p = t) :
    ∃ (σ : Equiv.Perm (Fin (r+1))) (w : Fin r → Fin n),
      v ∘ σ = Fin.cons t w ∧ Function.Injective w ∧ ∀ s, w s ≠ t := by
  obtain ⟨p, hp⟩ := ht
  let σ := Equiv.swap 0 p
  have h0 : (v ∘ σ) 0 = t := by rw [Function.comp_apply, Equiv.swap_apply_left, hp]
  have hinj := hv.comp σ.injective
  refine ⟨σ, Fin.tail (v ∘ σ), ?_, hinj.comp (Fin.succ_injective r), fun s h ↦ ?_⟩
  · rw [← h0, Fin.cons_self_tail]
  · exact Fin.succ_ne_zero s (hinj (h.trans h0.symm))

/-- An injective exterior list reduces by permutation to the four printed cases. -/
theorem wedge_cases {n b : ℕ} (i j : Fin n)
    (property : (Fin (b+1) → Fin n) → Prop)
    (perm : ∀ v (σ : Equiv.Perm (Fin (b+1))), property (v ∘ σ) → property v)
    (neither : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property v)
    (left : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property (Fin.cons i v))
    (right : ∀ v, (∀ s, v s ≠ i ∧ v s ≠ j) → property (Fin.cons j v))
    (both : ∀ (r : ℕ) (h : b = r+1) (v : Fin r → Fin n),
      (∀ s, v s ≠ i ∧ v s ≠ j) → property (h.symm ▸ Fin.cons i (Fin.cons j v)))
    (v : Fin (b+1) → Fin n) (hv : Function.Injective v) : property v := by
  by_cases hi : ∃ p, v p = i
  · obtain ⟨σ, w, hw, hwinj, hwi⟩ := swap_move_front v i hv hi
    apply perm v σ
    rw [hw]
    by_cases hj : ∃ p, w p = j
    · cases b with
      | zero => exact False.elim ((hj.choose : Fin 0).elim0)
      | succ r =>
        obtain ⟨τ, u, hu, _, huj⟩ := swap_move_front w j hwinj hj
        let τ' := Equiv.Perm.decomposeFin.symm (0, τ)
        apply perm _ τ'
        have ht : Fin.cons i w ∘ τ' = Fin.cons i (Fin.cons j u) := by
          funext k
          refine Fin.cases ?_ (fun s ↦ ?_) k
          · simp only [Function.comp_apply, τ', Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
          · simp only [Function.comp_apply, τ', Equiv.Perm.decomposeFin_symm_apply_succ,
              Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
            exact congrFun hu s
        rw [ht]
        exact both r rfl u (fun s ↦ ⟨fun h ↦ hwi (τ s.succ) ((congrFun hu s.succ).trans h), huj s⟩)
    · exact left w (fun s ↦ ⟨hwi s, fun h ↦ hj ⟨s, h⟩⟩)
  · by_cases hj : ∃ p, v p = j
    · obtain ⟨σ, w, hw, _, hwj⟩ := swap_move_front v j hv hj
      apply perm v σ
      rw [hw]
      exact right w (fun s ↦ ⟨fun h ↦ hi ⟨σ s.succ, (congrFun hw s.succ).trans h⟩, hwj s⟩)
    · exact neither v (fun s ↦ ⟨fun h ↦ hi ⟨s, h⟩, fun h ↦ hj ⟨s, h⟩⟩)

private theorem map_form (s : Fin n → Fin n) (f : E →ₗ[S] F)
    (a : ((Fin r ↪o Fin n) → E) →ₗ[S] ((Fin r ↪o Fin n) → F))
    (ha : ∀ (K : Fin r ↪o Fin n) x, a (form K x) = form (s ∘ K) (f x))
    (v : Fin r → Fin n) (x : E) : a (form v x) = form (s ∘ v) (f x) := by
  by_cases hv : Function.Injective v
  · obtain ⟨K, σ, rfl⟩ := exists_sort hv
    rw [form_perm, map_smul, ha, ← Function.comp_assoc, form_perm]
  have hz : form v x = 0 := by
    funext K
    rw [form_apply, wedgeDet_repeat _ _ hv, zero_smul, Pi.zero_apply]
  rw [hz, map_zero]
  funext K
  rw [form_apply, wedgeDet_repeat, zero_smul, Pi.zero_apply]
  exact fun h ↦ hv (Function.Injective.of_comp h)

private theorem swap_fixed {i j : Fin n} {v : Fin r → Fin n}
    (hv : ∀ s, v s ≠ i ∧ v s ≠ j) : Equiv.swap i j ∘ v = v :=
  funext fun s ↦ Equiv.swap_apply_of_ne_of_ne (hv s).1 (hv s).2

private theorem comp_cons (s : Fin n → Fin n) (a : Fin n) (v : Fin r → Fin n) :
    s ∘ Fin.cons a v = Fin.cons (s a) (s ∘ v) := by
  funext t
  refine Fin.cases ?_ (fun u ↦ ?_) t
  · simp only [Function.comp_apply, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cons_succ]

private theorem ext_form {Z : Type} [AddCommGroup Z] [Module S Z]
    (a b : ((Fin r ↪o Fin n) → E) →ₗ[S] Z)
    (h : ∀ (K : Fin r ↪o Fin n) x, a (form K x) = b (form K x)) : a = b := by
  refine LinearMap.pi_ext fun K x ↦ ?_
  have hK : Pi.single K x = form K x := by
    rw [form_order]
    funext I
    rw [Pi.single_apply]
  rw [hK, h]

private theorem unperm {Z : Type} [AddCommGroup Z] [Module S Z]
    (a b : ((Fin r ↪o Fin n) → E) →ₗ[S] Z)
    (x : E) (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r))
    (h : a (form (v ∘ σ) x) = b (form (v ∘ σ) x)) : a (form v x) = b (form v x) := by
  have hσ : form v x = (Equiv.Perm.sign σ.symm : S) • form (v ∘ σ) x := by
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      form_perm (v ∘ σ) σ.symm x
  rw [hσ, map_smul, h, map_smul]

end ExteriorBasis

section Assembly

variable {i j : Fin n} {L R W f g : E →ₗ[S] F} {d : Fin n → E →ₗ[S] E}
    {δ : Fin n → F →ₗ[S] F}
local notation "Ω[" m "]" => (Fin m ↪o Fin n)
local notation "D" => lower i j L R W
local notation "σ" => Equiv.swap i j

private theorem equation_zero (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (a b : (Ω[0] → E) →ₗ[S] (Ω[0] → F))
    (ha : ∀ (K : Ω[0]) x, a (form K x) = form (σ ∘ K) (f x))
    (hb : ∀ (K : Ω[0]) x, b (form K x) = form K (g x)) :
    a - b = (D 0).comp (jacksonDifferential d 0) := by
  apply ext_form
  intro K x
  have hv : ∀ s, K s ≠ i ∧ K s ≠ j := fun s ↦ s.elim0
  rw [LinearMap.sub_apply, ha, hb, swap_fixed hv, LinearMap.comp_apply, eq_none hne h K hv]

private theorem equation_succ (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (a b : (Ω[r+1] → E) →ₗ[S] (Ω[r+1] → F))
    (ha : ∀ (K : Ω[r+1]) x, a (form K x) = form (σ ∘ K) (f x))
    (hb : ∀ (K : Ω[r+1]) x, b (form K x) = form K (g x)) :
    a - b = (D (r+1)).comp (jacksonDifferential d (r+1)) +
      (jacksonDifferential δ r).comp (D r) := by
  have hf := map_form σ f a ha
  have hg : ∀ v x, b (form v x) = form v (g x) := map_form id g b hb
  apply ext_form
  intro K x
  let c := (D (r+1)).comp (jacksonDifferential d (r+1)) +
    (jacksonDifferential δ r).comp (D r)
  refine wedge_cases i j (fun v ↦ (a - b) (form v x) = c (form v x))
    (unperm _ _ x) ?_ ?_ ?_ ?_ K K.injective
  · intro v hv
    rw [LinearMap.sub_apply, hf, hg, swap_fixed hv]
    dsimp only [c, LinearMap.add_apply, LinearMap.comp_apply]
    rw [lower_none _ _ _ _ _ v hv, map_zero, add_zero, eq_none hne h v hv]
  · intro v hv
    rw [LinearMap.sub_apply, hf, hg, comp_cons, swap_fixed hv, Equiv.swap_apply_left]
    exact (eq_left hne h v hv x).symm
  · intro v hv
    rw [LinearMap.sub_apply, hf, hg, comp_cons, swap_fixed hv, Equiv.swap_apply_right]
    exact (eq_right hne h v hv x).symm
  · intro m hm v hv
    subst r
    change (a - b) (form (Fin.cons i (Fin.cons j v)) x) = _
    rw [LinearMap.sub_apply, hf, hg, comp_cons, comp_cons, swap_fixed hv,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (eq_pair hne h v hv x).symm

end Assembly

section Homotopy

variable {d : Fin n → E →ₗ[S] E} {δ : Fin n → F →ₗ[S] F}
    {i j : Fin n} {L R W f g : E →ₗ[S] F}

private theorem lower_mem (U : Submodule S E) (V : Submodule S F)
    (h : ∀ x ∈ U, L x ∈ V ∧ R x ∈ V ∧ W x ∈ V)
    (z : (Fin (r+1) ↪o Fin n) → E) (hz : ∀ K, z K ∈ U) (K : Fin r ↪o Fin n) :
    lower i j L R W r z K ∈ V := by
  have ins (a : Fin n) : insert a K z ∈ U := by
    simp only [insert, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    exact U.sum_mem fun I _ ↦ U.smul_mem _ (hz I)
  rw [lower_apply]
  split_ifs
  · exact V.zero_mem
  · exact V.sub_mem (h _ (ins i)).1 (h _ (ins j)).2.2
  · exact V.sub_mem (h _ (ins i)).1 (h _ (ins j)).2.1

private theorem mk_homotopy (P Q : CochainComplex (ModuleCat.{0} S) ℕ) (a b : P ⟶ Q)
    (D : ∀ r, P.X (r+1) ⟶ Q.X r)
    (h0 : a.f 0 - b.f 0 = P.d 0 1 ≫ D 0)
    (hs : ∀ r, a.f (r+1) - b.f (r+1) =
      P.d (r+1) (r+2) ≫ D (r+1) + D r ≫ Q.d r (r+1)) :
    ∃ H : Homotopy a b, ∀ r, H.hom (r+1) r = D r := by
  let m : ∀ a b, P.X a ⟶ Q.X b := fun a b ↦ if h : b+1 = a then h ▸ D b else 0
  have hm (r : ℕ) : m (r+1) r = D r := by simp only [m, dite_eq_left rfl]
  refine ⟨⟨m, fun a b h ↦ dite_eq_right h, ?_⟩, hm⟩
  intro r
  rw [Homotopy.dNext_cochainComplex, hm, ← sub_eq_iff_eq_add]
  cases r with
  | zero => rw [Homotopy.prevD_zero_cochainComplex, add_zero, h0]
  | succ r => rw [Homotopy.prevD_succ_cochainComplex, hm, hs]

private theorem differential {cd : ∀ i j, Function.Commute (d i) (d j)} (m : ℕ) :
    (jacksonComplex d cd).d m (m+1) = ModuleCat.ofHom (jacksonDifferential d m) := by
  simp only [jacksonComplex, CochainComplex.of_d]

/-- Paper: Complete Proposition A.3.4.14, pp. 493–494. Assemble the three coefficient
operators into a homotopy. The last clause transports a common continuity bound
through all exterior degrees. -/
theorem exists_homotopy
    {cd : ∀ i j, Function.Commute (d i) (d j)} {cδ : ∀ i j, Function.Commute (δ i) (δ j)}
    (hne : i ≠ j) (h : Identities i j d δ f g L R W)
    (a b : jacksonComplex d cd ⟶ jacksonComplex δ cδ)
    (ha : ∀ r (K : Fin r ↪o Fin n) x,
      a.f r (form K x) = form (Equiv.swap i j ∘ K) (f x))
    (hb : ∀ r (K : Fin r ↪o Fin n) x, b.f r (form K x) = form K (g x)) :
    ∃ H : Homotopy a b,
      (∀ (x : E) (r : ℕ),
        (∀ v : Fin (r+1) → Fin n, (∀ s, v s ≠ i ∧ v s ≠ j) →
          H.hom (r+1) r (form v x) = 0) ∧
        ∀ v : Fin r → Fin n, (∀ s, v s ≠ i ∧ v s ≠ j) →
          H.hom (r+1) r (form (Fin.cons i v) x) = form v (L x) ∧
          H.hom (r+1) r (form (Fin.cons j v) x) = -form v (R x) ∧
          H.hom (r+2) (r+1) (form (Fin.cons i (Fin.cons j v)) x) =
            form (Fin.cons i v) (W x)) ∧
      ∀ (U : Submodule S E) (V : Submodule S F),
        (∀ x ∈ U, L x ∈ V ∧ R x ∈ V ∧ W x ∈ V) →
        ∀ a b (z : (jacksonComplex d cd).X a), (∀ K, z K ∈ U) → ∀ K, H.hom a b z K ∈ V := by
  let D : ∀ r, (jacksonComplex d cd).X (r+1) ⟶ (jacksonComplex δ cδ).X r := fun r ↦ ModuleCat.ofHom (lower i j L R W r)
  have h0 : a.f 0 - b.f 0 = (jacksonComplex d cd).d 0 1 ≫ D 0 := by
    rw [differential]
    exact ModuleCat.hom_ext (equation_zero hne h (a.f 0).hom (b.f 0).hom (ha 0) (hb 0))
  have hs (r : ℕ) : a.f (r+1) - b.f (r+1) =
      (jacksonComplex d cd).d (r+1) (r+2) ≫ D (r+1) + D r ≫ (jacksonComplex δ cδ).d r (r+1) := by
    rw [differential, differential]
    exact ModuleCat.hom_ext (equation_succ hne h (a.f _).hom (b.f _).hom (ha _) (hb _))
  obtain ⟨H, hH⟩ := mk_homotopy _ _ a b D h0 hs
  refine ⟨H, fun x r ↦ ?_, fun U V hu a b z hz K ↦ ?_⟩
  · rw [hH, hH]
    exact ⟨fun v hv ↦ lower_none _ _ _ _ _ v hv x, fun v hv ↦
      ⟨lower_left _ _ _ _ _ hne v hv x, lower_right _ _ _ _ _ hne v hv x,
        lower_pair _ _ _ _ _ hne v hv x⟩⟩
  · by_cases hab : b+1 = a
    · subst a
      rw [hH]
      exact lower_mem (i := i) (j := j) U V hu z hz K
    rw [H.zero a b hab]
    exact V.zero_mem

end Homotopy
end Masullo.ADI.Transposition
