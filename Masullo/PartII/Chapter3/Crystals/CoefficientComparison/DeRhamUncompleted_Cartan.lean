module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Motion
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Cartan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import StacksFrontier.LinearAlgebra.ExteriorPower.ScalarTower
public import Mathlib.RingTheory.Kaehler.Basic

/-! Cartan's identity for the coordinate changes with crystal coefficients.
The homotopy on a word contracts its free part and integrates its coefficient.
The coefficient of every homotopy term has zero residue. -/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Motion
open scoped TensorProduct Classical
open exteriorPower SlotKoszul
universe u
variable {R P M ι : Type u} [CommRing R] [CommRing P] [Algebra R P]
    [AddCommGroup M] [Module P M] [Module R M] [IsScalarTower R P M]
local notation "Ω" B:arg p:arg => (⋀[B]^(p) (ι →₀ B))
local notation "e" B:arg => (fun j : ι => Finsupp.single j (1 : B))
local notation "c" i:arg => contraction (Finsupp.lapply (R := R) (M := R) i)
local notation "K" p:arg => M ⊗[R] Ω R p
local notation "word" B:arg v:arg => ιMulti B _ ((e B) ∘ v)

section

private def pull (v : ι → ι →₀ P) (p : ℕ) : Ω R p →ₗ[R] Ω P p :=
  (towerMap R P (ι →₀ P) p).comp (exteriorPower.map p (Finsupp.linearCombination R v))

private theorem pull_word (v : ι → ι →₀ P) (p : ℕ) (w : Fin p → ι) :
    pull v p (ιMulti R p ((e R) ∘ w)) = ιMulti P p (v ∘ w) := by
  have he : Finsupp.linearCombination R v ∘ ((e R) ∘ w) = v ∘ w := by
    funext k
    simp only [Function.comp_apply, Finsupp.linearCombination_single, one_smul]
  rw [pull, LinearMap.comp_apply, map_apply_ιMulti, he, towerMap_ιMulti]

private theorem pull_wedge (v : ι → ι →₀ P) (j : ι) (p : ℕ) (w : Ω R p) :
    pull v (p+1) (wedgeLeft ((e R) j) p w) = wedgeLeft (v j) p (pull v p w) := by
  induction w using word_induction with
  | hz => simp only [map_zero]
  | ha _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | hw r w =>
    have he {U : Type u} (f : ι → U) :
        Fin.cons (f j) (f ∘ w) = f ∘ Fin.cons j w := by
      funext k
      cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    rw [map_smul, map_smul, map_smul, ← IsScalarTower.algebraMap_smul P r,
      ← IsScalarTower.algebraMap_smul P r, map_smul, wedgeLeft_ιMulti, he (e R), pull_word,
      pull_word, wedgeLeft_ιMulti, he]

private theorem cartan_step (i j : ι) (p : ℕ) (w : Ω R (p+1)) :
    (c i) (p+1) (wedgeLeft ((e R) j) (p+1) w) =
      (if j = i then w else 0) - wedgeLeft ((e R) j) p ((c i) p w) := by
  rw [eq_sub_iff_add_eq]
  have h := LinearMap.congr_fun
    (contraction_comp_wedgeLeft_add_wedgeLeft_comp_contraction
      (Finsupp.lapply (R := R) (M := R) i) ((e R) j) p) w
  by_cases hij : j = i <;> simpa only [hij, ite_false, ite_true, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.lapply_apply, Finsupp.single_apply, LinearMap.zero_apply,
    one_smul, zero_smul] using h

private theorem cartan_zero (i j : ι) (w : Ω R 0) :
    (c i) 0 (wedgeLeft ((e R) j) 0 w) = if j = i then w else 0 := by
  have h := LinearMap.congr_fun
    (contraction_comp_wedgeLeft_zero (Finsupp.lapply (R := R) (M := R) i) ((e R) j)) w
  by_cases hij : j = i <;> simpa only [hij, ite_false, ite_true, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.lapply_apply, Finsupp.single_apply, LinearMap.zero_apply, one_smul, zero_smul] using h

private theorem left_add (a b : ι →₀ P) (p : ℕ) (w : Ω P p) :
    wedgeLeft (a+b) p w = wedgeLeft a p w + wedgeLeft b p w := by
  apply Subtype.ext
  simp only [coe_wedgeLeft, map_add, add_mul, Submodule.coe_add]

private theorem left_switch (a b : ι →₀ P) (p : ℕ) (w : Ω P p) :
    wedgeLeft a (p+1) (wedgeLeft b p w) = -wedgeLeft b (p+1) (wedgeLeft a p w) := by
  apply eq_neg_of_add_eq_zero_left
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_wedgeLeft, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul, Submodule.coe_zero]

private theorem pull_empty (v v' : ι → ι →₀ P) (w : Ω R 0) : pull v 0 w = pull v' 0 w := by
  induction w using word_induction with
  | hz => rw [map_zero, map_zero]
  | ha _ _ h k => rw [map_add, map_add, h, k]
  | hw r w =>
    rw [map_smul, map_smul, pull_word, pull_word, show v ∘ w = v' ∘ w from funext fun k => k.elim0]

private theorem pull_change (i : ι) (v v' : ι → ι →₀ P) (s : ι →₀ P)
    (hv : ∀ j, v' j = v j + if j = i then s else 0)
    (p : ℕ) (w : Fin (p+1) → ι) :
    let z := ιMulti R (p+1) ((e R) ∘ w)
    pull v' (p+1) z = pull v (p+1) z + wedgeLeft s p (pull v p ((c i) p z)) := by
  induction p with
  | zero =>
    let t := ιMulti R 0 ((e R) ∘ (Fin.elim0 : Fin 0 → ι))
    have he : ιMulti R 1 ((e R) ∘ w) = wedgeLeft ((e R) (w 0)) 0 t := by
      unfold t
      rw [wedgeLeft_ιMulti]
      congr 1
      funext j
      exact Fin.cases rfl (fun k => k.elim0) j
    dsimp only
    rw [he, pull_wedge, pull_wedge, cartan_zero, hv, left_add, pull_empty v' v]
    split
    · rfl
    · simp only [map_zero, Subtype.ext_iff, coe_wedgeLeft, Submodule.coe_add, map_zero,
        zero_mul, Submodule.coe_zero]
  | succ p ih =>
    let u := fun k : Fin (p+1) => w k.succ
    let t := ιMulti R (p+1) ((e R) ∘ u)
    have he : ιMulti R (p+2) ((e R) ∘ w) = wedgeLeft ((e R) (w 0)) (p+1) t := by
      unfold t
      rw [wedgeLeft_ιMulti]
      congr 1
      funext j
      cases j using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, u]
    dsimp only
    rw [he, pull_wedge, pull_wedge, cartan_step, map_sub, pull_wedge, map_sub, hv, left_add,
      show pull v' (p+1) t = _ from ih u, map_add, left_switch (v (w 0)) s]
    split
    · rw [map_add, ← LinearMap.comp_apply (f := wedgeLeft s (p+1)) (g := wedgeLeft s p),
        wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply]
      unfold t
      abel
    · rw [map_zero, map_zero]
      have hz (a : Ω P (p+1)) : wedgeLeft (0 : ι →₀ P) (p+1) a = 0 := by
        apply Subtype.ext
        rw [coe_wedgeLeft, map_zero, zero_mul]; rfl
      rw [hz]
      unfold t
      abel

end

private def coeff (R : Type u) [CommRing R] {P M : Type u} [CommRing P] [Algebra R P]
    [AddCommGroup M] [Module P M] [Module R M] [IsScalarTower R P M] (x : M) :
    P →ₗ[R] M := (LinearMap.toSpanSingleton P M x).restrictScalars R

private def act (p : ℕ) (x : M) : Ω P p →ₗ[R] K p :=
  (TensorProduct.map (coeff R x) LinearMap.id).comp
    (forms_equiv R P ι p).choose.symm.toLinearMap

private theorem act_word (p : ℕ) (x : M) (s : P) (v : Fin p → ι) :
    act (R := R) p x (s • word P v) = (s • x) ⊗ₜ[R] (word R v) := by
  have h : (forms_equiv R P ι p).choose.symm (s • word P v) = s ⊗ₜ[R] (word R v) :=
    (forms_equiv R P ι p).choose.symm_apply_eq.mpr ((forms_equiv R P ι p).choose_spec s v).symm
  rw [act,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,h]
  rfl

private theorem act_basic (p : ℕ) (x : M) (v : Fin p → ι) :
    act (R := R) p x (word P v) = x ⊗ₜ[R] (word R v) := by
  simpa only [one_smul] using act_word (R := R) p x (1 : P) v

private def times (p : ℕ) (w : Ω P p) : M →ₗ[R] K p where
  toFun x := act p x w
  map_add' x y := by
    induction w using word_induction with
    | hz => simp only [map_zero,add_zero]
    | ha _ _ h g => simp only [map_add,h,g]; abel
    | hw s v => rw [act_word,act_word,act_word,smul_add,TensorProduct.add_tmul]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    induction w using word_induction with
    | hz => simp only [map_zero,smul_zero]
    | ha _ _ h g => simp only [map_add,h,g,smul_add]
    | hw s v => rw [act_word,act_word,smul_comm s r,TensorProduct.smul_tmul']

private theorem balance (p : ℕ) (x : M) (s : P) (w : Ω P p) :
    act (R := R) p (s • x) w = act p x (s • w) := by
  induction w using word_induction with
  | hz => simp only [map_zero,smul_zero]
  | ha _ _ h g => simp only [map_add,h,g,smul_add]
  | hw t v => rw [act_word,smul_smul,smul_smul,act_word,mul_comm]

private theorem act_add (p : ℕ) (x y : M) (w : Ω P p) :
    act (R := R) p (x+y) w = act p x w + act p y w :=
  map_add (times p w) x y

private theorem act_sum {κ : Type u} [Fintype κ] (p : ℕ) (x : κ → M) (w : Ω P p) :
    act (R := R) p (∑ j, x j) w = ∑ j, act p (x j) w :=
  map_sum (times p w) x Finset.univ

private theorem act_sub (p : ℕ) (x y : M) (w : Ω P p) :
    act (R := R) p (x-y) w = act p x w - act p y w :=
  map_sub (times p w) x y

variable [Fintype ι] (D : ι → P →ₗ[R] P)
private def step (p : ℕ) : Ω P p →ₗ[R] Ω P (p+1) :=
  (forms_equiv R P ι (p+1)).choose.toLinearMap.comp
    ((∑ i, TensorProduct.map (D i) (wedgeLeft ((e R) i) p)).comp
      (forms_equiv R P ι p).choose.symm.toLinearMap)

private theorem cons {Z : Type u} (v : ι → Z) (j : ι) {p : ℕ} (w : Fin p → ι) :
    Fin.cons (v j) (v ∘ w) = v ∘ Fin.cons j w := by
  funext k
  cases k using Fin.cases <;> simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ]

private theorem step_word (p : ℕ) (x : P) (v : Fin p → ι) :
    step D p (x • word P v) = ∑ i, D i x • wedgeLeft ((e P) i) p (word P v) := by
  have h : (forms_equiv R P ι p).choose.symm (x • word P v) = x ⊗ₜ[R] (word R v) :=
    (forms_equiv R P ι p).choose.symm_apply_eq.mpr ((forms_equiv R P ι p).choose_spec x v).symm
  simp only [step,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,h,LinearMap.sum_apply,
    map_sum,TensorProduct.map_tmul,wedgeLeft_ιMulti,cons (e P),cons (e R)]
  exact Finset.sum_congr rfl fun i _ => (forms_equiv R P ι (p+1)).choose_spec _ _

private theorem step_sq (hc : ∀ i j x, D i (D j x) = D j (D i x)) (p : ℕ) (w : Ω P p) :
    step D (p+1) (step D p w) = 0 := by
  induction w using word_induction with
  | hz => rw [map_zero,map_zero]
  | ha _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | hw x v =>
    rw [step_word,map_sum]
    have h (j : ι) : step D (p+1) (D j x • wedgeLeft ((e P) j) p (word P v)) =
        ∑ i, D i (D j x) • wedgeLeft ((e P) i) (p+1) (wedgeLeft ((e P) j) p (word P v)) := by
      rw [wedgeLeft_ιMulti,cons (e P),step_word]
    simp only [h]
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      dsimp only [Prod.swap]
      rw [hc j i,left_switch ((e P) j),smul_neg,neg_add_cancel]
    · rintro ⟨i,j⟩ hn eq
      obtain rfl : j = i := congrArg Prod.fst eq
      apply hn
      rw [← LinearMap.comp_apply _ _ (word P v),wedgeLeft_comp_wedgeLeft,LinearMap.zero_apply,smul_zero]
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap

variable (conn : ι → M →+ M) (d : (p : ℕ) → M ⊗[R] (⋀[R]^p (ι →₀ R)) →ₗ[R] M ⊗[R] (⋀[R]^(p+1) (ι →₀ R)))

private theorem differential
    (hl : ∀ k (s : P) x, conn k (s • x) = D k s • x + s • conn k x)
    (hd : ∀ p x (v : Fin p → ι), d p (x ⊗ₜ[R] word R v) =
      ∑ i, conn i x ⊗ₜ[R] word R (Fin.cons i v))
    (p : ℕ) (x : M) (w : Ω P p) :
    d p ((act (R := R)) p x w) = (act (R := R)) (p+1) x (step D p w) +
      ∑ i, (act (R := R)) (p+1) (conn i x) (wedgeLeft ((e P) i) p w) := by
  induction w using word_induction with
  | hz => simp only [map_zero,Finset.sum_const_zero,add_zero]
  | ha _ _ h g => simp only [map_add,h,g,Finset.sum_add_distrib]; abel
  | hw s v =>
    rw [act_word,hd,step_word,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hl,TensorProduct.add_tmul,map_smul (wedgeLeft _ _),wedgeLeft_ιMulti,cons (e P),
      act_word,act_word]

private theorem on_pull
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hl : ∀ k (s : P) x, conn k (s • x) = D k s • x + s • conn k x)
    (hd : ∀ p x (v : Fin p → ι), d p (x ⊗ₜ[R] word R v) =
      ∑ i, conn i x ⊗ₜ[R] word R (Fin.cons i v))
    (z : ι → P) (p : ℕ) (x : M) (w : Ω R p) :
    d p ((act (R := R)) p x (pull (grad D ∘ z) p w)) =
      ∑ i, (act (R := R)) (p+1) (conn i x) (wedgeLeft ((e P) i) p (pull (grad D ∘ z) p w)) := by
  have hz : step D p (pull (grad D ∘ z) p w) = 0 := by
    induction w using word_induction with
    | hz => rw [map_zero,map_zero]
    | ha _ _ h g => rw [map_add,map_add,h,g,zero_add]
    | hw r v =>
      have he := exact_step D (step D) hm (step_word D) (step_sq D hc) p 1 (z ∘ v)
      have h1 (i : ι) : D i 1 = 0 := by
        have h := hm i 1 1
        rw [mul_one,one_mul,eq_comm,add_eq_left] at h
        exact h
      simp only [one_smul, grad, h1, zero_smul, Finset.sum_const_zero] at he
      have h0 (y : Ω P p) : wedgeLeft (0 : ι →₀ P) p y = 0 := by
        apply Subtype.ext
        rw [coe_wedgeLeft,map_zero,zero_mul]; rfl
      rw [h0] at he
      rw [map_smul,pull_word,map_smul]
      exact (congrArg (r • ·) he).trans (smul_zero _)
  rw [differential D conn d hl hd,hz,map_zero,zero_add]

local notation "A" => act (R := R)

private theorem expand (p : ℕ) (w : Ω P p) (x : M) (y : P) :
    ∑ k, A (p+1) (D k y • x) (wedgeLeft ((e P) k) p w) =
      A (p+1) x (wedgeLeft (grad D y) p w) := by
  have h : wedgeLeft (grad D y) p w = ∑ k, D k y • wedgeLeft ((e P) k) p w := by
    apply Subtype.ext
    simp only [grad,coe_wedgeLeft,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,
      Submodule.coe_sum,Submodule.coe_smul_of_tower]
  simp only [h,map_sum,balance]

private theorem hom (v : ι → ι →₀ P) (I : M →ₗ[R] M) (i : ι) (p : ℕ) :
    ∃ H : K (p+1) →ₗ[R] K p, ∀ x w, H (x ⊗ₜ[R] w) =
      A p (I x) (pull v p ((c i) p w)) := by
  let f : M →ₗ[R] Ω P p →ₗ[R] K p :=
    { toFun := fun x => A p x
      map_add' := fun x y => LinearMap.ext (act_add p x y)
      map_smul' := fun s x => LinearMap.ext fun w => map_smul (times p w) s x }
  let g := ((pull (R := R) v p).comp ((c i) p))
  exact ⟨TensorProduct.lift (LinearMap.llcomp R _ _ _ |>.flip g |>.comp (f.comp I)),
    fun _ _ => rfl⟩

private def wordGrad (z : ι → P) {p : ℕ} (w : Fin p → ι) : Ω P p :=
  ιMulti P p (grad D ∘ z ∘ w)

private theorem one_move
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hl : ∀ k (s : P) x, conn k (s • x) = D k s • x + s • conn k x)
    (hd : ∀ p x (v : Fin p → ι), d p (x ⊗ₜ[R] word R v) =
      ∑ i, conn i x ⊗ₜ[R] word R (Fin.cons i v))
    (z z' : ι → P) (F G : M → M) (I : M →ₗ[R] M) (i : ι)
    (hv : ∀ j, j ≠ i → z' j = z j)
    (hI : ∀ x, I (conn i x) = G x - F x)
    (hg : ∀ x k, conn k (I x) = (∑ j, D k (z j) • I (conn j x)) +
      D k (z' i - z i) • G x) :
    ∃ H : ∀ p, K (p+1) →ₗ[R] K p,
      (∀ p x w, H p (x ⊗ₜ[R] w) = A p (I x) (pull (grad D ∘ z) p ((c i) p w))) ∧
      ∀ p (x : M) (w : Fin p → ι),
        let y := x ⊗ₜ[R] word R w
        H p (d p y) + (match p, y with
          | 0, _ => 0
          | q+1, t => d q (H q t)) =
          A p (G x) (wordGrad D z' w) - A p (F x) (wordGrad D z w) := by
  let v := grad D ∘ z
  let v' := grad D ∘ z'
  let s := grad D (z' i - z i)
  have hv' (j) : v' j = v j + if j = i then s else 0 := by
    split
    next h =>
      subst j
      ext k
      simp only [v,v',s,Function.comp_apply,Finsupp.add_apply,grad_eval,map_sub]
      abel
    next h => simp only [v,v',Function.comp_apply,hv j h,add_zero]
  choose H hH using hom v I i
  refine ⟨H,hH, fun p x w => ?_⟩
  dsimp only
  have he (B : Type u) [CommRing B] (j : ι) :
      word B (Fin.cons j w) = wedgeLeft ((e B) j) p (word B w) := by
    rw [wedgeLeft_ιMulti,cons (e B)]
  rw [hd,map_sum,show wordGrad D z' w = pull v' p (word R w) from (pull_word (R := R) v' p w).symm,
    show wordGrad D z w = pull v p (word R w) from (pull_word (R := R) v p w).symm]
  simp only [he R,hH]
  cases p with
  | zero =>
    rw [Finset.sum_eq_single i,cartan_zero,ite_eq_left rfl,hI,act_sub,pull_empty v' v,add_zero]
    · intro j _ hj
      rw [cartan_zero,ite_eq_right hj,map_zero,map_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  | succ p =>
    let u := (c i) p (word R w)
    have hh : d p (A p (I x) (pull v p u)) =
        (∑ j, A (p+1) (I (conn j x)) (wedgeLeft (v j) p (pull v p u))) +
          A (p+1) (G x) (wedgeLeft s p (pull v p u)) := by
      rw [on_pull D conn d hm hc hl hd z]
      simp only [hg,act_add,act_sum,Finset.sum_add_distrib]
      rw [Finset.sum_comm, expand D]
      exact congrArg (· + _) (Finset.sum_congr rfl (fun j _ => expand D p _ _ (z j)))
    dsimp only
    rw [hH,hh,pull_change i v v' s hv']
    simp only [cartan_step,map_sub,pull_wedge,Finset.sum_sub_distrib,map_add]
    rw [Finset.sum_eq_single i,ite_eq_left rfl,hI,act_sub]
    · unfold u
      abel
    · intro j _ hj
      rw [ite_eq_right hj,map_zero,map_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

private theorem tensor_induct {p : ℕ} (C : K p → Prop)
    (hz : C 0) (ha : ∀ x y, C x → C y → C (x+y))
    (hw : ∀ (x : M) (w : Fin p → ι), C (x ⊗ₜ[R] word R w)) (x : K p) : C x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h g => exact ha _ _ h g
  | tmul x w =>
    induction w using word_induction with
    | hz => rw [TensorProduct.tmul_zero]; exact hz
    | ha _ _ h g => rw [TensorProduct.tmul_add]; exact ha _ _ h g
    | hw r v => rw [← TensorProduct.smul_tmul]; exact hw _ _

section
variable {V : ℕ → Type u} [∀ p, AddCommGroup (V p)]

private theorem moves
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hl : ∀ k (s : P) x, conn k (s • x) = D k s • x + s • conn k x)
    (hd : ∀ p x (v : Fin p → ι), d p (x ⊗ₜ[R] word R v) =
      ∑ i, conn i x ⊗ₜ[R] word R (Fin.cons i v))
    (q : ∀ p, K p →+ V p) (vanishes : M → Prop)
    (hq : ∀ p x, vanishes x → ∀ w : Ω P p, q p (A p x w) = 0)
    (Y : ι → P) (U : P →+* P)
    (h : Integrals R (fun i => (D i).toAddMonoidHom) conn Y U vanishes)
    (S : Finset ι) :
    let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
    ∃ H : ∀ p, K (p+1) →ₗ[R] K p, (∀ p y, q p (H p y) = 0) ∧
      ∀ p (x : M) (w : Fin p → ι),
        let y := x ⊗ₜ[R] word R w
        H p (d p y) + (match p, y with
          | 0, _ => 0
          | q+1, t => d q (H q t)) =
          A p (h.F S x) (wordGrad D (z S) w) - A p (h.F ∅ x) (wordGrad D (z ∅) w) := by
  intro z
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun p => 0, fun p y => map_zero _, fun p x w => ?_⟩
    cases p <;> simp only [LinearMap.zero_apply,map_zero,add_zero,sub_self]
  | @insert i S hi ih =>
    obtain ⟨H,hH,h0⟩ := ih
    obtain ⟨I,hI,he,hg⟩ := h.move S i hi
    have hv (j : ι) (hj : j ≠ i) : z (insert i S) j = z S j := by
      simp only [z,Finset.mem_insert,hj,false_or]
    obtain ⟨J,hJ,h1⟩ := one_move D conn d hm hc hl hd (z S) (z (insert i S))
      (h.F S) (h.F (insert i S)) I i hv he hg
    have hj (p) (y : K (p+1)) : q p (J p y) = 0 := by
      induction y using tensor_induct with
      | hz => rw [map_zero,map_zero]
      | ha _ _ h g => rw [map_add,map_add,h,g,add_zero]
      | hw x w => rw [hJ,hq _ _ (hI x)]
    refine ⟨fun p => J p + H p, fun p y => ?_, fun p x w => ?_⟩
    · rw [LinearMap.add_apply,map_add,hj,hH,add_zero]
    · have heq := congrArg₂ (· + ·) (h1 p x w) (h0 p x w)
      rw [sub_add_sub_cancel] at heq
      refine Eq.trans ?_ heq
      cases p <;> simp only [LinearMap.add_apply,map_add,add_zero]; abel

end

section
variable {B : Type u} [CommRing B] [Algebra R B] [Algebra P B] (s : B →ₐ[R] P)
local notation "Red" p:arg => (B ⊗[P] M) ⊗[B] (⋀[B]^(p) (KaehlerDifferential R B))
local notation "dB" => KaehlerDifferential.D R B

private theorem lift_grad
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x) :
    ∃ v : Ω[B⁄R] →ₛₗ[s.toRingHom] (ι →₀ P), ∀ b, v (dB b) = grad D (s b) := by
  let : Module B (ι →₀ P) := Module.compHom _ s.toRingHom
  let : IsScalarTower R B (ι →₀ P) := IsScalarTower.of_algebraMap_smul fun r w => by
    change s (algebraMap R B r) • w = r • w
    rw [s.commutes,algebraMap_smul]
  let f : B →ₗ[R] (ι →₀ P) :=
    { toFun := fun b => grad D (s b)
      map_add' := fun a b => by
        ext i
        rw [map_add, Finsupp.add_apply, grad_eval, grad_eval, grad_eval, map_add]
      map_smul' := fun a b => by
        change grad D (s (a • b)) = a • grad D (s b)
        ext i
        rw [map_smul, Finsupp.smul_apply, grad_eval, grad_eval, map_smul] }
  let g : Derivation R B (ι →₀ P) := Derivation.mk' f (fun a b => by
    change grad D (s (a*b)) = s a • grad D (s b) + s b • grad D (s a)
    ext i
    rw [map_mul, grad_eval, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      grad_eval, grad_eval, hD, smul_eq_mul, smul_eq_mul])
  let u := g.liftKaehlerDifferential
  exact ⟨{ toFun := u, map_add' := map_add _, map_smul' := map_smul u },
    fun b => g.liftKaehlerDifferential_comp_D b⟩

private theorem lift_coeff (F : M →+ M)
    (hf : ∀ (r : P) x, F (r • x) = s (algebraMap P B r) • F x) :
    ∃ u : (B ⊗[P] M) →+ M, (∀ x, u (1 ⊗ₜ[P] x) = F x) ∧
      ∀ (b : B) y, u (b • y) = s b • u y := by
  let t : B →+ M →+ M :=
    { toFun := fun b => s b • F
      map_zero' := by rw [map_zero,zero_smul]
      map_add' := fun a b => by rw [map_add,add_smul] }
  have ht (r : P) (b : B) (x : M) : t (r • b) x = t b (r • x) := by
    change s (r • b) • F x = s b • F (r • x)
    rw [hf,Algebra.smul_def,map_mul,mul_comm,mul_smul]
  let u := TensorProduct.liftAddHom t ht
  have hu (b : B) (x : M) : u (b ⊗ₜ[P] x) = s b • F x := rfl
  refine ⟨u,fun x => by rw [hu,map_one,one_smul],fun b y => ?_⟩
  induction y using TensorProduct.inductionOn with
  | add _ _ h g => rw [smul_add,map_add,h,g,map_add,smul_add]
  | tmul a x => rw [TensorProduct.smul_tmul',hu,hu,smul_eq_mul,map_mul,mul_smul]

private theorem lift_forms
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (F : M →+ M) (hf : ∀ (r : P) x, F (r • x) = s (algebraMap P B r) • F x)
    (p : ℕ) :
    ∃ b : Red p →+ K p, ∀ (x : M) (w : Fin p → B),
      b ((1 ⊗ₜ[P] x) ⊗ₜ[B] ιMulti B p ((dB) ∘ w)) =
        A p (F x) (ιMulti P p (grad D ∘ s ∘ w)) := by
  obtain ⟨u,hu,hs⟩ := lift_coeff s F hf
  obtain ⟨v,hv⟩ := lift_grad D s hm
  let l := ExteriorAlgebra.powMapₛₗ p s.toRingHom v
  let a : (B ⊗[P] M) →+ (⋀[B]^p Ω[B⁄R]) →+ K p :=
    { toFun := fun y => (A p (u y)).toAddMonoidHom.comp l.toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro w
        change A p (u 0) (l w) = 0
        rw [map_zero]; exact map_zero (times (M := M) (R := R) p (l w))
      map_add' := fun y z => by
        apply AddMonoidHom.ext
        intro w
        change A p (u (y+z)) (l w) = A p (u y) (l w) + A p (u z) (l w)
        rw [map_add,act_add] }
  have ha (b : B) (y : B ⊗[P] M) (w : ⋀[B]^p Ω[B⁄R]) :
      a (b • y) w = a y (b • w) := by
    change A p (u (b • y)) (l w) = A p (u y) (l (b • w))
    rw [hs,balance,map_smulₛₗ l]
    rfl
  refine ⟨TensorProduct.liftAddHom a ha,fun x w => ?_⟩
  change A p (u (1 ⊗ₜ[P] x)) (l _) = _
  rw [hu]
  unfold l
  rw [ExteriorAlgebra.powMapₛₗ_ιMulti]
  simp only [Function.comp_def,hv]

/-- Exactness in the kernel of reduction of a Koszul complex. Integrating
the coefficient and contracting a word gives a primitive in this same
kernel. The other endpoint factors through the reduced forms. -/
public theorem kernel
    (hm : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hl : ∀ k (r : P) x, conn k (r • x) = D k r • x + r • conn k x)
    (hd : ∀ p x (v : Fin p → ι), d p (x ⊗ₜ[R] word R v) =
      ∑ i, conn i x ⊗ₜ[R] word R (Fin.cons i v))
    (q : ∀ p, K p →+ Red p)
    (Y : ι → P) (hY : ∀ k j, D k (Y j) = if k = j then 1 else 0)
    (hq : ∀ p x (v : Fin p → ι), q p (x ⊗ₜ[R] word R v) =
      ((1 : B) ⊗ₜ[P] x) ⊗ₜ[B] ιMulti B p ((dB) ∘ algebraMap P B ∘ Y ∘ v))
    (h : Integrals R (fun i => (D i).toAddMonoidHom) conn Y
      (s.toRingHom.comp (algebraMap P B)) (fun x => (1 : B) ⊗ₜ[P] x = 0))
    (p : ℕ) (x : K p) (hx : q p x = 0) (hdx : d p x = 0) :
    match p,x with
    | 0,x => x = 0
    | j+1,x => ∃ y, q j y = 0 ∧ d j y = x := by
  let U := s.toRingHom.comp (algebraMap P B)
  let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
  have hq' (p) (x : M) (hx : (1 : B) ⊗ₜ[P] x = 0) (w : Ω P p) : q p (A p x w) = 0 := by
    induction w using word_induction with
    | hz => rw [map_zero,map_zero]
    | ha _ _ h g => rw [map_add,map_add,h,g,zero_add]
    | hw r v =>
      rw [act_word,hq,← TensorProduct.smul_tmul,← TensorProduct.smul_tmul',
        hx,smul_zero,TensorProduct.zero_tmul]
  obtain ⟨H,hH,he⟩ := moves D conn d hm hc hl hd (V := fun p => Red p) q _ hq' Y U h Finset.univ
  have hy : grad D ∘ z ∅ = e P := by
    funext j
    ext k
    simp only [Function.comp_apply,z,Finset.notMem_empty,ite_false,grad_eval,hY,Finsupp.single_apply]
    by_cases h : j = k
    · subst j; rfl
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  let F : M →+ M := AddMonoidHom.mk' (h.F Finset.univ) h.add
  obtain ⟨b,hb⟩ := lift_forms D s hm F h.finish p
  have ht (x : M) (w : Fin p → ι) :
      A p (h.F Finset.univ x) (wordGrad D (z Finset.univ) w) -
        A p (h.F ∅ x) (wordGrad D (z ∅) w) =
        b (q p (x ⊗ₜ[R] word R w)) - (x ⊗ₜ[R] word R w) := by
    have hz : z Finset.univ = s ∘ algebraMap P B ∘ Y := funext fun j => ite_eq_left (Finset.mem_univ _)
    rw [hq,hb,h.start,hz,wordGrad,wordGrad,← Function.comp_assoc (grad D) (z ∅),hy,act_basic]
    rfl
  have hs (y : K p) :
      H p (d p y) + (match p, y with
        | 0, _ => 0
        | j+1,t => d j (H j t)) = b (q p y) - y := by
    induction y using tensor_induct with
    | hw x w => have eq := (he p x w).trans (ht x w); cases p <;> exact eq
    | hz => cases p <;> simp only [map_zero,sub_zero,zero_add]
    | ha x y u v =>
      cases p <;> simp only [map_add,add_zero] at u v ⊢
      · rw [u,v]; abel
      · rw [add_add_add_comm,u,v]; abel
  have h' := hs x
  rw [hdx,map_zero,zero_add,hx,map_zero,zero_sub] at h'
  cases p with
  | zero => exact neg_eq_zero.mp h'.symm
  | succ p => exact ⟨-H p x,by rw [map_neg,hH,neg_zero],by change d p (H p x) = -x at h'; rw [map_neg,h',neg_neg]⟩

end
end Masullo.ADIV.UncompletedCoefficientComparison.First.Motion
