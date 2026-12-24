module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShufflePaths
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# The complementary coordinate of a shuffle

The first projection distinguishes paths. To compute the other one, expand
the universal shuffle using the cone recursion, then compare the coefficient
of each simplex with the expansion in terms of paths.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.ShuffleCut
open CategoryTheory MonoidalCategory Limits Simplicial SSet SSet.stdSimplex SimplicialShuffle

variable {p q n : ℕ}

private theorem unique (s t : Path p q n)
    (e : ∀ i, s.fst.toOrderHom i = t.fst.toOrderHom i) : s = t := by
  induction s with
  | nil => cases t; rfl
  | h s ih | v s ih =>
    cases t
    all_goals
      have e₀ := e (Fin.succ 0)
      simp only [Path.fst_h_succ, Path.fst_v_succ, Path.fst_zero] at e₀
      first
      | exact (Fin.succ_ne_zero _ e₀).elim
      | exact (Fin.succ_ne_zero _ e₀.symm).elim
      | apply congrArg _ (ih _ ?_)
        intro i
        simpa only [Path.fst_h_succ, Path.fst_v_succ, Fin.succ_inj] using e i.succ

private def dual : {p q n : ℕ} → Path p q n → Path q p n
  | _,_,_,.nil => .nil
  | _,_,_,.h s => .v (dual s)
  | _,_,_,.v s => .h (dual s)

private def model (s : Path p q n) : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌ :=
  (objEquiv.symm s.fst, objEquiv.symm (dual s).fst)

private lemma first_zero (a : (Δ[p] : SSet.{0}) _⦋n+1+1⦌)
    (b : (Δ[p] : SSet.{0}) _⦋n⦌) (h : Δ[p].δ 0 a = cone b) :
    (Δ[p].δ (Fin.succ 0) a) 0 = 0 := by
  rw [δ_apply, Fin.succ_succAbove_zero]
  have h₀ := congrArg (fun z : (Δ[p] : SSet.{0}) _⦋n+1⦌ => z 0) h
  dsimp only at h₀
  rw [δ_apply, Fin.succAbove_zero, cone_apply_zero] at h₀
  exact le_antisymm ((monotone_apply a (Fin.zero_le _)).trans (le_of_eq h₀)) (Fin.zero_le _)

private lemma cone_unique (a : (Δ[p] : SSet.{0}) _⦋n+1⦌)
    (b : (Δ[p] : SSet.{0}) _⦋n⦌) (h : Δ[p].δ 0 a = b) (z : a 0 = 0) :
    a = cone b := by
  subst b
  apply stdSimplex.ext
  intro i
  cases i using Fin.cases with
  | zero => rw [z, cone_apply_zero]
  | succ i => rw [cone_apply_succ, δ_apply, Fin.succAbove_zero]

-- The exposed face identities suffice to recover the two coordinates of the cone.
-- Prepend a zero first, then delete the second vertex.
private lemma prodCone_eq (z : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌) :
    prodCone z = (cone z.1, cone z.2) := by
  let w : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n+1⦌ := (cone z.1, cone z.2)
  have hw : ((Δ[p] : SSet.{0}) ⊗ Δ[q]).δ 0 w = z :=
    Prod.ext (δ_zero_cone _) (δ_zero_cone _)
  have h := δ_succ_prodCone w 0
  rw [hw] at h
  refine Prod.ext (cone_unique _ _ (congrArg Prod.fst (δ_zero_prodCone z)) ?_)
    (cone_unique _ _ (congrArg Prod.snd (δ_zero_prodCone z)) ?_)
  · rw [← h]
    exact first_zero (prodCone w).1 z.1 (congrArg Prod.fst (δ_zero_prodCone w))
  · rw [← h]
    exact first_zero (prodCone w).2 z.2 (congrArg Prod.snd (δ_zero_prodCone w))

private theorem increase (s : Path p q n) :
    (objEquiv.symm s.h.fst : (Δ[p+1] : SSet.{0}) _⦋n+1⦌) =
      cone ((stdSimplex.δ 0).app _ (objEquiv.symm s.fst)) := by
  apply stdSimplex.ext
  intro i
  cases i using Fin.cases with
  | zero => rw [cone_apply_zero]; exact s.h.fst_zero
  | succ i => rw [cone_apply_succ]; exact s.fst_h_succ i

private theorem repeatFirst (s : Path p q n) :
    (objEquiv.symm s.v.fst : (Δ[p] : SSet.{0}) _⦋n+1⦌) =
      cone (objEquiv.symm s.fst) := by
  apply stdSimplex.ext
  intro i
  cases i using Fin.cases with
  | zero => rw [cone_apply_zero]; exact s.v.fst_zero
  | succ i => rw [cone_apply_succ]; exact s.fst_v_succ i

private theorem model_h (s : Path p q n) :
    model s.h = prodCone ((stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})).app _ (model s)) := by
  rw [prodCone_eq, model, dual, increase, repeatFirst]
  rfl

private theorem model_v (s : Path p q n) :
    model s.v = prodCone (((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0).app _ (model s)) := by
  rw [prodCone_eq, model, dual, increase, repeatFirst]
  rfl

local notation "T" => ModuleCat.of ℤ ℤ

open Path
private def term (s : Path p q n) :
    T ⟶ (((Δ[p] : SSet.{0}) ⊗ Δ[q]).chainComplex T).X n :=
  s.sign • ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (model s)

private theorem term_h (s : Path p q n) :
    term (h s) = term s ≫
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})) T).f n ≫
        prodConeChain (p+1) q T n := by
  simp [term, Path.sign, model_h]

private theorem term_v (s : Path p q n) :
    term (v s) = (-1 : ℤ)^p • term s ≫
      (chainComplexMap ((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0) T).f n ≫
        prodConeChain p (q+1) T n := by
  simp [term, Path.sign, model_v, mul_smul]

/-- Identify the explicit signed sum with the universal chain whose boundary
is computed in TauCeti. -/
private theorem expansion (p q n : ℕ) (e : p+q = n) :
    shuffleChain.{0} T p q n e =
      ∑ s : Path p q n, s.sign • ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (model s) := by
  change _ = ∑ s : Path p q n, term s
  induction n generalizing p q with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [Fintype.sum_eq_single nil, shuffleChain_zero_zero T e (model .nil), term, sign, one_smul]
    intro s hs
    cases s; exact (hs rfl).elim
  | succ n ih =>
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [shuffleChain_zero_succ, ih, Fintype.sum_eq_single (col (q+1)),
        Fintype.sum_eq_single (col q), show col (q+1) = (col q).v from (eq_col (col q).v rfl).symm, term_v, pow_zero, one_smul]
      all_goals exact fun s hs => (hs (eq_col s rfl)).elim
    · obtain rfl : p = n := by omega
      rw [shuffleChain_succ_zero, ih, Fintype.sum_eq_single (row (p+1)),
        Fintype.sum_eq_single (row p), show row (p+1) = (row p).h from (eq_row (row p).h rfl).symm, term_h]
      all_goals exact fun s hs => (hs (eq_row s rfl)).elim
    · rw [shuffleChain_succ_succ, ih, ih, sum_split]
      simp only [term_h, term_v, Preadditive.sum_comp, Finset.smul_sum]

private theorem nonzero (s : Path p q n) : s.sign ≠ 0 := by
  induction s <;> simp [Path.sign, *]

private theorem first (s t : Path p q n) (e : s.simplex.1 = t.simplex.1) : s = t :=
  unique s t (fun i => congrArg (fun x : (Δ[p] : SSet.{0}) _⦋n⦌ => x i) e)

private theorem agree (s : Path p q n) : s.simplex = model s := by
  classical
  by_contra h
  let X := ((Δ[p] : SSet.{0}) ⊗ Δ[q])
  let f : (X.chainComplex T).X n ⟶ T :=
    Sigma.desc fun x : X _⦋n⦌ => if x = s.simplex then 𝟙 T else 0
  have a (x : X _⦋n⦌) : X.ιChainComplex (R := T) x ≫ f =
      if x = s.simplex then 𝟙 T else 0 := Sigma.ι_comp_desc _ _
  have b (t : Path p q n) : model t ≠ s.simplex := by
    intro e
    have he := congrArg Prod.fst e
    have ht : t = s := first t s he
    subst t
    exact h e.symm
  have c (t : Path p q n) : t.simplex = s.simplex ↔ t = s :=
    ⟨fun e => first t s (congrArg Prod.fst e), fun e => e ▸ rfl⟩
  have g := congrArg (fun l => l ≫ f)
    ((Path.expansion T p q n s.length).symm.trans (expansion p q n s.length))
  dsimp only [X] at a
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, a, c, b, ite_false,
    smul_zero, Finset.sum_const_zero, smul_ite, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at g
  have hg := congrArg (fun l : T ⟶ T => l (1 : ℤ)) g
  exact nonzero s (by simpa using hg)

private theorem snd_eq (s : Path p q n) : s.snd = (dual s).fst :=
  objEquiv.symm.injective (congrArg Prod.snd (agree s))

theorem snd_h_succ (s : Path p q n) (i : Fin (n+1)) :
    s.h.snd.toOrderHom i.succ = s.snd.toOrderHom i := by
  rw [snd_eq, dual, Path.fst_v_succ, ← snd_eq]

theorem snd_v_succ (s : Path p q n) (i : Fin (n+1)) :
    s.v.snd.toOrderHom i.succ = (s.snd.toOrderHom i).succ := by
  rw [snd_eq, dual, Path.fst_h_succ, ← snd_eq]

end Masullo.Complete.EInfinity.ShuffleCut
