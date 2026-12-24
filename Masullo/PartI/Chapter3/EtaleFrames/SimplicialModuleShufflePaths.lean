module

public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# Ordered shuffles

A word records its two multiplicities and its length. The length index lets the
degeneracy maps compose without transports. The two readings of a three-letter
word give the reindexing for associativity.
-/

public section

noncomputable section

open CategoryTheory Simplicial SSet SSet.stdSimplex

namespace Masullo.Complete.SimplicialShuffle

/-- Paper: RS Proposition 2.16, p. 9. The horizontal and vertical steps mark
the two complementary ordered subsets of the positions in a shuffle. -/
inductive Path : ℕ → ℕ → ℕ → Type
  | nil : Path 0 0 0
  | h {p q n} : Path p q n → Path (p+1) q (n+1)
  | v {p q n} : Path p q n → Path p (q+1) (n+1)

namespace Path
variable {p q r m n k : ℕ}

theorem length (s : Path p q n) : p + q = n := by
  induction s <;> omega

private def split (p q n : ℕ) :
    Path (p+1) (q+1) (n+1) ≃ Path p (q+1) n ⊕ Path (p+1) q n where
  toFun
    | .h s => .inl s
    | .v s => .inr s
  invFun := Sum.elim h v
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

def row : (p : ℕ) → Path p 0 p
  | 0 => nil
  | i+1 => h (row i)

def col : (q : ℕ) → Path 0 q q
  | 0 => nil
  | i+1 => v (col i)

theorem eq_row (s : Path p 0 n) (e : p = n) : s = e ▸ row p := by
  subst n
  induction p with
  | zero => cases s; rfl
  | succ p ih => cases s with | h t => exact congrArg h (ih t)

theorem eq_col (s : Path 0 q n) (e : q = n) : s = e ▸ col q := by
  subst n
  induction q with
  | zero => cases s; rfl
  | succ q ih => cases s with | v t => exact congrArg v (ih t)

theorem finitePath (p q n : ℕ) : Finite (Path p q n) := by
  by_cases e : p+q = n
  · induction n generalizing p q with
    | zero =>
      obtain rfl : p = 0 := by omega
      obtain rfl : q = 0 := by omega
      exact Finite.of_surjective (fun _ : Unit => nil) fun s => ⟨(), (eq_row s rfl).symm⟩
    | succ n ih =>
      cases p with
      | zero =>
        obtain rfl : q = n+1 := by omega
        exact Finite.of_surjective (fun _ : Unit => col (n+1)) fun s => ⟨(), (eq_col s rfl).symm⟩
      | succ p =>
        cases q with
        | zero =>
          obtain rfl : p = n := by omega
          exact Finite.of_surjective (fun _ : Unit => row (p+1)) fun s => ⟨(), (eq_row s rfl).symm⟩
        | succ q =>
          let h₁ := @Fintype.ofFinite _ (ih p (q+1) (by omega))
          let h₂ := @Fintype.ofFinite _ (ih (p+1) q (by omega))
          exact Finite.of_equiv _ (split p q n).symm
  · exact Finite.of_injective (fun s => (e (length s)).elim : Path p q n → Empty)
      (fun s => (e s.length).elim)

instance instFintype : Fintype (Path p q n) :=
  letI := finitePath p q n
  Fintype.ofFinite _

theorem sum_split {D : Type*} [AddCommMonoid D] (f : Path (p+1) (q+1) (n+1) → D) :
    ∑ s, f s = (∑ s, f (h s)) + ∑ s, f (v s) := by
  rw [← Equiv.sum_comp (split p q n).symm f, Fintype.sum_sum_type]
  rfl

/-- Paper: RS Proposition 2.16, p. 9. Prepending a vertical step makes
one inversion for each remaining horizontal step. -/
@[expose] def sign : {p q n : ℕ} → Path p q n → ℤ
  | _, _, _, .nil => 1
  | _, _, _, .h s => sign s
  | p, _, _, .v s => (-1)^p * sign s

private def inc (x : (Δ[p] : SSet.{0}) _⦋n⦌) : (Δ[p+1] : SSet.{0}) _⦋n+1⦌ :=
  cone ((stdSimplex.δ 0).app _ x)

private def stay (x : (Δ[p] : SSet.{0}) _⦋n⦌) : (Δ[p] : SSet.{0}) _⦋n+1⦌ :=
  cone x

private def x : {p q n : ℕ} → Path p q n → (Δ[p] : SSet.{0}) _⦋n⦌
  | _, _, _, .nil => objEquiv.symm (𝟙 _)
  | _, _, _, .h s => inc (x s)
  | _, _, _, .v s => stay (x s)

private def y : {p q n : ℕ} → Path p q n → (Δ[q] : SSet.{0}) _⦋n⦌
  | _, _, _, .nil => objEquiv.symm (𝟙 _)
  | _, _, _, .h s => stay (y s)
  | _, _, _, .v s => inc (y s)

/-- The first degeneracy operator, repeating a vertex at each vertical step. -/
def fst (s : Path p q n) : ⦋n⦌ ⟶ ⦋p⦌ := objEquiv s.x

/-- The second degeneracy operator, repeating a vertex at each horizontal step. -/
def snd (s : Path p q n) : ⦋n⦌ ⟶ ⦋q⦌ := objEquiv s.y

private lemma inc_succ (a : (Δ[p] : SSet.{0}) _⦋n⦌) (i : Fin (n+1)) :
    (inc a) i.succ = (a i).succ := by
  rw [inc, cone_apply_succ]
  rfl

private lemma inc_id (p : ℕ) :
    inc (objEquiv.symm (𝟙 ⦋p⦌) : (Δ[p] : SSet.{0}) _⦋p⦌) = objEquiv.symm (𝟙 _) :=
  cone_δ_zero_yonedaEquiv_id p

theorem row_fst (p : ℕ) : (row p).fst = 𝟙 _ := by
  suffices (row p).x = objEquiv.symm (𝟙 _) by rw [fst, this, Equiv.apply_symm_apply]
  induction p with
  | zero => rfl
  | succ p ih => rw [row, x, ih, inc_id]

theorem col_snd (q : ℕ) : (col q).snd = 𝟙 _ := by
  suffices (col q).y = objEquiv.symm (𝟙 _) by rw [snd, this, Equiv.apply_symm_apply]
  induction q with
  | zero => rfl
  | succ q ih => rw [col, y, ih, inc_id]

theorem row_sign (p : ℕ) : (row p).sign = 1 := by
  induction p <;> simp [row, sign, *]

theorem col_sign (q : ℕ) : (col q).sign = 1 := by
  induction q <;> simp [col, sign, *]


private lemma stay_zero (a : (Δ[p] : SSet.{0}) _⦋n⦌) : (stay a) 0 = 0 :=
  cone_apply_zero a

private lemma stay_succ (a : (Δ[p] : SSet.{0}) _⦋n⦌) (i : Fin (n+1)) :
    (stay a) i.succ = a i := cone_apply_succ a i

private lemma inc_zero (a : (Δ[p] : SSet.{0}) _⦋n⦌) : (inc a) 0 = 0 :=
  cone_apply_zero _

private lemma x_zero (s : Path p q n) : s.x 0 = 0 := by
  cases s <;> simp only [x, inc_zero, stay_zero]
  rfl

private lemma y_zero (s : Path p q n) : s.y 0 = 0 := by
  cases s <;> simp only [y, inc_zero, stay_zero]
  rfl

/-- Interchanging labels gives the shuffle used for the signed interchange. -/
def swap : {p q n : ℕ} → Path p q n → Path q p n
  | _, _, _, .nil => nil
  | _, _, _, .h s => v (swap s)
  | _, _, _, .v s => h (swap s)

theorem swap_swap (s : Path p q n) : s.swap.swap = s := by
  induction s <;> simp [swap, *]

@[expose] def swapEquiv : Path p q n ≃ Path q p n := ⟨swap, swap, swap_swap, swap_swap⟩

theorem swap_fst (s : Path p q n) : s.swap.fst = s.snd := by
  suffices s.swap.x = s.y by rw [fst, snd, this]
  induction s <;> simp [swap, x, y, *]

theorem swap_snd (s : Path p q n) : s.swap.snd = s.fst := by
  rw [← swap_fst, swap_swap]

/-- Starting with a horizontal step advances the first projection. -/
theorem fst_h_succ (s : Path p q n) (i : Fin (n+1)) :
    s.h.fst.toOrderHom i.succ = (s.fst.toOrderHom i).succ := by
  change (h s).x i.succ = (s.x i).succ
  rw [x, inc_succ]

/-- Starting with a vertical step repeats the initial vertex of the first projection. -/
theorem fst_v_succ (s : Path p q n) (i : Fin (n+1)) :
    s.v.fst.toOrderHom i.succ = s.fst.toOrderHom i := by
  change (v s).x i.succ = s.x i
  rw [x, stay_succ]

theorem fst_zero (s : Path p q n) : s.fst.toOrderHom 0 = 0 := x_zero s

/-- Both projections are surjections in the simplex category, so they
act by composites of degeneracies on any simplicial object. -/
theorem fst_epi (s : Path p q n) : Epi s.fst := by
  rw [SimplexCategory.epi_iff_surjective]
  induction s with
  | nil => exact fun i => ⟨i, rfl⟩
  | h s ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨0, fst_zero _⟩
    | succ i =>
      obtain ⟨j, rfl⟩ := ih i
      exact ⟨j.succ, fst_h_succ s j⟩
  | v s ih =>
    intro i
    obtain ⟨j, rfl⟩ := ih i
    exact ⟨j.succ, fst_v_succ s j⟩

theorem snd_epi (s : Path p q n) : Epi s.snd := by
  rw [← swap_fst]
  exact fst_epi _

theorem swap_sign (s : Path p q n) : s.sign = (-1 : ℤ)^(p*q) * s.swap.sign := by
  induction s with
  | nil => simp [sign, swap]
  | @h p q n s ih =>
    rw [sign, swap, sign, Nat.succ_mul, pow_add, ih]
    have e : (-1 : ℤ)^q * (-1)^q = 1 := by rw [← mul_pow]; simp
    rw [mul_assoc, ← mul_assoc _ _ s.swap.sign, e, one_mul]
  | v s ih => rw [sign, swap, sign, Nat.mul_succ, pow_add, ih]; ac_rfl

/-- Ordered three-block shuffles, with one constructor for each possible first label. -/
inductive Three : ℕ → ℕ → ℕ → ℕ → Type
  | nil : Three 0 0 0 0
  | a {p q r n : ℕ} : Three p q r n → Three (p+1) q r (n+1)
  | b {p q r n : ℕ} : Three p q r n → Three p (q+1) r (n+1)
  | c {p q r n : ℕ} : Three p q r n → Three p q (r+1) (n+1)

namespace Three

def packL : {p q r m n : ℕ} → Path m r n → Path p q m → Three p q r n
  | _, _, _, _, _, .nil, .nil => nil
  | _, _, _, _, _, .h s, .h t => a (packL s t)
  | _, _, _, _, _, .h s, .v t => b (packL s t)
  | _, _, _, _, _, .v s, t => c (packL s t)

def packR : {p q r k n : ℕ} → Path p k n → Path q r k → Three p q r n
  | _, _, _, _, _, .nil, .nil => nil
  | _, _, _, _, _, .h s, t => a (packR s t)
  | _, _, _, _, _, .v s, .h t => b (packR s t)
  | _, _, _, _, _, .v s, .v t => c (packR s t)

def readL : {p q r m n : ℕ} → Three p q r n → p+q = m → Path p q m × Path m r n
  | _, _, _, _, _, .c s, e =>
    let t := readL s e
    (t.1, t.2.v)
  | _, _, _, 0, _, .nil, _ => (.nil, .nil)
  | _, _, _, m+1, _, .a s, _ =>
    let t := readL s (m := m) (by omega)
    (t.1.h, t.2.h)
  | _, _, _, m+1, _, .b s, _ =>
    let t := readL s (m := m) (by omega)
    (t.1.v, t.2.h)
  | _, _, _, _+1, _, .nil, e | _, _, _, 0, _, .a _, e | _, _, _, 0, _, .b _, e =>
    absurd e (by omega)

def readR : {p q r k n : ℕ} → Three p q r n → q+r = k → Path q r k × Path p k n
  | _, _, _, _, _, .a s, e =>
    let t := readR s e
    (t.1, t.2.h)
  | _, _, _, 0, _, .nil, _ => (.nil, .nil)
  | _, _, _, k+1, _, .b s, _ =>
    let t := readR s (k := k) (by omega)
    (t.1.h, t.2.v)
  | _, _, _, k+1, _, .c s, _ =>
    let t := readR s (k := k) (by omega)
    (t.1.v, t.2.v)
  | _, _, _, _+1, _, .nil, e | _, _, _, 0, _, .b _, e | _, _, _, 0, _, .c _, e =>
    absurd e (by omega)

private theorem readL_pack (s : Path m r n) (t : Path p q m) (e : p+q = m) :
    (packL s t).readL e = (t, s) := by
  induction s generalizing p q with
  | nil => cases t; rfl
  | h s ih => cases t <;> simp [packL, readL, ih]
  | v s ih => simp [packL, readL, ih]

private theorem readR_pack (s : Path p k n) (t : Path q r k) (e : q+r = k) :
    (packR s t).readR e = (t, s) := by
  induction s generalizing q r with
  | nil => cases t; rfl
  | v s ih => cases t <;> simp [packR, readR, ih]
  | h s ih => simp [packR, readR, ih]

private theorem pack_readL (s : Three p q r n) (e : p+q = m) :
    packL (s.readL e).2 (s.readL e).1 = s := by
  induction s generalizing m with
  | nil => subst m; rfl
  | c s ih => simp only [readL, packL, ih]
  | a s ih | b s ih => cases m with
    | zero => omega
    | succ m => simp only [readL, packL, ih]

private theorem pack_readR (s : Three p q r n) (e : q+r = k) :
    packR (s.readR e).2 (s.readR e).1 = s := by
  induction s generalizing k with
  | nil => subst k; rfl
  | a s ih => simp only [readR, packR, ih]
  | b s ih | c s ih => cases k with
    | zero => omega
    | succ k => simp only [readR, packR, ih]

/-- Read the first two labels as a single block. -/
def left (e : p+q = m) : Path p q m × Path m r n ≃ Three p q r n :=
  ⟨fun t => packL t.2 t.1, fun s => s.readL e,
    fun t => readL_pack t.2 t.1 e, fun s => pack_readL s e⟩

/-- Read the last two labels as a single block. -/
def right (e : q+r = k) : Path q r k × Path p k n ≃ Three p q r n :=
  ⟨fun t => packR t.2 t.1, fun s => s.readR e,
    fun t => readR_pack t.2 t.1 e, fun s => pack_readR s e⟩


private theorem indices (s : Three p q r n) (e : p+q = m) (d : q+r = k) (i : Fin (n+1)) :
    (s.readL e).1.x ((s.readL e).2.x i) = (s.readR d).2.x i ∧
    (s.readL e).1.y ((s.readL e).2.x i) = (s.readR d).1.x ((s.readR d).2.y i) ∧
    (s.readL e).2.y i = (s.readR d).1.y ((s.readR d).2.y i) := by
  induction s generalizing m k with
  | nil => subst m k; exact ⟨rfl, rfl, rfl⟩
  | a s ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [readL, readR]
      cases i using Fin.cases with
      | zero => simp only [x_zero, y_zero, and_self]
      | succ i =>
        obtain ⟨h₁, h₂, h₃⟩ := ih (m := m) (by omega) d i
        simp only [x, y, inc_succ, stay_succ, h₁, h₂, h₃, and_self]
  | b s ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [readL, readR]
        cases i using Fin.cases with
        | zero => simp only [x_zero, y_zero, and_self]
        | succ i =>
          obtain ⟨h₁, h₂, h₃⟩ := ih (m := m) (k := k) (by omega) (by omega) i
          simp only [x, y, inc_succ, stay_succ, h₁, h₂, h₃, and_self]
  | c s ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [readL, readR]
      cases i using Fin.cases with
      | zero => simp only [x_zero, y_zero, and_self]
      | succ i =>
        obtain ⟨h₁, h₂, h₃⟩ := ih (k := k) e (by omega) i
        simp only [x, y, inc_succ, stay_succ, h₁, h₂, h₃, and_self]

theorem signs (s : Three p q r n) (e : p+q = m) (d : q+r = k) :
    (s.readL e).1.sign * (s.readL e).2.sign =
      (s.readR d).1.sign * (s.readR d).2.sign := by
  induction s generalizing m k with
  | nil => subst m k; rfl
  | a s ih =>
    cases m with
    | zero => omega
    | succ m => rw [readL, readR]; exact ih (m := m) (by omega) d
  | b s ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [readL, readR]
        simp only [sign]
        rw [mul_assoc, ih, mul_left_comm]
  | c s ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [readL, readR]
      simp only [sign]
      rw [mul_left_comm, ih e (k := k) (by omega), ← e, pow_add]
      ac_rfl

theorem coordinates (s : Three p q r n) (e : p+q = m) (d : q+r = k) :
    (s.readL e).2.fst ≫ (s.readL e).1.fst = (s.readR d).2.fst ∧
    (s.readL e).2.fst ≫ (s.readL e).1.snd = (s.readR d).2.snd ≫ (s.readR d).1.fst ∧
    (s.readL e).2.snd = (s.readR d).2.snd ≫ (s.readR d).1.snd := by
  refine ⟨?_, ?_, ?_⟩
  · ext i : 3
    exact (s.indices e d i).1
  · ext i : 3
    exact (s.indices e d i).2.1
  · ext i : 3
    exact (s.indices e d i).2.2

theorem reindex {D : Type*} [AddCommMonoid D] (e : p+q = m) (d : q+r = k)
    (f : Path p q m → Path m r n → D) (g : Path q r k → Path p k n → D)
    (h : ∀ s : Three p q r n, f (s.readL e).1 (s.readL e).2 = g (s.readR d).1 (s.readR d).2) :
    ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b := by
  let := Fintype.ofEquiv _ (left (r := r) (n := n) e)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (left e).symm, ← Equiv.sum_comp (right d).symm]
  exact Finset.sum_congr rfl fun s _ => h s

end Three

open MonoidalCategory Limits
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The pair of coordinate projections as a simplex of the product. -/
@[expose] def simplex (s : Path p q n) : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌ :=
  (objEquiv.symm s.fst, objEquiv.symm s.snd)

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

private theorem simplex_h (s : Path p q n) :
    (h s).simplex = prodCone ((stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})).app _ s.simplex) := by
  simp only [simplex, fst, snd, Equiv.symm_apply_apply, x, y, inc, stay]
  rw [prodCone_eq]; rfl

private theorem simplex_v (s : Path p q n) :
    (v s).simplex = prodCone (((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0).app _ s.simplex) := by
  simp only [simplex, fst, snd, Equiv.symm_apply_apply, x, y, inc, stay]
  rw [prodCone_eq]; rfl

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (T : C)

private def term (s : Path p q n) :
    T ⟶ (((Δ[p] : SSet.{0}) ⊗ Δ[q]).chainComplex T).X n :=
  s.sign • ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex s.simplex

private theorem term_h (s : Path p q n) :
    term T (h s) = term T s ≫
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})) T).f n ≫
        prodConeChain (p+1) q T n := by
  simp [term, sign, simplex_h]

private theorem term_v (s : Path p q n) :
    term T (v s) = (-1 : ℤ)^p • term T s ≫
      (chainComplexMap ((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0) T).f n ≫
        prodConeChain p (q+1) T n := by
  simp [term, sign, simplex_v, mul_smul]

/-- Identify the explicit signed sum with the universal chain whose boundary
is computed in TauCeti. -/
theorem expansion (p q n : ℕ) (e : p+q = n) :
    shuffleChain.{0} T p q n e =
      ∑ s : Path p q n, s.sign • ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex s.simplex := by
  change _ = ∑ s : Path p q n, term T s
  induction n generalizing p q with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [Fintype.sum_eq_single nil, shuffleChain_zero_zero T e nil.simplex, term, sign, one_smul]
    intro s hs
    exact (hs (eq_row s rfl)).elim
  | succ n ih =>
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      rw [shuffleChain_zero_succ, ih, Fintype.sum_eq_single (col (q+1)),
        Fintype.sum_eq_single (col q), col, term_v, pow_zero, one_smul]
      all_goals exact fun s hs => (hs (eq_col s rfl)).elim
    · obtain rfl : p = n := by omega
      rw [shuffleChain_succ_zero, ih, Fintype.sum_eq_single (row (p+1)),
        Fintype.sum_eq_single (row p), row, term_h]
      all_goals exact fun s hs => (hs (eq_row s rfl)).elim
    · rw [shuffleChain_succ_succ, ih, ih, sum_split]
      simp only [term_h, term_v, Preadditive.sum_comp, Finset.smul_sum]

end Path
end Masullo.Complete.SimplicialShuffle
