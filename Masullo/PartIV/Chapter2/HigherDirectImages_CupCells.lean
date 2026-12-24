module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellProducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Complete Theorem I.1.6.4.3, p. 46, and Theorem I.3.5.5.1, p. 107.
Tensor a natural operation on one simplex over the coordinates of the cell
resolution. Its matrix in dimension n is indexed by endomorphisms of [n].
The formulas here are independent of the choice of singleton comparison. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas.DirectImage.Cup.Tensor
open CategoryTheory Masullo.ADII.Higher.Weighted.Cell
open scoped Simplicial Classical

variable {B : Type} [CommRing B] {V : Type} [AddCommGroup V] [Module B V]
    {I J : Type} [Fintype I] [Fintype J] {b : SimplexCategory} {n m : ℕ}
local notation "EndΔ" n:max => (⦋n⦌ ⟶ ⦋n⦌)
local instance endFinite (n : ℕ) : Fintype (EndΔ n) := Fintype.ofFinite _

variable (t : (n : ℕ) → EndΔ n → B)

private def substCell (x : Cells I b n) (u : (∀ j, EndΔ (x.1.val j))) : Cells I b n :=
  ⟨x.1, fun i => u i ≫ x.2 i⟩

private def weight (d : I → ℕ) (u : (∀ j, EndΔ (d j))) : B := ∏ i, t (d i) (u i)

/-- Tensor product of the simplex operators, evaluated by a test function on cells. -/
private def expand (x : Cells I b n) (v : Cells I b n → V) : V :=
  ∑ u : (∀ j, EndΔ (x.1.val j)), weight t x.1.val u • v (substCell x u)

private theorem expand_restrict (h : ∀ u, t 0 u = 1) (e : I ↪ J)
    (x : Cells J b n) (hx : Supported e x.1.val) (v : Cells I b n → V) :
    expand t (restrictCell e x hx) v =
      ∑ u : (∀ j, EndΔ (x.1.val j)), weight t x.1.val u • v (restrictCell e (substCell x u) hx) := by
  let F : (∀ j, EndΔ (x.1.val j)) → (∀ j, EndΔ ((restrictCell e x hx).1.val j)) := fun u i => u (e i)
  have hi : Function.Injective F := by
    intro u w he
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun he i
    have hs : Subsingleton (EndΔ (x.1.val j)) := by
      rw [hx j hj]
      infer_instance
    exact hs.elim _ _
  have hs : Function.Surjective F := by
    intro u
    let A (j : J) := {w : EndΔ (x.1.val j) // ∀ i : I, e i = j → HEq (u i) w}
    have ha (j : J) : Nonempty (A j) := by
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        exact ⟨u i, fun k hk => by obtain rfl := e.injective hk; rfl⟩
      exact ⟨𝟙 _, fun i he => (hj ⟨i,he⟩).elim⟩
    exact ⟨fun j => (ha j).some.val, funext fun i =>
      (eq_of_heq ((ha (e i)).some.property i rfl)).symm⟩
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective F ⟨hi, hs⟩)
  intro u
  have hw : weight t (restrictCell e x hx).1.val (F u) = weight t x.1.val u := by
    apply Fintype.prod_of_injective e e.injective
    · intro j hj
      exact (show ∀ k : ℕ, k = 0 → ∀ g, t k g = 1 from by rintro _ rfl; exact h)
        _ (hx j hj) _
    · intro i; rfl
  rw [← hw]
  rfl

private theorem expand_join {k : ℕ} (e : n+m=k) (x : Cells I b n) (y : Cells J b m)
    (v : Cells (I ⊕ J) b k → V) :
    expand t (join e x y) v =
      ∑ u : (∀ j, EndΔ (x.1.val j)), ∑ w : (∀ j, EndΔ (y.1.val j)),
        (weight t x.1.val u * weight t y.1.val w) •
          v (join e (substCell x u) (substCell y w)) := by
  rw [← Fintype.sum_prod_type']
  let E : (∀ j, EndΔ ((join e x y).1.val j)) ≃ (∀ j, EndΔ (x.1.val j)) × (∀ j, EndΔ (y.1.val j)) :=
    Equiv.sumPiEquivProdPi (fun i => EndΔ ((join e x y).1.val i))
  unfold expand
  let : DecidableEq (I ⊕ J) := Classical.typeDecidableEq _
  apply Fintype.sum_equiv E
  intro u
  have he : substCell (join e x y) u =
      join e (substCell x (fun i => u (.inl i))) (substCell y (fun j => u (.inr j))) := by
    apply cells_ext
    rintro (i | j) <;> rfl
  rw [he, weight, Fintype.prod_sum_type]
  rfl

private theorem expand_at (x : Cells I b n) (i : I)
    {l : ℕ} (g : ⦋l⦌ ⟶ b) (hg : coord x i = ⟨l,g⟩)
    (d : {j // j ≠ i} → ℕ) (y : ∀ j, ⦋d j⦌ ⟶ b)
    (hy : ∀ j, coord x j.val = ⟨d j, y j⟩)
    (v : Cells I b n → V) (F : (∀ j, EndΔ (d j)) → EndΔ l → V)
    (hF : ∀ (w : (∀ j, EndΔ (d j))) (u : EndΔ l) (z : Cells I b n),
      coord z i = ⟨l, u ≫ g⟩ →
      (∀ j, coord z j.val = ⟨d j, w j ≫ y j⟩) → v z = F w u) :
    expand t x v = ∑ w : (∀ j, EndΔ (d j)), weight t d w • ∑ u : EndΔ l, t l u • F w u := by
  obtain rfl : l = x.1.val i := (congrArg Sigma.fst hg).symm
  obtain rfl : g = x.2 i := (eq_of_heq (Sigma.mk.inj hg).2).symm
  obtain rfl : d = fun j : {j // j ≠ i} => x.1.val j.val :=
    funext fun j => (congrArg Sigma.fst (hy j)).symm
  obtain rfl : y = fun j : {j // j ≠ i} => x.2 j.val :=
    funext fun j => (eq_of_heq (Sigma.mk.inj (hy j)).2).symm
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (f := fun w u => _ • _), ← Fintype.sum_prod_type']
  let E : (∀ j, EndΔ (x.1.val j)) ≃ EndΔ (x.1.val i) × (∀ j : {j // j ≠ i}, EndΔ (x.1.val j.val)) :=
    Equiv.piSplitAt i (fun j => EndΔ (x.1.val j))
  unfold expand
  apply Fintype.sum_equiv E
  intro w
  rw [hF (fun j => w j.val) (w i) (substCell x w) rfl (fun _ => rfl), weight,
    Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_smul, smul_comm]
  rfl

private theorem exists_fill (i : I) (m : ℕ) (d : {j // j ≠ i} → ℕ) (y : ∀ j, ⦋d j⦌ ⟶ b)
    (h : m + ∑ j, d j = n) (w : (∀ j, EndΔ (d j))) (u : ⦋m⦌ ⟶ b) :
    ∃ z : Cells I b n, coord z i = ⟨m,u⟩ ∧ ∀ j, coord z j.val = ⟨d j, w j ≫ y j⟩ := by
  let f (j : I) : Σ k : ℕ, ⦋k⦌ ⟶ b :=
    if hj : j = i then ⟨m,u⟩ else ⟨d ⟨j,hj⟩, w ⟨j,hj⟩ ≫ y ⟨j,hj⟩⟩
  have hi : f i = ⟨m,u⟩ := dite_eq_left rfl
  have hj (j : {j // j ≠ i}) : f j.val = ⟨d j, w j ≫ y j⟩ := dite_eq_right j.property
  have he : ∑ j, (f j).1 = n := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hi]
    exact (congrArg (m + ·) (Finset.sum_congr rfl fun j _ => congrArg Sigma.fst (hj j))).trans h
  exact ⟨ofCoords f he, hi, hj⟩

/-- Commutation with the alternating face sum after evaluation against an arbitrary function. -/
def ChainRule : Prop :=
  ∀ (b : SimplexCategory) (m : ℕ) (g : ⦋m+1⦌ ⟶ b) (v : (⦋m⦌ ⟶ b) → V),
    (∑ a : Fin (m+2), (-1:B)^a.val • ∑ u : EndΔ m, t m u • v (u ≫ SimplexCategory.δ a ≫ g)) =
      ∑ u : EndΔ (m+1), t (m+1) u •
        ∑ a : Fin (m+2), (-1:B)^a.val • v (SimplexCategory.δ a ≫ u ≫ g)

private theorem expand_face (ht : ChainRule (V := V) t)
    (x : Cells I b (n+1)) (i : I) (hi : x.1.val i = m+1) (v : Cells I b n → V) :
    (∑ a : Fin (m+2), (-1:B)^a.val • expand t (face x i hi a) v) =
      expand t x (fun z => if h : z.1.val i = m+1 then
        ∑ a : Fin (m+2), (-1:B)^a.val • v (face z i h a) else 0) := by
  let d (j : {j // j ≠ i}) := x.1.val j.val
  let y (j : {j // j ≠ i}) := x.2 j.val
  let g := readAt x i hi
  have h : m + ∑ j, d j = n := by
    have e := x.1.property
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hi] at e
    change m+1 + ∑ j, d j = n+1 at e
    omega
  let F (w : (∀ j, EndΔ (d j))) (u : ⦋m⦌ ⟶ b) := v (exists_fill i m d y h w u).choose
  have hf (w : (∀ j, EndΔ (d j))) (u : ⦋m⦌ ⟶ b) (z : Cells I b n) (hi : coord z i = ⟨m,u⟩)
      (hj : ∀ j, coord z j.val = ⟨d j, w j ≫ y j⟩) : v z = F w u := by
    obtain ⟨ha,hb⟩ := (exists_fill i m d y h w u).choose_spec
    apply congrArg v
    apply cells_ext
    intro j
    by_cases he : j = i
    · subst j; exact hi.trans ha.symm
    exact (hj ⟨j,he⟩).trans (hb ⟨j,he⟩).symm
  have he (a : Fin (m+2)) :
      expand t (face x i hi a) v = ∑ w : (∀ j, EndΔ (d j)), weight t d w •
        ∑ u : EndΔ m, t m u • F w (u ≫ SimplexCategory.δ a ≫ g) :=
    expand_at t _ i _ (coord_face_self x i hi a) d y
      (fun j => coord_face_ne x hi a j.property) v
      (fun w u => F w (u ≫ SimplexCategory.δ a ≫ g)) (fun w u => hf w _)
  simp only [he, Finset.smul_sum]
  rw [Finset.sum_comm]
  symm
  refine (expand_at t x i g (coord_eq x i hi) d y (fun _ => rfl) _
    (fun w u => ∑ a : Fin (m+2), (-1:B)^a.val • F w (SimplexCategory.δ a ≫ u ≫ g)) ?_).trans ?_
  · intro w u z hz hj
    have e : z.1.val i = m+1 := congrArg Sigma.fst hz
    rw [dite_eq_left e]
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg
    apply hf
    · rw [coord_face_self]
      have h' : readAt z i e = u ≫ g := eq_of_heq
        (Sigma.mk.inj ((coord_eq z i e).symm.trans hz)).2
      rw [h']
    · intro j; exact (coord_face_ne z e a j.property).trans (hj j)
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← ht b m g (F w), Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_comm (weight t d w)]
    simp only [Finset.smul_sum]

variable {R : Type} [CommRing R]
open Masullo.ADII.Higher.Weighted
local notation "↓ₘ" f:max => ModuleCat.restrictScalars f
local notation "K" R:max r:max n:max => HomologicalComplex.X (cellWeight R r) (-(n : ℤ))
local notation "boundary" R:max r:max n:max =>
  HomologicalComplex.d (cellWeight R r) (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))

section
variable {f : R →+* B} {X : SimplexCategory ⥤ ModuleCat.{0} B} {r : LinearOrder I}

private def test (v : K R r n ⟶ X ⋙ ↓ₘ f) (x : Cells I b n) : X.obj b :=
  (v.app b).hom (cellWeightGen R r x)

private theorem expand_map {c : SimplexCategory} (v : K R r n ⟶ X ⋙ ↓ₘ f)
    (g : b ⟶ c) (x : Cells I b n) :
    (X.map g).hom (expand t x (test v)) = expand t (post g x) (test v) := by
  rw [expand, map_sum, expand]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul]
  apply congrArg
  have he : post g (substCell x u) = substCell (post g x) u := by
    apply cells_ext
    intro i
    change (⟨x.1.val i, (u i ≫ x.2 i) ≫ g⟩ : Σ k : ℕ, ⦋k⦌ ⟶ c) = _
    rw [Category.assoc]; rfl
  unfold test
  have h := v.naturality_apply g (cellWeightGen R r (substCell x u))
  erw [cellWeight_map_gen, he] at h
  exact h.symm

/-- Extend by tensoring the simplex operators in each coordinate and
evaluating on the resulting linear combination of cells. -/
def applyCells (f : R →+* B) (r : LinearOrder I) (X : SimplexCategory ⥤ ModuleCat.{0} B) (n : ℕ) :
    (K R r n ⟶ X ⋙ ↓ₘ f) →ₛₗ[f] (K B r n ⟶ X) where
  toFun v := cellWeightDesc B r (fun _ x => expand t x (test v)) (fun {_ _} g => expand_map t v g)
  map_add' v w := by
    apply cellWeight_hom_ext B r
    intro a x
    rw [cellWeightDesc_gen]
    rw [NatTrans.app_add, ModuleCat.hom_add, LinearMap.add_apply]
    rw [cellWeightDesc_gen, cellWeightDesc_gen, expand, expand, expand, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← smul_add]
    rfl
  map_smul' c v := by
    apply cellWeight_hom_ext B r
    intro a x
    rw [cellWeightDesc_gen]
    rw [NatTrans.app_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
    rw [cellWeightDesc_gen, expand, expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_comm (f c)]
    rfl

private theorem eval_gen (v : K R r n ⟶ X ⋙ ↓ₘ f) (x : Cells I b n) :
    ((applyCells t f r X n v).app b).hom (cellWeightGen B r x) = expand t x (test v) :=
  cellWeightDesc_gen B r _ _ _

theorem applyCells_natural {Y : SimplexCategory ⥤ ModuleCat.{0} B} (g : X ⟶ Y)
    (v : K R r n ⟶ X ⋙ ↓ₘ f) :
    applyCells t f r Y n (v ≫ Functor.whiskerRight g (↓ₘ f)) = applyCells t f r X n v ≫ g := by
  apply cellWeight_hom_ext B r
  intro a x
  rw [eval_gen, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, eval_gen,
    expand, expand, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul]
  rfl

private def axisValue (r : LinearOrder I) (i : I) (x : Cells I b (n+1)) (v : Cells I b n → V) : V :=
  if h : 0 < x.1.val i then
    (-1 : B) ^ prefixDegree r x.1.val i •
      ∑ a : Fin (x.1.val i - 1 + 2), (-1 : B)^a.val • v (face x i (Nat.sub_add_cancel h).symm a)
  else 0

private theorem axis_succ (r : LinearOrder I) (i : I) (x : Cells I b (n+1))
    (v : Cells I b n → V) (hi : x.1.val i = m+1) :
    axisValue (B := B) r i x v = (-1 : B) ^ prefixDegree r x.1.val i •
      ∑ a : Fin (m+2), (-1 : B)^a.val • v (face x i hi a) := by
  obtain rfl : m = x.1.val i - 1 := by omega
  rw [axisValue, dite_eq_left (by omega)]

private theorem expand_axis (ht : ChainRule (V := V) t) (r : LinearOrder I)
    (i : I) (x : Cells I b (n+1)) (v : Cells I b n → V) :
    axisValue (B := B) r i x (fun z => expand t z v) =
      expand t x (fun z => axisValue (B := B) r i z v) := by
  cases hi : x.1.val i with
  | zero =>
    rw [axisValue, dite_eq_right (by omega), expand]
    symm
    apply Finset.sum_eq_zero
    intro w _
    rw [axisValue, dite_eq_right (show ¬ 0 < (substCell x w).1.val i from by change ¬ 0 < x.1.val i; omega), smul_zero]
  | succ m =>
    rw [axis_succ _ _ _ _ hi, expand_face t ht x i hi v, expand, Finset.smul_sum, expand]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dite_eq_left (show (substCell x w).1.val i = m+1 from hi),
      axis_succ _ _ (substCell x w) _ (m := m) hi, smul_comm]
    rfl

private theorem test_d (v : K R r n ⟶ X ⋙ ↓ₘ f) (x : Cells I b (n+1)) :
    test (boundary R r n ≫ v) x = ∑ i, axisValue (B := B) r i x (test v) := by
  unfold test
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, cellWeight_d_gen_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x.1.val i with
  | zero =>
    erw [axis_gen_zero R r x i hi, map_zero, map_zero, axisValue, dite_eq_right (by omega)]
    rfl
  | succ m =>
    erw [axis_gen_succ R r x i hi, axis_succ _ _ _ _ hi]
    simp only [map_smul, map_sum, cellWeightXIso_inv_gen,
      Functor.comp_obj, ModuleCat.restrictScalars.smul_def, map_pow, map_neg, map_one]
    rfl

private theorem eval_d (v : K B r n ⟶ X) (x : Cells I b (n+1)) :
    (((boundary B r n ≫ v).app b).hom (cellWeightGen B r x)) =
      ∑ i, axisValue (B := B) r i x (fun z => (v.app b).hom (cellWeightGen B r z)) := by
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, cellWeight_d_gen_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x.1.val i with
  | zero =>
    rw [axis_gen_zero B r x i hi, map_zero, map_zero, axisValue, dite_eq_right (by omega)]
  | succ m =>
    rw [axis_gen_succ B r x i hi, axis_succ _ _ _ _ hi]
    simp only [map_smul, map_sum, cellWeightXIso_inv_gen]

theorem applyCells_boundary (ht : ∀ a, ChainRule (V := X.obj a) t)
    (v : K R r n ⟶ X ⋙ ↓ₘ f) :
    applyCells t f r X (n+1) (boundary R r n ≫ v) = boundary B r n ≫ applyCells t f r X n v := by
  apply cellWeight_hom_ext B r
  intro a x
  rw [eval_gen, eval_d]
  simp only [eval_gen, expand_axis t (ht a)]
  unfold expand
  simp only [test_d, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem applyCells_pull (ht : ∀ u, t 0 u = 1) (s : LinearOrder J) (e : I ↪ J)
    (v : K R r n ⟶ X ⋙ ↓ₘ f) :
    applyCells t f s X n ((restrictWeight R r s e).f (-n) ≫ v) =
      (restrictWeight B r s e).f (-n) ≫ applyCells t f r X n v := by
  apply cellWeight_hom_ext B s
  intro a x
  rw [eval_gen, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  by_cases hx : Supported e x.1.val
  · rw [restrictWeight_gen B r s e x hx, map_smul, eval_gen, expand_restrict t ht e x hx,
      Finset.smul_sum, expand]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_comm (↑(koszul _ _ _) : B)]
    apply congrArg
    unfold test
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      restrictWeight_gen R r s e (substCell x u) hx, map_smul]
    exact (ModuleCat.restrictScalars.smul_def f _ _).trans (by rw [map_intCast]; rfl)
  · rw [restrictWeight_gen_zero B r s e x hx, map_zero, expand]
    apply Finset.sum_eq_zero
    intro u _
    unfold test
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
      restrictWeight_gen_zero R r s e (substCell x u) hx, map_zero]
    change _ • (0 : X.obj a) = 0
    rw [smul_zero]
end

section
variable (f : R →+* B) {X : SimplexCategory ⥤ ModuleCat.{0} B}
    {r : LinearOrder I} {s : LinearOrder J} {k : ℕ}

private theorem expand_pair (e : n + m = k) (x : Cells I b n) (y : Cells J b m)
    (μ : V →ₗ[B] V →ₗ[B] V) (u : Cells I b n → V) (v : Cells J b m → V)
    (z : Cells (I ⊕ J) b k → V) (h : ∀ x y, z (join e x y) = μ (u x) (v y)) :
    expand t (join e x y) z = μ (expand t x u) (expand t y v) := by
  rw [expand_join t e, expand, expand, map_sum μ, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul μ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h, map_smul, mul_smul]

private theorem pair_ext {f g : (K B r n).obj b →ₗ[B] (K B s m).obj b →ₗ[B] V}
    (h : ∀ (x : Cells I b n) (y : Cells J b m),
      f (cellWeightGen B r x) (cellWeightGen B s y) =
      g (cellWeightGen B r x) (cellWeightGen B s y)) : f = g := by
  have h₁ : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply cellWeight_gen_ext B r
    intro x
    have h₂ : ModuleCat.ofHom (f (cellWeightGen B r x)) =
        ModuleCat.ofHom (g (cellWeightGen B r x)) :=
      cellWeight_gen_ext B s (h x)
    exact congrArg ModuleCat.Hom.hom h₂
  exact congrArg ModuleCat.Hom.hom h₁

private theorem block_pair (e : n + m = k)
    (u : K R r n ⟶ X ⋙ ↓ₘ f) (v : K R s m ⟶ X ⋙ ↓ₘ f)
    (z : K R (sumLexOrder r s) k ⟶ X ⋙ ↓ₘ f)
    (μ : X.obj b →ₗ[B] X.obj b →ₗ[B] X.obj b)
    (h : ∀ (x : (K R r n).obj b) (y : (K R s m).obj b),
      z.app b ((pairing R r s).mulAt b (-n) (-m) (-k) (by omega) x y) =
        μ (u.app b x) (v.app b y)) (x : (K B r n).obj b) (y : (K B s m).obj b) :
    (applyCells t f (sumLexOrder r s) X k z).app b
      ((pairing B r s).mulAt b (-n) (-m) (-k) (by omega) x y) =
      μ ((applyCells t f r X n u).app b x) ((applyCells t f s X m v).app b y) := by
  have he : ((pairing B r s).mulAt b (-n) (-m) (-k) (by omega)).compr₂
      ((applyCells t f (sumLexOrder r s) X k z).app b).hom =
    μ.compl₁₂ ((applyCells t f r X n u).app b).hom ((applyCells t f s X m v).app b).hom := by
    apply pair_ext (r := r) (s := s) (n := n) (m := m)
    intro a c
    change ((applyCells t f (sumLexOrder r s) X k z).app b).hom
      ((pairing B r s).mulAt b (-n) (-m) (-k) (by omega) (cellWeightGen B r a)
        (cellWeightGen B s c)) = μ (((applyCells t f r X n u).app b).hom (cellWeightGen B r a))
          (((applyCells t f s X m v).app b).hom (cellWeightGen B s c))
    erw [pairing_mulAt_gen B r s e a c, eval_gen, eval_gen, eval_gen]
    apply expand_pair
    intro a' c'
    have hg := h (cellWeightGen R r a') (cellWeightGen R s c')
    erw [pairing_mulAt_gen R r s e a' c'] at hg
    exact hg
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y
end

section
attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "P" R:max o:max I:max J:max =>
  WeightDiagram.Products.pair (products (CommRingCat.of R) o) I J
local notation "K₀" R:max o:max I:max n:max =>
  HomologicalComplex.X (WeightDiagram.K (diagram (CommRingCat.of R) o) I) (-(n : ℤ))
variable (f : R →+* B) (o : Orders) {X : SimplexCategory ⥤ ModuleCat.{0} B}
    (I J : FintypeCat.{0}) {k : ℕ}

/-- A bilinear identity on joined cells persists under the tensor operator,
including the change from block order to the chosen order. -/
theorem applyCells_pair (ht : ∀ u, t 0 u = 1) (e : n + m = k)
    (u : K₀ R o I n ⟶ X ⋙ ↓ₘ f) (v : K₀ R o J m ⟶ X ⋙ ↓ₘ f)
    (z : K₀ R o sumI(I,J) k ⟶ X ⋙ ↓ₘ f)
    (μ : X.obj b →ₗ[B] X.obj b →ₗ[B] X.obj b)
    (h : ∀ (x : (K₀ R o I n).obj b) (y : (K₀ R o J m).obj b),
      z.app b ((P R o I J).mulAt b (-n) (-m) (-k) (by omega) x y) =
        μ (u.app b x) (v.app b y)) (x : (K₀ B o I n).obj b) (y : (K₀ B o J m).obj b) :
    (@applyCells B _ (I ⊕ J) (@FintypeCat.fintype sumI(I,J)) t R _ f (o sumI(I,J)) X k z).app b
      ((P B o I J).mulAt b (-n) (-m) (-k) (by omega) x y) =
      μ ((applyCells t f (o I) X n u).app b x) ((applyCells t f (o J) X m v).app b y) := by
  let r := sumLexOrder (o I) (o J)
  have he : (blockIso (CommRingCat.of B) o I J).hom.f (-k) ≫
      @applyCells B _ (I ⊕ J) (@FintypeCat.fintype sumI(I,J)) t R _ f (o sumI(I,J)) X k z =
      applyCells t f r X k ((blockIso (CommRingCat.of R) o I J).hom.f (-k) ≫ z) :=
    (@applyCells_pull B _ (I ⊕ J) (I ⊕ J) (@FintypeCat.fintype sumI(I,J))
      (instFintypeSum I J) k t R _ f X (o sumI(I,J)) ht r (.refl _) z).symm
  dsimp only [products] at h ⊢
  erw [Pairing.post_mulAt, ← ModuleCat.comp_apply, ← NatTrans.comp_app, he]
  refine block_pair t f e u v _ μ ?_ x y
  intro a c
  specialize h a c
  erw [Pairing.post_mulAt] at h
  exact h
end

section
variable [Unique I] (r : LinearOrder I)

private def singleCell (I : Type) [Fintype I] [Unique I] (g : ⦋n⦌ ⟶ b) : Cells I b n :=
  ⟨⟨fun _ => n, Fintype.sum_unique _⟩, fun _ => g⟩

private theorem single_surj (x : Cells I b n) : ∃ g : ⦋n⦌ ⟶ b, x = singleCell I g := by
  have he : x.1.val default = n := (Fintype.sum_unique _).symm.trans x.1.property
  refine ⟨readAt x default he, cells_ext fun i => ?_⟩
  rw [Subsingleton.elim i default]
  exact coord_eq x _ he

private def point (R : Type) [CommRing R] (g : ⦋n⦌ ⟶ b) :
    (K R r n).obj b := cellWeightGen R r (singleCell I g)

private theorem point_d (R : Type) [CommRing R] (g : ⦋n+1⦌ ⟶ b) :
    ((boundary R r n).app b).hom (point r R g) =
      ∑ a : Fin (n+2), (-1:R)^a.val • point r R (SimplexCategory.δ a ≫ g) := by
  have hp : prefixDegree r (singleCell I g).1.val default = 0 := by
    let _ := r
    have hz : Finset.univ.filter (fun j : I => j < default) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj =>
        (lt_irrefl default) ((Subsingleton.elim j default) ▸ (Finset.mem_filter.mp hj).2)
    unfold prefixDegree
    rw [hz, Finset.sum_empty]
  unfold point
  rw [cellWeight_d_gen_eq_sum, Fintype.sum_unique,
    axis_gen_succ R r _ default (m := n) rfl, hp, pow_zero, one_smul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, cellWeightXIso_inv_gen]
  have he : face (singleCell I g) default (m := n) rfl a = singleCell I (SimplexCategory.δ a ≫ g) := by
    apply cells_ext
    intro i
    erw [Subsingleton.elim i default, coord_face_self]
    rfl
  rw [he]

private theorem point_map {c : SimplexCategory} (R : Type) [CommRing R]
    (g : ⦋n⦌ ⟶ b) (h : b ⟶ c) :
    ((K R r n).map h).hom (point r R g) = point r R (g ≫ h) :=
  cellWeight_map_gen R r h (singleCell I g)

private theorem point_expand (f : R →+* B) {X : SimplexCategory ⥤ ModuleCat.{0} B}
    (v : K R r n ⟶ X ⋙ ↓ₘ f) (g : ⦋n⦌ ⟶ b) :
    ((applyCells t f r X n v).app b).hom (point r B g) =
      ∑ u : EndΔ n, t n u • (show X.obj b from (v.app b).hom (point r R (u ≫ g))) := by
  unfold point
  rw [eval_gen, expand]
  let E : (∀ j, EndΔ ((singleCell I g).1.val j)) ≃ EndΔ n :=
    ⟨fun w => w default, fun u _ => u, fun w =>
      funext fun i => by rw [Subsingleton.elim i default], fun _ => rfl⟩
  let _ : DecidableEq I := Classical.typeDecidableEq I
  apply Fintype.sum_equiv E
  intro w
  have he : substCell (singleCell I g) w = singleCell I (E w ≫ g) := by
    apply cells_ext
    intro i
    rw [Subsingleton.elim i default]
    rfl
  rw [he, weight, Fintype.prod_unique]
  rfl

local notation "S" B:max n:max => HomologicalComplex.X (simplexChains B) (-(n : ℤ))

private theorem point_ext {R : Type} [CommRing R] {X : SimplexCategory ⥤ ModuleCat.{0} R}
    {v w : K R r n ⟶ X}
    (h : (v.app ⦋n⦌).hom (point r R (𝟙 ⦋n⦌)) = (w.app ⦋n⦌).hom (point r R (𝟙 ⦋n⦌))) :
    v = w := by
  apply cellWeight_hom_ext R r
  intro b x
  obtain ⟨g,rfl⟩ := single_surj x
  have hv (u : K R r n ⟶ X) :
      (u.app b).hom (point r R g) = (X.map g).hom ((u.app ⦋n⦌).hom (point r R (𝟙 _))) := by
    have he := u.naturality_apply g (point r R (𝟙 _))
    erw [point_map, Category.id_comp] at he
    exact he
  exact (hv v).trans ((congrArg (X.map g).hom h).trans (hv w).symm)

private def base (f : R →+* B) (n : ℕ) : K R r n ⟶ (S B n) ⋙ ↓ₘ f := by
  let g (b : SimplexCategory) (x : Cells I b n) : ⦋n⦌ ⟶ b :=
    readAt x default ((Fintype.sum_unique _).symm.trans x.1.property)
  refine cellWeightDesc R r (F := (S B n) ⋙ ↓ₘ f) (fun b x => simplexChainGen B (g b x)) ?_
  intro b c h x
  change (S B n).map h (simplexChainGen B (g b x)) = _
  rw [simplexChainGen_map]
  exact congrArg (simplexChainGen B) (readAt_post h x default _).symm

private theorem base_point (f : R →+* B) (g : ⦋n⦌ ⟶ b) :
    (show (S B n).obj b from ((base r f n).app b).hom (point r R g)) = simplexChainGen B g := by
  unfold point base
  erw [cellWeightDesc_gen]
  rfl

private theorem base_factor (f : R →+* B) (X : SimplexCategory ⥤ ModuleCat.{0} B)
    (v : K R r n ⟶ X ⋙ ↓ₘ f) :
    ∃ g : S B n ⟶ X, v = base r f n ≫ Functor.whiskerRight g (↓ₘ f) := by
  let z : X.obj ⦋n⦌ := (v.app ⦋n⦌).hom (point r R (𝟙 _))
  refine ⟨(simplexChainsHomEquiv n X).symm z, point_ext r ?_⟩
  change z = ((simplexChainsHomEquiv n X).symm z).app ⦋n⦌
    (((base r f n).app ⦋n⦌).hom (point r R (𝟙 _)))
  refine Eq.trans ?_ (congrArg (((simplexChainsHomEquiv n X).symm z).app ⦋n⦌) (base_point r f (𝟙 ⦋n⦌)).symm)
  rw [simplexChainsHomEquiv_symm_gen, X.map_id]
  rfl

private theorem simplex_span (n : ℕ) (x : (S B n).obj ⦋n⦌) :
    ∃ u : EndΔ n → B, x = ∑ g, u g • simplexChainGen B g := by
  let e := simplexChainsXIsoApp B n ⦋n⦌
  refine ⟨e.hom x, e.toLinearEquiv.injective ?_⟩
  change e.hom x = e.hom _
  rw [map_sum]
  refine (Finsupp.univ_sum_single (e.hom x)).symm.trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul]
  unfold e
  erw [simplexChainsXIsoApp_gen, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Linear Yoneda on singleton cells. Naturality in the coefficient module
lets us evaluate on a free module once in each degree. -/
theorem tensor_coefficients (f : R →+* B)
    (U : ∀ (X : SimplexCategory ⥤ ModuleCat.{0} B) (n : ℕ),
      (K R r n ⟶ X ⋙ ↓ₘ f) →ₛₗ[f] (K B r n ⟶ X))
    (hn : ∀ {X Y : SimplexCategory ⥤ ModuleCat.{0} B} (g : X ⟶ Y) (n : ℕ)
      (v : K R r n ⟶ X ⋙ ↓ₘ f),
      U Y n (v ≫ Functor.whiskerRight g (↓ₘ f)) = U X n v ≫ g) :
    ∃ t : ∀ n : ℕ, EndΔ n → B, ∀ X n, applyCells t f r X n = U X n := by
  choose c hc using fun n : ℕ => simplex_span n
    (((U _ n (base r f n)).app ⦋n⦌).hom (point r B (𝟙 _)))
  refine ⟨c, fun X n => LinearMap.ext fun v => ?_⟩
  obtain ⟨g,rfl⟩ := base_factor r f X v
  rw [applyCells_natural, hn]
  apply congrArg (· ≫ g)
  apply point_ext r
  rw [point_expand, hc]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Category.comp_id]
  exact congrArg (fun z : (S B n).obj ⦋n⦌ => c n u • z) (base_point r f u)

private theorem base_d (f : R →+* B) (g : ⦋n+1⦌ ⟶ b) :
    (show (S B n).obj b from (((boundary R r n ≫ base r f n).app b).hom (point r R g))) =
      ∑ a : Fin (n+2), (-1:B)^a.val • simplexChainGen B (SimplexCategory.δ a ≫ g) := by
  dsimp only
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, point_d, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  refine (ModuleCat.restrictScalars.smul_def f _ _).trans ?_
  rw [map_pow, map_neg, map_one]
  exact congrArg (fun z : (S B n).obj b => (-1:B)^a.val • z) (base_point r f _)

private def probe (v : (⦋n⦌ ⟶ b) → V) : (S B n).obj b ⟶ ModuleCat.of B V :=
  (simplexChainsXIsoApp B n b).hom ≫ ModuleCat.freeDesc (M := ModuleCat.of B V) (↾v)

private theorem probe_gen (v : (⦋n⦌ ⟶ b) → V) (g : ⦋n⦌ ⟶ b) :
    (probe (B := B) v).hom (simplexChainGen B g) = v g := by
  unfold probe
  erw [ModuleCat.comp_apply, simplexChainsXIsoApp_gen]
  exact ModuleCat.freeDesc_apply (M := ModuleCat.of B V) (↾v) g

/-- The singleton boundary identity implies the face formula by testing
on each basis vector of the simplex resolution. -/
theorem rule_of_boundary (f : R →+* B)
    (hd : ∀ (X : SimplexCategory ⥤ ModuleCat.{0} B) (n : ℕ) (v : K R r n ⟶ X ⋙ ↓ₘ f),
      applyCells t f r X (n+1) (boundary R r n ≫ v) =
        boundary B r n ≫ applyCells t f r X n v) : ChainRule (V := V) t := by
  intro b m g v
  have h := congrArg (fun u => (u.app b).hom (point r B g)) (hd (S B m) m (base r f m))
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, point_d, point_expand] at h
  simp only [map_sum, map_smul, point_expand, base_point, base_d] at h
  have e := congrArg (probe (B := B) v).hom h
  simp only [map_sum, map_smul] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · refine Finset.sum_congr rfl fun a _ => congrArg ((-1:B)^a.val • ·) ?_
    refine Finset.sum_congr rfl fun u _ => congrArg (t m u • ·) ?_
    exact (probe_gen (B := B) v _).symm
  · refine Finset.sum_congr rfl fun u _ => congrArg (t (m+1) u • ·) ?_
    refine Finset.sum_congr rfl fun a _ => congrArg ((-1:B)^a.val • ·) ?_
    exact probe_gen (B := B) v _

theorem vertex_of_aug (f : R →+* B) (p : simplexUnit R ⟶ simplexUnit B ⋙ ↓ₘ f)
    (hp : ∀ a, p.app a (1:R) = (1:B))
    (h : applyCells t f r (simplexUnit B) 0 ((weightAugmentation R r).f 0 ≫ p) =
      (weightAugmentation B r).f 0) : ∀ u, t 0 u = 1 := by
  intro u
  have he := congrArg (fun z => (z.app ⦋0⦌).hom (point r B u)) h
  rw [point_expand, Fintype.sum_unique] at he
  have hv (v : EndΔ 0) :
      (show B from ((((weightAugmentation R r).f 0 ≫ p).app ⦋0⦌).hom (point r R v))) = 1 := by
    exact (congrArg (p.app ⦋0⦌) (weightAugmentation_gen R r (singleCell I v))).trans (hp _)
  have h' : t 0 default * (1 : B) = 1 :=
    (congrArg (t 0 default * ·) (hv _).symm).trans
      (he.trans (weightAugmentation_gen B r (singleCell I u)))
  rw [mul_one] at h'
  exact (congrArg (t 0) (Subsingleton.elim _ _)).trans h'
end

theorem applyCells_empty (f : R →+* B) [IsEmpty I] (r : LinearOrder I)
    (p : simplexUnit R ⟶ simplexUnit B ⋙ ↓ₘ f) (hp : ∀ a, p.app a (1:R) = (1:B)) :
    applyCells t f r (simplexUnit B) 0 ((weightAugmentation R r).f 0 ≫ p) =
      (weightAugmentation B r).f 0 := by
  apply cellWeight_hom_ext B r (n := 0)
  intro a x
  let _ : DecidableEq I := Classical.typeDecidableEq I
  rw [eval_gen, expand, Fintype.sum_unique, weight, Finset.prod_of_isEmpty, one_smul]
  exact ((congrArg (p.app a) (weightAugmentation_gen R r (substCell x default))).trans
    (hp a)).trans (weightAugmentation_gen B r x).symm
end Masullo.PartIV.Shtukas.DirectImage.Cup.Tensor
