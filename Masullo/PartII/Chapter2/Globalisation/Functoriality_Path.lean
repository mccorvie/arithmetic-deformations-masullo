module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Universal
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Crystalline
import Masullo.PartII.Chapter2.Globalisation.Functoriality_Staircase

/-! # The comparison on chains is a quasi-isomorphism

The class of a cocycle is followed through the connecting maps by
evaluating on a tuple consisting first of arbitrary lifts, then of the
chosen lifts on the successive vertices in a chain of thickenings.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve
open CategoryTheory AlgebraicTopology Thickening Chains
open scoped Simplicial
universe u

section Indices
variable {n m r : ℕ} {T : Type*}

private def left (h : n+m = r) (i : Fin n) : Fin r := ⟨i.val, by omega⟩
private def right (h : n+m = r) (i : Fin m) : Fin r := ⟨n+i.val, by omega⟩

private def join (h : n+m = r) (x : Fin n → T) (y : Fin m → T) (i : Fin r) : T :=
  if h' : i.val < n then x ⟨i.val, h'⟩ else y ⟨i.val-n, by omega⟩

private theorem join_left (h : n+m = r) (x : Fin n → T) (y : Fin m → T) (i : Fin n) :
    join h x y (left h i) = x i := by
  exact dite_eq_left i.isLt

private theorem join_right (h : n+m = r) (x : Fin n → T) (y : Fin m → T) (i : Fin m) :
    join h x y (right h i) = y i := by
  rw [join, dite_eq_right (show ¬(right h i).val < n from Nat.not_lt.mpr (Nat.le_add_right _ _))]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel_left _ _))

private theorem split_index (h : n+m = r) (i : Fin r) :
    (∃ j, i = left h j) ∨ (∃ j, i = right h j) := by
  by_cases hi : i.val < n
  · exact Or.inl ⟨⟨_, hi⟩, rfl⟩
  · exact Or.inr ⟨⟨i.val-n, by omega⟩, Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi)).symm⟩

private theorem split_sum {M : Type*} [AddCommGroup M] (h : n+m = r) (f : Fin r → M) :
    (∑ i, (-1 : ℤ)^i.val • f i) =
      (∑ i, (-1 : ℤ)^i.val • f (left h i)) +
      (-1 : ℤ)^n • ∑ i, (-1 : ℤ)^i.val • f (right h i) := by
  subst r
  rw [Fin.sum_univ_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← pow_add]
  rfl

private theorem skip_left {h : n+1+m = r+1} {e : n+m = r}
    (x : Fin (n+1) → T) (y : Fin m → T) (i : Fin (n+1)) :
    join h x y ∘ (left h i).succAbove = join e (x ∘ i.succAbove) y := by
  funext j
  rcases split_index e j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have he : (left h i).succAbove (left e k) = left h (i.succAbove k) := by
      apply Fin.ext
      simp only [Fin.succAbove, left, Fin.lt_def, Fin.val_castSucc]
      split <;> rfl
    rw [Function.comp_apply, he, join_left, join_left]
    rfl
  · have he : (left h i).succAbove (right e k) = right h k := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, left, right, Fin.val_castSucc]; omega)]
      exact Fin.ext (by simp only [Fin.val_succ, right]; omega)
    rw [Function.comp_apply, he, join_right, join_right]

private theorem skip_right {h : n+(m+1) = r+1} {e : n+m = r}
    (x : Fin n → T) (y : Fin (m+1) → T) (i : Fin (m+1)) :
    join h x y ∘ (right h i).succAbove = join e x (y ∘ i.succAbove) := by
  funext j
  rcases split_index e j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have he : (right h i).succAbove (left e k) = left h k := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, left, right, Fin.val_castSucc]; omega)]
      rfl
    rw [Function.comp_apply, he, join_left, join_left]
  · have he : (right h i).succAbove (right e k) = right h (i.succAbove k) := by
      apply Fin.ext
      simp only [Fin.succAbove, right, Fin.lt_def, Fin.val_castSucc,
        Nat.add_lt_add_iff_left]
      split <;> rfl
    rw [Function.comp_apply, he, join_right, join_right]
    rfl

end Indices


variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I))
local notation "F" => sections V.R.ring
local notation "L" => choices V
local notation "K" => Functor.obj (cochains G) V
local notation "Y" => algebraCochains.obj (chainAlgebras V.R.ring)
local notation "M" r:arg => column (F) (L) r
local notation "H" => horizontal (F) (L)
local notation "Ar" r:arg => ComposableArrows (Thickening V.R.ring) r
open SimplexCategory (δ)
variable {t n q : ℕ}

private def value {T : Thickening V.R.ring} (x : (K).X t)
    (u : Fin (t+1) → (L).obj T) : (F).obj T := (bundle ⦋t⦌ u).eval.hom x.down

private theorem along {T T' : Thickening V.R.ring} (x : (K).X t)
    (u : Fin (t+1) → (L).obj T) (v : Fin (t+1) → (L).obj T') (f : T ⟶ T')
    (h : ∀ j, (L).map f (u j) = v j) :
    ((F).map f).hom (value V x u) = value V x v := by
  have he := eval_along (V := V) (𝟙 ⦋t⦌) u v f h x.down
  rw [((diagram G).obj V).map_id] at he
  exact he.symm

private theorem face {T : Thickening V.R.ring} (x : (K).X t)
    (u : Fin (t+2) → (L).obj T) (i : Fin (t+2)) :
    (bundle ⦋t+1⦌ u).eval.hom ((((diagram G).obj V).map (δ i)).hom x.down) =
      value V x (u ∘ i.succAbove) := by
  have he := eval_along (V := V) (δ i) (u ∘ i.succAbove) u (𝟙 T) (fun _ => rfl) x.down
  exact he

private theorem value_d {T : Thickening V.R.ring} (x : (K).X t) (u : Fin (t+2) → (L).obj T) :
    value V ((K).d t (t+1) x) u =
      ∑ i : Fin (t+2), (-1 : ℤ)^i.val • value V x (u ∘ i.succAbove) := by
  let X := cosimplicialModule.obj ((diagram G).obj V)
  have hd : (algebraCochains.obj ((diagram G).obj V)).d t (t+1) =
      AlternatingCofaceMapComplex.objD X t :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) t
  change (bundle ⦋t+1⦌ u).eval.hom
    (((algebraCochains.obj ((diagram G).obj V)).d t (t+1)).hom x.down) = _
  rw [hd]
  change (bundle ⦋t+1⦌ u).eval.hom
    ((∑ i : Fin (t+2), (-1 : ℤ)^i.val • X.δ i).hom x.down) = _
  erw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (bundle ⦋t+1⦌ u).eval.hom
    ((-1 : ℤ)^i.val • ((((diagram G).obj V).map (δ i)).hom x.down)) = _
  rw [map_zsmul, face]
  rfl

private theorem eval_d (t : ℕ) (x : (K).X t) :
    (H) (t+1) 0 (allEval V t x) =
      (-1 : ℤ)^(t+1) • allEval V (t+1) ((K).d t (t+1) x) := by
  funext σ u
  rw [horizontal_apply]
  exact congrArg ((-1 : ℤ)^(t+1) • ·) (value_d V x u).symm


private theorem split_closed {T : Thickening V.R.ring} {m : ℕ} (x : (K).X t)
    (hx : (K).d t (t+1) x = 0) (e : n+m = t)
    (u : Fin (n+1) → (L).obj T) (v : Fin (m+1) → (L).obj T) :
    (-1 : ℤ)^n • (∑ i : Fin (n+1), (-1 : ℤ)^i.val •
      value V x (join (by omega) (u ∘ i.succAbove) v)) =
    ∑ i : Fin (m+1), (-1 : ℤ)^i.val •
      value V x (join (by omega) u (v ∘ i.succAbove)) := by
  have h : n+1+(m+1) = t+2 := by omega
  have h₁ : n+(m+1) = t+1 := by omega
  have h₂ : n+1+m = t+1 := by omega
  have he := value_d V x (join h u v)
  rw [hx, split_sum h] at he
  simp only [skip_left (e := h₁), skip_right (e := h₂), pow_succ, mul_neg_one, neg_smul,
    ← sub_eq_add_neg] at he
  have hz : value V (0 : (K).X (t+1)) (join h u v) = 0 := map_zero _
  have he' := sub_eq_zero.mp (he.symm.trans hz)
  rw [he', smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private def move (σ : Ar q) (u : Fin n → (L).obj (σ.obj 0))
    (j : Fin n) : (L).obj (σ.obj (Fin.last q)) :=
  (L).map (leg (V := V) (a := ⦋q⦌) σ 0) (u j)

private def fixed (σ : Ar q) (j : Fin (q+1)) : (L).obj (σ.obj (Fin.last q)) :=
  (L).map (leg (V := V) (a := ⦋q⦌) σ j) (choice V (σ.obj j))

private def path (x : (K).X t) (n q : ℕ) (e : q+n = t) : (M n).X q :=
  fun σ u => value V x (join (show n+(q+1) = t+1 by omega) (move V σ u) (fixed V σ))

private theorem begin_path (x : (K).X t) (hx : (K).d t (t+1) x = 0) :
    (H) t 0 (path V x t 0 (Nat.zero_add _)) = allEval V t x := by
  funext σ
  obtain ⟨T, rfl⟩ := ComposableArrows.mk₀_surjective σ
  funext u
  rw [horizontal_apply]
  have he := split_closed V x hx (show t+0 = t from rfl) u
    (fixed V (ComposableArrows.mk₀ T))
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul] at he
  refine he.trans ?_
  change value V x _ = value V x u
  apply congrArg (value V x)
  funext i
  exact join_left (show t+1+0 = t+1 from rfl) _ _ i


private theorem map_choice (σ : Ar (q+1)) (i : Fin (q+2)) (j : Fin (q+1)) :
    (L).map (finish (δ i) σ) (fixed V (cut (δ i) σ) j) = fixed V σ (i.succAbove j) := by
  let a := leg (V := V) (a := ⦋q⦌) (cut (δ i) σ) j
  have he : a ≫ finish (δ i) σ = leg (V := V) (a := ⦋q+1⦌) σ (i.succAbove j) :=
    (σ.map_comp (homOfLE _) (homOfLE _)).symm
  exact ConcreteCategory.congr_hom (((L).map_comp a (finish (δ i) σ)).symm.trans
    ((L).congr_map he)) (choice V ((cut (δ i) σ).obj j))

private theorem map_move (σ : Ar (q+1)) (i : Fin (q+2)) (u : Fin n → (L).obj (σ.obj 0))
    (j : Fin n) :
    (L).map (finish (δ i) σ)
      (move V (cut (δ i) σ) (fun k => (L).map (start (δ i) σ) (u k)) j) =
        move V σ u j := by
  let a := leg (V := V) (a := ⦋q⦌) (cut (δ i) σ) 0
  have he : a ≫ finish (δ i) σ =
      leg (V := V) (a := ⦋q+1⦌) σ (i.succAbove 0) :=
    (σ.map_comp (homOfLE _) (homOfLE _)).symm
  have h : start (δ i) σ ≫ a ≫ finish (δ i) σ =
      leg (V := V) (a := ⦋q+1⦌) σ 0 := by
    rw [he]
    exact (σ.map_comp (homOfLE _) (homOfLE _)).symm
  have hv := (L).congr_map h
  rw [(L).map_comp, (L).map_comp] at hv
  exact ConcreteCategory.congr_hom hv (u j)

private theorem step_path (x : (K).X t) (hx : (K).d t (t+1) x = 0)
    (n q : ℕ) (e : q+(n+1) = t) :
    (H) n (q+1) (path V x n (q+1) (by omega)) =
      ((M (n+1)).d q (q+1)).hom (path V x (n+1) q e) := by
  funext σ u
  have he := split_closed V x hx (show n+(q+1) = t by omega) (move V σ u) (fixed V σ)
  rw [horizontal_apply]
  refine he.trans ?_
  change _ = ((M (n+1)).d q (q+1)) (path V x (n+1) q e) σ u
  erw [d_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·) ?_
  let w := fun k => (L).map (start (δ i) σ) (u k)
  let E : n+1+(q+1) = t+1 := by omega
  symm
  apply along V x (join E (move V (cut (δ i) σ) w) (fixed V (cut (δ i) σ)))
    (join E (move V σ u) (fixed V σ ∘ i.succAbove)) (finish (δ i) σ)
  intro j
  rcases split_index E j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [join_left, join_left]
    exact map_move V σ i u k
  · rw [join_right, join_right]
    exact map_choice V σ i k

private def forgetIso (q : ℕ) : (M 0).X q ≅ (Y).X q :=
  LinearEquiv.toModuleIso {
    toFun := fun x σ => x σ Fin.elim0
    invFun := fun x σ _ => x σ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => funext fun σ => funext fun t =>
      congrArg (x σ) (Subsingleton.elim _ t)
    right_inv := fun _ => rfl }

private def forgetAll : (M 0) ≅ (Y) :=
  HomologicalComplex.Hom.isoOfComponents (forgetIso V) (by
    intro q j h
    obtain rfl : q+1 = j := h
    have hd : (Y).d q (q+1) = AlternatingCofaceMapComplex.objD
        (cosimplicialModule.obj (chainAlgebras V.R.ring)) q :=
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD _) q
    have he : (M 0).d q (q+1) = AlternatingCofaceMapComplex.objD (strings (F) (L) 0) q :=
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD _) q
    erw [hd, he, AlternatingCofaceMapComplex.objD, AlternatingCofaceMapComplex.objD,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    apply congrArg
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
    exact congrArg ((F).map (finish (δ i) σ)).hom
      (congrArg (x (cut (δ i) σ)) (Subsingleton.elim _ _)))

private theorem end_path (x : (K).X t) :
    (forgetAll V).hom.f t (path V x 0 t rfl) = (crystallineMap V).f t x := by
  funext σ
  rw [crystallineMap_apply]
  change value V x (join (show 0+(t+1) = t+1 by omega) (move V σ Fin.elim0) (fixed V σ)) =
    value V x (fixed V σ)
  apply congrArg (value V x)
  funext j
  let e : 0+(t+1) = t+1 := Nat.zero_add _
  have h : right e j = j := Fin.ext (Nat.zero_add _)
  exact (congrArg (join e (move V σ Fin.elim0) (fixed V σ)) h.symm).trans (join_right e _ _ j)

/-- Evaluation on all chains of thickenings computes the PD cohomology. -/
theorem crystallineMap_quasiIso : QuasiIso (crystallineMap V) := by
  refine staircase_quasi (column (F) (L)) (contract (F) (L) (choice V)) (forgetAll V).hom
    (H) (commute _ _) (horizontal_sq _ _) (contract_closed _ _ (choice V))
    (horizontal_inj _ _ (choice V)) (column_positive V) (quasiIso_of_isIso _)
    (crystallineMap V) (allEval V) (eval_injective V) (eval_exact V) (eval_d V) ?_
  intro t x hx
  exact ⟨path V x, begin_path V x hx, step_path V x hx, end_path V x⟩


variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The comparison from the ordinary reduction of the normalized Adams cochains. -/
def toCrystalline (hc : G.IsICrystalline) (V : Presentation B) :
    (reduced N k).obj V ⟶ algebraCochains.obj (chainAlgebras V.R.ring) :=
  comparison N k hc V ≫ crystallineMap V

theorem toCrystalline_quasiIso (hc : G.IsICrystalline) (V : Presentation B) : QuasiIso (toCrystalline N k hc V) :=
  quasiIso_comp _ _ (hφ := comparison_quasiIso N k hc V) (hφ' := crystallineMap_quasiIso V)

theorem toCrystalline_mul (hc : G.IsICrystalline) (V : Presentation B) :
    Multiplicative (toCrystalline N k hc V)
      ((normalizedProduct (Presentation.completedAlgebras N k) V).lift.extend
        (Ideal.Quotient.mk G.I))
      (alternatingProduct (chainAlgebras V.R.ring)) := by
  intro i j x y
  exact (congrArg ((crystallineMap V).f (i+j)).hom (comparison_mul N k hc V i j x y)).trans
    (crystallineMap_mul V i j _ _)

attribute [local instance] HasDerivedCategory.standard

theorem toCrystalline_natural (hc : G.IsICrystalline) {V W : Presentation B} (g : V ⟶ W) :
    representedBy.map ((reduced N k).map g) ≫ representedBy.map (toCrystalline N k hc W) =
      representedBy.map (toCrystalline N k hc V) ≫ (crystallineDiagram B).map g.base := by
  have h : (reduced N k).map g ≫ toCrystalline N k hc W =
      toCrystalline N k hc V ≫ algebraCochains.map
        (chainPullback ((SmoothAlgebra.toAlgebra B).map g.base)) := by
    rw [toCrystalline, toCrystalline, ← Category.assoc, comparison_natural,
      Category.assoc, crystallineMap_natural, Category.assoc]
    rfl
  exact (representedBy.map_comp _ _).symm.trans
    ((representedBy.congr_map h).trans (representedBy.map_comp _ _))

end Masullo.PartII.Chapter2.FactorialNerve
