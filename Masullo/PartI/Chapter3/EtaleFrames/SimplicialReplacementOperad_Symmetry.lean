module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Laws

/-! # Permutation of any number of homogeneous inputs -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Masullo.ADII.Higher
  BarrattEccles Labelled Equiv Opposite Functor.LaxMonoidal
open scoped Mixed Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]

/-- The symmetry of the first two factors of a right-associated tensor. -/
@[expose] def swapHead (X Y : D) : X ⊗ X ⊗ Y ⟶ X ⊗ X ⊗ Y :=
  (α_ X X Y).inv ≫ ((β_ X X).hom ⊗ₘ 𝟙 Y) ≫ (α_ X X Y).hom

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (G : C ⥤ D) [G.LaxBraided] (X Y : C) {Z : D} (u : Z ⟶ G.obj Y)

private lemma assoc_collect :
    (α_ (G.obj X) (G.obj X) Z).hom ≫
        (𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ u) ≫ μ G X Y)) ≫ μ G X (X ⊗ Y) =
      (μ G X X ⊗ₘ u) ≫ μ G (X ⊗ X) Y ≫ G.map (α_ X X Y).hom := by
  rw [← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc, id_tensorHom_id,
    ← Functor.LaxMonoidal.associativity, tensorHom_comp_whiskerRight_assoc, Category.id_comp]

private lemma swap_collect :
    swapHead (G.obj X) Z ≫ (𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ u) ≫ μ G X Y)) ≫ μ G X (X ⊗ Y) =
      ((𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ u) ≫ μ G X Y)) ≫ μ G X (X ⊗ Y)) ≫ G.map (swapHead X Y) := by
  apply (cancel_epi (α_ (G.obj X) (G.obj X) Z).hom).mp
  rw [swapHead, swapHead, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, assoc_collect,
    ← Category.assoc (α_ _ _ _).hom, assoc_collect, Category.assoc, Category.assoc,
    ← G.map_comp, Iso.hom_inv_id_assoc, G.map_comp, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Functor.LaxBraided.braided,
    G.map_id, Category.id_comp, Category.comp_id]

private lemma cons_collect (d : Z ⟶ Z) (g : Y ⟶ Y)
    (a : d ≫ u = u ≫ G.map g) :
    (𝟙 (G.obj X) ⊗ₘ d) ≫ (𝟙 _ ⊗ₘ u) ≫ μ G X Y =
      ((𝟙 _ ⊗ₘ u) ≫ μ G X Y) ≫ G.map (𝟙 X ⊗ₘ g) := by
  rw [tensorHom_comp_tensorHom_assoc, a, Category.assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc, G.map_id]

private def prepend {n : ℕ} (W : D)
    (g : many (fun _ : Fin n ↦ W) ⟶ many (fun _ : Fin n ↦ W)) :
    many (fun _ : Fin (n+1) ↦ W) ⟶ many (fun _ : Fin (n+1) ↦ W) :=
  𝟙 W ⊗ₘ g

private def prependS {n : ℕ} (S : SimplicialObject C) (g : power S n ⟶ power S n) :
    power S (n+1) ⟶ power S (n+1) := 𝟙 S ⊗ₘ g

private lemma cons_power {n : ℕ} (F : SimplicialObject C ⥤ D) [F.LaxBraided]
    (S : SimplicialObject C) (g : power S n ⟶ power S n)
    (d : many (fun _ : Fin n ↦ F.obj S) ⟶ many (fun _ : Fin n ↦ F.obj S))
    (a : d ≫ shufflePower F S n = shufflePower F S n ≫ F.map g) :
    prepend (F.obj S) d ≫ shufflePower F S (n+1) =
      shufflePower F S (n+1) ≫ F.map (prependS S g) :=
  cons_collect F S (power S n) (shufflePower F S n) d g a

end

variable {R : CommRingCat.{0}}

namespace Element
variable {X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}

theorem map_sign (f : X ⟶ Y) (x : Element X) (z : ℤˣ) :
    (x.sign z).map f = (x.map f).sign z :=
  congrArg (Element.mk x.deg) (map_zsmul (f.f _).hom _ _)

theorem sign_sign (x : Element X) (z t : ℤˣ) :
    (x.sign z).sign t = x.sign (z*t) := by
  unfold sign
  congr 1
  erw [Units.val_mul, mul_comm (z : ℤ), mul_smul]

theorem sign_one (x : Element X) : x.sign 1 = x := by
  simp only [sign, Units.val_one, one_smul]

theorem sign_pair (x : Element X) (y : Element Y) (z : ℤˣ) :
    (x.sign z).pair y = (x.pair y).sign z := by
  apply congrArg (Element.mk (x.deg+y.deg))
  erw [← TensorProduct.smul_tmul', map_zsmul (ιTensorObj X Y _ _ _ rfl).hom]
  rfl

theorem pair_sign (x : Element X) (y : Element Y) (z : ℤˣ) :
    x.pair (y.sign z) = (x.pair y).sign z := by
  apply congrArg (Element.mk (x.deg+y.deg))
  erw [TensorProduct.tmul_smul, map_zsmul (ιTensorObj X Y _ _ _ rfl).hom]
  rfl

theorem pair_eq {n : ℤ} (x : Element X) (y : Element Y) (h : x.deg+y.deg = n) :
    pair x y = ⟨n, ιTensorObj X Y _ _ n h (x.val ⊗ₜ[R] y.val)⟩ := by subst n; rfl

theorem map_assoc (x : Element X) (y : Element Y) (z : Element Z) :
    map (α_ X Y Z).hom (pair (pair x y) z) = pair x (pair y z) := by
  rw [pair_eq x (pair y z) (add_assoc x.deg y.deg z.deg).symm]
  exact congrArg (Element.mk (x.deg+y.deg+z.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_ι_associator_hom X Y Z x.deg y.deg z.deg _ _ _
      rfl rfl rfl (add_assoc _ _ _).symm)) ((x.val ⊗ₜ[R] y.val) ⊗ₜ[R] z.val))

theorem map_swap (x : Element X) (y : Element Y) :
    map (β_ X Y).hom (pair x y) = (pair y x).sign (x.deg*y.deg).negOnePow := by
  rw [pair_eq y x (add_comm y.deg x.deg)]
  exact congrArg (Element.mk (x.deg+y.deg)) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Mixed.ι_braiding X Y x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

theorem map_swapHead (x y : Element X) (z : Element Y) :
    (x.pair (y.pair z)).map (swapHead X Y) =
      (y.pair (x.pair z)).sign (x.deg*y.deg).negOnePow := by
  rw [← map_assoc, swapHead, ← Category.assoc, ← map_comp, Category.assoc,
    Iso.hom_inv_id_assoc, map_comp, tensor, map_swap, sign_pair, map_sign, map_assoc]
  rfl

end Element

section

variable {I : Type} {n : ℕ}
local notation "Ch" => CochainComplex (ModuleCat R) ℤ
local notation "Pow" X:max n:max => many (fun _ : Fin n ↦ X)

/-- Effect of a symmetry on homogeneous generators in a given order. -/
def Moves {X : CochainComplex (ModuleCat.{0} R) ℤ}
    (v w : Fin n → I) (z : (I → ℤ) → ℤˣ) (g : Pow X n ⟶ Pow X n) : Prop :=
  ∀ x : I → Element (R := R) X, (Element.pack fun j ↦ x (v j)).map g =
    (Element.pack fun j ↦ x (w j)).sign (z fun i ↦ (x i).deg)

variable {X : CochainComplex (ModuleCat.{0} R) ℤ}

private theorem moves_cons {v w : Fin (n+1) → I} {z : (I → ℤ) → ℤˣ}
    {g : Pow X n ⟶ Pow X n} (e : v 0 = w 0)
    (h : Moves (fun j : Fin n ↦ v j.succ) (fun j ↦ w j.succ) z g) :
    Moves v w z (prepend X g) := by
  intro x
  erw [prepend, Element.pack, Element.pack, Element.tensor, h x, Element.pair_sign, e]
  rfl

private theorem moves_swap {v w : Fin (n+2) → I} {i j : I}
    (hi : v 0 = j) (hj : v (Fin.succ 0) = i)
    (hi' : w 0 = i) (hj' : w (Fin.succ 0) = j)
    (e : (fun a : Fin n ↦ v a.succ.succ) = (fun a ↦ w a.succ.succ)) :
    Moves v w (fun p ↦ (p j*p i).negOnePow) (swapHead X (Pow X n)) := by
  intro x
  have h : (fun a : Fin n ↦ x (v a.succ.succ)) = (fun a ↦ x (w a.succ.succ)) :=
    funext fun a ↦ congrArg x (congrFun e a)
  simp only [Element.pack, hi, hj, hi', hj', h]
  exact Element.map_swapHead _ _ _

private theorem moves_trans {u v w : Fin n → I} {z z' : (I → ℤ) → ℤˣ}
    {g g' : Pow X n ⟶ Pow X n} (h : Moves u v z g) (h' : Moves v w z' g') :
    Moves u w (fun p ↦ z' p * z p) (g ≫ g') := by
  intro x
  rw [Element.map_comp, h x, Element.map_sign, h' x, Element.sign_sign]

variable (T : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) ⥤
  CochainComplex (ModuleCat.{0} R) ℤ) [T.LaxBraided]
variable (S : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))

private def Lifts (v w : Fin n → I) (z : (I → ℤ) → ℤˣ) : Prop :=
  ∃ (g : power S n ⟶ power S n) (d : Pow ((T).obj S) n ⟶ Pow ((T).obj S) n),
    d ≫ shufflePower T S n = shufflePower T S n ≫ (T).map g ∧
    (∀ s, Moves v w z (X := S.obj s) (g.app s)) ∧ Moves v w z d

private lemma moves_cons_app {v w : Fin (n+1) → I} {z : (I → ℤ) → ℤˣ} (e : v 0 = w 0)
    (g : power S n ⟶ power S n)
    (b : ∀ s, Moves (X := S.obj s) (fun j : Fin n ↦ v j.succ) (fun j ↦ w j.succ) z (g.app s)) :
    ∀ s, Moves (X := S.obj s) v w z ((prependS S g).app s) :=
  fun s ↦ moves_cons (X := S.obj s) (v := v) (w := w) (g := g.app s) e (b s)

private lemma lift_cons {v w : Fin (n+1) → I} {z : (I → ℤ) → ℤˣ} (e : v 0 = w 0)
    (h : Lifts T S (fun j : Fin n ↦ v j.succ) (fun j ↦ w j.succ) z) : Lifts T S v w z := by
  obtain ⟨g,d,a,b,c⟩ := h
  exact ⟨prependS S g, prepend (T.obj S) d, cons_power T S g d a,
    moves_cons_app S e g b,
    moves_cons (X := T.obj S) (v := v) (w := w) (g := d) e c⟩

private lemma lift_swap {v w : Fin (n+2) → I} {i j : I}
    (hi : v 0 = j) (hj : v (Fin.succ 0) = i)
    (hi' : w 0 = i) (hj' : w (Fin.succ 0) = j)
    (e : (fun a : Fin n ↦ v a.succ.succ) = (fun a ↦ w a.succ.succ)) :
    Lifts T S v w (fun p ↦ (p j*p i).negOnePow) := by
  refine ⟨swapHead S (power S n), swapHead ((T).obj S) (Pow ((T).obj S) n),
    swap_collect T S (power S n) (shufflePower T S n),
    fun s ↦ moves_swap hi hj hi' hj' e, moves_swap hi hj hi' hj' e⟩

private lemma lift_trans {u v w : Fin n → I} {z z' : (I → ℤ) → ℤˣ}
    (h : Lifts T S u v z) (h' : Lifts T S v w z') : Lifts T S u w (fun p ↦ z' p * z p) := by
  obtain ⟨g,d,a,b,c⟩ := h
  obtain ⟨g',d',a',b',c'⟩ := h'
  refine ⟨g ≫ g',d ≫ d',?_,fun s ↦ moves_trans (b s) (b' s), moves_trans c c'⟩
  rw [Category.assoc, a', ← Category.assoc, a, Category.assoc, (T).map_comp]

private theorem lift_perm [LinearOrder I] {l k : List I}
    (h : l.Perm k) (hl : l.Nodup) (v w : Fin n → I) (hv : List.ofFn v = l) (hw : List.ofFn w = k) :
    Lifts T S v w (fun p ↦ (inversionDegree p l + inversionDegree p k).negOnePow) := by
  induction h generalizing n with
  | nil =>
    have he := List.ofFn_injective (hv.trans hw.symm)
    subst w
    have ho {X : Ch} : Moves v v (fun _ ↦ 1) (𝟙 (Pow X n)) := by
      intro x
      rw [Element.sign_one]
      rfl
    simp only [inversionDegree, zero_add, Int.negOnePow_zero]
    exact ⟨𝟙 _,𝟙 _,by rw [(T).map_id, Category.id_comp, Category.comp_id],fun _ ↦ ho,ho⟩
  | @cons i l k h ih =>
    cases n with
    | zero => simp at hv
    | succ n =>
      rw [List.ofFn_succ, List.cons.injEq] at hv hw
      have he : (fun p ↦ (inversionDegree p (i::l) + inversionDegree p (i::k)).negOnePow) =
          (fun p ↦ (inversionDegree p l + inversionDegree p k).negOnePow) := by
        funext p
        have hh := (h.map fun j ↦ if j < i then p i * p j else 0).sum_eq
        rw [inversionDegree, inversionDegree, hh, add_add_add_comm, ← two_mul,
          Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]
      rw [he]
      exact lift_cons T S (hv.1.trans hw.1.symm) (ih (List.nodup_cons.mp hl).2 _ _ hv.2 hw.2)
  | swap i j l =>
    have hij : i ≠ j := by
      intro e
      subst i
      exact (List.nodup_cons.mp hl).1 List.mem_cons_self
    have he : (fun p ↦ (inversionDegree p (j::i::l) + inversionDegree p (i::j::l)).negOnePow) =
        (fun p ↦ (p j * p i).negOnePow) := by
      funext p
      rw [inversionDegree_swap _ _ _ _ hij, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [he]
    match n with
    | 0 => simp at hv
    | 1 => simp [List.ofFn_succ] at hv
    | n+2 =>
      rw [List.ofFn_succ, List.ofFn_succ, List.cons.injEq, List.cons.injEq] at hv hw
      exact lift_swap T S hv.1 hv.2.1 hw.1 hw.2.1
        (List.ofFn_injective (hv.2.2.trans hw.2.2.symm))
  | @trans l k m h₁ h₂ ih₁ ih₂ =>
    have hk : ∃ u : Fin n → I, List.ofFn u = k := by
      have he : k.length = n := by rw [← h₁.length_eq, ← hv, List.length_ofFn]
      subst n
      exact ⟨k.get, List.ofFn_get k⟩
    obtain ⟨u,hu⟩ := hk
    have he : (fun p ↦ (inversionDegree p k + inversionDegree p m).negOnePow *
        (inversionDegree p l + inversionDegree p k).negOnePow) =
        (fun p ↦ (inversionDegree p l + inversionDegree p m).negOnePow) := by
      funext p
      rw [← Int.negOnePow_add, show inversionDegree p k + inversionDegree p m +
          (inversionDegree p l + inversionDegree p k) =
            inversionDegree p l + inversionDegree p m + 2 * inversionDegree p k by ring,
        Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [← he]
    exact lift_trans T S (ih₁ hl v u hv hu) (ih₂ (h₁.nodup_iff.mp hl) u w hu hw)

private theorem lift_reorder (ρ : Perm (Fin n)) :
    Lifts T S id ρ (fun p ↦ (inversionDegree p ((List.finRange n).map ρ)).negOnePow) := by
  have h := lift_perm T S (ρ.map_finRange_perm.symm) (List.nodup_finRange n) id ρ
    (by rw [List.ofFn_eq_map, List.map_id]) (by rw [List.ofFn_eq_map])
  simpa only [inversionDegree_finRange, zero_add] using h

/-- Simplicial permutation of n factors. -/
def permuteRows (ρ : Perm (Fin n)) : power S n ⟶ power S n :=
  (lift_reorder (simplicialTotal R) S ρ).choose

/-- Koszul permutation of n copies of the realized complex. -/
def permuteTotal (ρ : Perm (Fin n)) :
    Pow ((simplicialTotal R).obj S) n ⟶ Pow ((simplicialTotal R).obj S) n :=
  (lift_reorder (simplicialTotal R) S ρ).choose_spec.choose

variable (ρ : Perm (Fin n))

theorem permuteRows_pack (s : SimplexCategoryᵒᵖ) (x : Fin n → Element (R := R) (S.obj s)) :
    (Element.pack x).map ((permuteRows S ρ).app s) =
      (Element.pack (fun i ↦ x (ρ i))).sign
        (inversionDegree (fun i ↦ (x i).deg) ((List.finRange n).map ρ)).negOnePow :=
  (lift_reorder (simplicialTotal R) S ρ).choose_spec.choose_spec.2.1 s x

theorem permuteTotal_pack (x : Fin n → Element (R := R) ((simplicialTotal R).obj S)) :
    (Element.pack x).map (permuteTotal S ρ) =
      (Element.pack (fun i ↦ x (ρ i))).sign
        (inversionDegree (fun i ↦ (x i).deg) ((List.finRange n).map ρ)).negOnePow :=
  (lift_reorder (simplicialTotal R) S ρ).choose_spec.choose_spec.2.2 x

theorem permuteTotal_shufflePower :
    permuteTotal S ρ ≫ shufflePower (simplicialTotal R) S n =
      shufflePower (simplicialTotal R) S n ≫ (simplicialTotal R).map (permuteRows S ρ) :=
  (lift_reorder (simplicialTotal R) S ρ).choose_spec.choose_spec.1

end

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (T : SimplicialObject C ⥤ D) [T.LaxMonoidal] {S X : SimplicialObject C} {P : D} {n : ℕ}

private theorem realizeOperation_act (j : P ⟶ T.obj S) (u : S ⊗ power X n ⟶ X)
    (a : S ⟶ S) (b : P ⟶ P) (g : power X n ⟶ power X n)
    (d : many (fun _ : Fin n ↦ T.obj X) ⟶ many (fun _ : Fin n ↦ T.obj X))
    (h : b ≫ j = j ≫ T.map a)
    (k : d ≫ shufflePower T X n = shufflePower T X n ≫ T.map g)
    (e : (a ⊗ₘ g) ≫ u = u) :
    (b ⊗ₘ d) ≫ realizeOperation T j u = realizeOperation T j u := by
  rw [realizeOperation, tensorHom_comp_tensorHom_assoc, h, k,
    ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, ← T.map_comp, e]

end

variable (A : ChainAlgebra R) {n : ℕ} (ρ : Perm (Fin n))

theorem rowAction_equivariant {s : SimplexCategory} (a : («EΣ» n).obj (op s)) :
    (permuteRows (replacement A) ρ).app (op s) ≫ rowAction A ((act ρ).app (op s) a) =
      rowAction A a := by
  refine rows_ext A fun F x ↦ ?_
  erw [Element.map_comp, permuteRows_pack (replacement A) ρ (op s)
      (fun i ↦ insert A (F i) (x i)), Element.map_sign, rowAction_act]
  change ((Element.pack fun i ↦ insert A (F i) (x i)).map (rowAction A a) |>.sign
      (inversionDegree (fun i ↦ (x i).deg) ((List.finRange n).map ρ)).negOnePow).sign
      (inversionDegree (fun i ↦ (x i).deg) ((List.finRange n).map ρ)).negOnePow = _
  rw [Element.sign_sign, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Element.sign_one]

private theorem parameterRow_act (s : SimplexCategoryᵒᵖ)
    (g : many (fun _ : Fin n ↦ row A s.unop) ⟶ many (fun _ : Fin n ↦ row A s.unop))
    (h : ∀ a : («EΣ» n).obj s, g ≫ rowAction A ((act ρ).app s a) = rowAction A a) :
    ((parameterMap R (act ρ)).app s ⊗ₘ g) ≫ parameterRow A s.unop n = parameterRow A s.unop n := by
  refine Cofan.IsColimit.hom_ext (Distribution.right _
    (fun a : («EΣ» n).obj s ↦ parameter R («EΣ» n) a) (coproductIsCoproduct _)) _ _ fun a ↦ ?_
  change parameter R («EΣ» n) a ▷ _ ≫ _ = parameter R («EΣ» n) a ▷ _ ≫ _
  rw [whiskerRight_comp_tensorHom_assoc, parameter_parameterMap, tensorHom_def', Category.assoc,
    parameterRow_ι, leftUnitor_naturality_assoc, h, parameterRow_ι]

theorem simplicialAction_act :
    (parameterMap R (act ρ) ⊗ₘ permuteRows (replacement A) ρ) ≫ simplicialAction A n =
      simplicialAction A n := by
  ext s : 1
  exact parameterRow_act A ρ s _ (rowAction_equivariant A ρ (s := s.unop))

/-- Equivariance of the chain maps for every arity and every permutation,
including all signs of the total cochain degrees. -/
theorem dgAction_act :
    (extendMap ((EInfinity.BE R).action ρ) ComplexShape.embeddingDownNat ⊗ₘ
      permuteTotal (replacement A) ρ) ≫ dgAction A n = dgAction A n := by
  erw [BE_action]
  exact realizeOperation_act (simplicialTotal R) (parameterChain R («EΣ» n))
    (simplicialAction A n) _ _ _ _ (parameterChain_natural R (act ρ))
    (permuteTotal_shufflePower (replacement A) ρ) (simplicialAction_act A ρ)

end Masullo.Complete.EInfinity.InjectionBar
