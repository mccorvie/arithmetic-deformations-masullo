module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesOperad
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffle

/-!
# Finite tensor products for the Barratt–Eccles shuffle

A binary lax braided structure yields the finite maps of RS Proposition 2.16
and Remark 2.19, p. 9. For each change of parentheses or order we keep
both the chain isomorphism and the corresponding bijection on products.
The same induction proves their compatibility with the tensorator and
computes the Koszul sign on homogeneous tensors.

To compare two expressions, flatten each to a right-associated list
and use adjacent transpositions. The sign on each side is measured against
the order of the labels. Thus only the target contributes when the source
is ordered. For substitution we order parents before leaves and use the
given numbering of the leaves, including when some blocks are empty.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory AlgebraicTopology DoldKan SimplicialShuffle
open scoped Simplicial DoldKan TensorProduct
open BarrattEccles

/-- Normalized chains on translation nerves, functorial in the vertex set. -/
@[expose] def translationChains (S : Type) [CommRing S] :
    Type ⥤ ChainComplex (ModuleCat S) ℕ where
  obj := N S
  map f := push S f
  map_id _ := push_id S
  map_comp f g := (push_comp S f g).symm

open Homogeneous
variable {R : Type} [CommRing R]

section
open HomologicalComplex hiding X
variable {X Y Z W : ChainComplex (ModuleCat.{0} R) ℕ}

private lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Homogeneous X) :
    map (f ≫ g) x = map g (map f x) := rfl

private lemma map_signed (f : X ⟶ Y) (a : ℕ) (x : Homogeneous X) :
    map f (signed a x) = signed a (map f x) :=
  congrArg (Homogeneous.mk x.deg) (map_smul (f.f _).hom _ x.val)

private lemma signed_add (a b : ℕ) (x : Homogeneous X) :
    signed (a+b) x = signed a (signed b x) := by
  simp only [signed, pow_add, mul_smul]
  rfl

private lemma signed_zero (x : Homogeneous X) : signed 0 x = x := by
  simp only [signed, pow_zero, one_smul]

private lemma signed_twice (a : ℕ) (x : Homogeneous X) : signed a (signed a x) = x := by
  rw [← signed_add, ← two_mul, signed, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma sign_aux {A B C : ModuleCat R} (f : A ⊗ B ⟶ C)
    (x : A) (y : B) (a b : ℕ) :
    (-1 : R)^(a+b) • f (x ⊗ₜ[R] y) = f (((-1 : R)^a • x) ⊗ₜ[R] ((-1 : R)^b • y)) := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, pow_add, mul_smul,
    ← map_smul f.hom, ← map_smul f.hom]

private lemma pair_sign (a b : ℕ) (x : Homogeneous X) (y : Homogeneous Y) :
    signed (a+b) (pair x y) = pair (signed a x) (signed b y) := by
  exact congrArg (Homogeneous.mk (x.deg+y.deg))
    (sign_aux (ιTensorObj X Y _ _ _ rfl) x.val y.val a b)

private lemma map_tensor (f : X ⟶ Z) (g : Y ⟶ W) (x : Homogeneous X) (y : Homogeneous Y) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y) :=
  congrArg (Homogeneous.mk (x.deg+y.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_tensorHom f g x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

private lemma pair_eq {n : ℕ} (x : Homogeneous X) (y : Homogeneous Y)
    (h : x.deg+y.deg = n) :
    pair x y = ⟨n, ιTensorObj X Y _ _ n h (x.val ⊗ₜ[R] y.val)⟩ := by subst n; rfl

private lemma map_assoc (x : Homogeneous X) (y : Homogeneous Y) (z : Homogeneous Z) :
    map (α_ X Y Z).hom (pair (pair x y) z) = pair x (pair y z) := by
  rw [pair_eq x (pair y z) (Nat.add_assoc x.deg y.deg z.deg).symm]
  exact congrArg (Homogeneous.mk (x.deg+y.deg+z.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_ι_associator_hom X Y Z x.deg y.deg z.deg _ _ _
      rfl rfl rfl (Nat.add_assoc _ _ _).symm)) ((x.val ⊗ₜ[R] y.val) ⊗ₜ[R] z.val))

private lemma pow_sign {A : ModuleCat R} (a : ℕ) (x : A) :
    ((-1 : ℤ)^a) • x = (-1 : R)^a • x := by
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma map_swap (x : Homogeneous X) (y : Homogeneous Y) :
    map (β_ X Y).hom (pair x y) = signed (x.deg*y.deg) (pair y x) := by
  rw [pair_eq y x (Nat.add_comm y.deg x.deg)]
  apply congrArg (Homogeneous.mk (x.deg+y.deg))
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_braiding X Y x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val)).trans ?_
  exact pow_sign (A := (Y ⊗ X).X (x.deg+y.deg)) (x.deg*y.deg)
    (ιTensorObj Y X _ _ _ (Nat.add_comm y.deg x.deg) (y.val ⊗ₜ[R] x.val))

private def oneH (S : Type) [CommRing S] :
    Homogeneous (𝟙_ (ChainComplex (ModuleCat S) ℕ)) := ⟨0, (1 : S)⟩

private lemma map_left (x : Homogeneous X) : map (λ_ X).hom (pair (oneH R) x) = x := by
  rw [pair_eq (oneH R) x (Nat.zero_add x.deg)]
  exact congrArg (Homogeneous.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_leftUnitor_hom_f X x.deg))
      ((1 : R) ⊗ₜ[R] x.val)).trans (one_smul R x.val))

private lemma map_right (x : Homogeneous X) : map (ρ_ X).hom (pair x (oneH R)) = x := by
  exact congrArg (Homogeneous.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f X x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

end

variable {I : Type} {r m : ℕ}

section

private def blocks {r : ℕ} (l : Fin r → List I) := (List.finRange r).flatMap l

private lemma blocks_succ (l : Fin (r+1) → List I) :
    blocks l = l 0 ++ blocks (fun i ↦ l i.succ) := by
  simp only [blocks, List.finRange_succ, List.flatMap_cons, List.flatMap_map]

private lemma blocks_sum (l : Fin r → List I) (f : I → ℕ) :
    ((blocks l).map f).sum = ∑ i, ((l i).map f).sum := by
  induction r with
  | zero => simp [blocks]
  | succ r ih => rw [blocks_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_succ]

private def score (f : I → I → ℕ) : List I → ℕ
  | [] => 0
  | i :: l => (l.map (f i)).sum + score f l

private def cross (f : I → I → ℕ) (l k : List I) :=
  (l.map fun i => (k.map (f i)).sum).sum

private lemma score_append (f : I → I → ℕ) (l k : List I) :
    score f (l ++ k) = cross f l k + (score f l + score f k) := by
  induction l with
  | nil => simp [score, cross]
  | cons i l ih =>
    rw [List.cons_append, score, ih, score, List.map_append, List.sum_append]
    simp only [cross, List.map_cons, List.sum_cons]
    omega

private lemma cross_perm (f : I → I → ℕ) {l l' k k' : List I}
    (h : l.Perm l') (g : k.Perm k') : cross f l k = cross f l' k' := by
  unfold cross
  rw [(h.map _).sum_eq]
  simp only [(g.map _).sum_eq]

private lemma score_blocks (f : I → I → ℕ) (l : Fin r → List I) :
    score f (blocks l) = (∑ i, score f (l i)) +
      ∑ i, ∑ j, if i < j then cross f (l i) (l j) else 0 := by
  induction r with
  | zero => simp [blocks, score]
  | succ r ih =>
    rw [blocks_succ, score_append, ih, Fin.sum_univ_succ, Fin.sum_univ_succ
      (fun i ↦ ∑ j, if i < j then cross f (l i) (l j) else 0)]
    have hh : cross f (l 0) (blocks (fun i ↦ l i.succ)) =
        ∑ i : Fin r, cross f (l 0) (l i.succ) := by
      unfold cross
      generalize l 0 = t
      induction t with
      | nil => simp
      | cons a t h =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [h, blocks_sum]
    rw [hh]
    simp only [Fin.sum_univ_succ (n := r), lt_self_iff_false, Fin.succ_lt_succ_iff,
      Fin.not_lt_zero, Fin.succ_pos, ite_false, ite_true, zero_add]
    ac_rfl

private lemma singles (f : I → I → ℕ) (u : Fin r → I) :
    score f (blocks (fun i ↦ [u i])) = ∑ i, ∑ j, if i < j then f (u i) (u j) else 0 := by
  simp [score_blocks, cross, score]

end

open Functor.LaxMonoidal
section
variable {D : Type*} [Category* D] [MonoidalCategory D] (F : Type ⥤ D) [F.LaxMonoidal]

/-- The iterated tensorator followed by assembly of the dependent tuple.
The empty family uses the lax unit. -/
@[expose] def shuffleFamily : {r : ℕ} → (B : Fin r → Type) →
    many (fun i ↦ F.obj (B i)) ⟶ F.obj (∀ i, B i)
  | 0, B => Functor.LaxMonoidal.ε F ≫ F.map (↾(Equiv.equivPUnit (∀ i, B i)).symm)
  | r + 1, B => (𝟙 (F.obj (B 0)) ⊗ₘ shuffleFamily (fun i ↦ B i.succ)) ≫
      μ F (B 0) (∀ i : Fin r, B i.succ) ≫ F.map (↾Fin.consEquiv B)

private def join (A : Type) (B : Fin r → Type) :
    F.obj A ⊗ many (fun i ↦ F.obj (B i)) ⟶ F.obj (A × (∀ i, B i)) :=
  (𝟙 _ ⊗ₘ shuffleFamily F B) ≫ μ F A _

end

variable (F : Type ⥤ ChainComplex (ModuleCat.{0} R) ℕ) [F.LaxBraided]

/-- A parenthesized family of factors, interpreted both in chains and in sets. -/
private structure Form (I : Type) where
  labels : List I
  obj (X : I → ChainComplex (ModuleCat.{0} R) ℕ) : ChainComplex (ModuleCat.{0} R) ℕ
  pure {X : I → ChainComplex (ModuleCat.{0} R) ℕ} : (∀ i, Homogeneous (X i)) → Homogeneous (obj X)
  tup (B : I → Type) : Type
  fill {B : I → Type} : (∀ i, B i) → tup B
  collect (B : I → Type) : obj (fun i ↦ F.obj (B i)) ⟶ F.obj (tup B)

private def atom (i : I) : Form F I where
  labels := [i]
  obj X := X i
  pure x := x i
  tup B := B i
  fill b := b i
  collect _ := 𝟙 _

private def empty : Form F I where
  labels := []
  obj _ := 𝟙_ _
  pure _ := oneH R
  tup _ := PUnit
  fill _ := PUnit.unit
  collect _ := Functor.LaxMonoidal.ε F

variable {F}

private def fork (P Q : Form F I) : Form F I where
  labels := P.labels ++ Q.labels
  obj X := P.obj X ⊗ Q.obj X
  pure x := pair (P.pure x) (Q.pure x)
  tup B := P.tup B × Q.tup B
  fill b := (P.fill b, Q.fill b)
  collect B := (P.collect B ⊗ₘ Q.collect B) ≫ μ F _ _

private def series (P : Fin r → Form F I) : Form F I where
  labels := blocks (fun i ↦ (P i).labels)
  obj X := many (fun i ↦ (P i).obj X)
  pure x := pack (fun i ↦ (P i).pure x)
  tup B := ∀ i, (P i).tup B
  fill b i := (P i).fill b
  collect B := manyMap (fun i ↦ (P i).collect B) ≫ shuffleFamily F _

variable [LinearOrder I]

private def weight {X : I → ChainComplex (ModuleCat.{0} R) ℕ} (x : ∀ i, Homogeneous (X i)) (i j : I) :=
  if j < i then (x i).deg * (x j).deg else 0

private def oriented (P : Form F I) {X : I → ChainComplex (ModuleCat.{0} R) ℕ} (x : ∀ i, Homogeneous (X i)) :=
  signed (score (weight x) P.labels) (P.pure x)

/-- An isomorphism of tensor expressions together with its action before and
after shuffling. Each side is signed relative to the same order of labels. -/
private structure Move (P Q : Form F I) where
  perm : P.labels.Perm Q.labels
  iso (X : I → ChainComplex (ModuleCat.{0} R) ℕ) : P.obj X ≅ Q.obj X
  act {X : I → ChainComplex (ModuleCat.{0} R) ℕ} (x : ∀ i, Homogeneous (X i)) :
    map (iso X).hom (oriented P x) = oriented Q x
  coord (B : I → Type) : P.tup B ≃ Q.tup B
  onFill {B : I → Type} (b : ∀ i, B i) : coord B (P.fill b) = Q.fill b
  square (B : I → Type) :
    (iso (fun i ↦ F.obj (B i))).hom ≫ Q.collect B = P.collect B ≫ F.map (↾coord B)

section
variable {D : Type*} [Category* D] [MonoidalCategory D]
private lemma collect_assoc (G : Type ⥤ D) [G.LaxMonoidal] {X Y Z : D} {A B C : Type}
    (a : X ⟶ G.obj A) (b : Y ⟶ G.obj B) (c : Z ⟶ G.obj C) :
    (α_ X Y Z).hom ≫ (a ⊗ₘ ((b ⊗ₘ c) ≫ μ G B C)) ≫ μ G A (B ⊗ C) =
      ((((a ⊗ₘ b) ≫ μ G A B) ⊗ₘ c) ≫ μ G (A ⊗ B) C) ≫ G.map (α_ A B C).hom := by
  rw [Category.assoc _ (μ G (A ⊗ B) C), ← tensorHom_comp_whiskerLeft_assoc,
    ← tensorHom_comp_whiskerRight_assoc, ← associator_naturality_assoc,
    Functor.LaxMonoidal.associativity]

private lemma collect_tensor (G : Type ⥤ D) [G.LaxMonoidal] {X Y X' Y' : D} {A B A' B' : Type}
    {a : X ⟶ G.obj A} {b : Y ⟶ G.obj B} {a' : X' ⟶ G.obj A'} {b' : Y' ⟶ G.obj B'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {s : A ⟶ A'} {t : B ⟶ B'}
    (h : u ≫ a' = a ≫ G.map s) (k : v ≫ b' = b ≫ G.map t) :
    (u ⊗ₘ v) ≫ (a' ⊗ₘ b') ≫ μ G A' B' = ((a ⊗ₘ b) ≫ μ G A B) ≫ G.map (s ⊗ₘ t) := by
  rw [tensorHom_comp_tensorHom_assoc, h, k, ← tensorHom_comp_tensorHom_assoc, μ_natural,
    Category.assoc]
end

namespace Move

private def refl (P : Form F I) : Move P P where
  perm := .refl _
  iso _ := Iso.refl _
  act _ := rfl
  coord _ := Equiv.refl _
  onFill _ := rfl
  square B := by
    change 𝟙 _ ≫ _ = _ ≫ F.map (𝟙 _)
    rw [Category.id_comp, F.map_id, Category.comp_id]

private def trans {P Q T : Form F I} (a : Move P Q) (b : Move Q T) : Move P T where
  perm := a.perm.trans b.perm
  iso X := a.iso X ≪≫ b.iso X
  act x := by rw [Iso.trans_hom, map_comp, a.act, b.act]
  coord B := (a.coord B).trans (b.coord B)
  onFill x := by rw [Equiv.trans_apply, a.onFill, b.onFill]
  square B := by
    rw [Iso.trans_hom, Category.assoc, b.square, ← Category.assoc, a.square,
      Category.assoc, ← F.map_comp]
    rfl

private def symm {P Q : Form F I} (a : Move P Q) : Move Q P where
  perm := a.perm.symm
  iso X := (a.iso X).symm
  act {X} x := by
    rw [Iso.symm_hom, ← a.act, ← map_comp, Iso.hom_inv_id]; rfl
  coord B := (a.coord B).symm
  onFill x := by rw [← a.onFill, Equiv.symm_apply_apply]
  square B := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, a.square, Category.assoc,
      ← F.map_comp]
    have h : (↾a.coord B) ≫ (↾(a.coord B).symm) = 𝟙 _ := by
      ext x; exact (a.coord B).symm_apply_apply x
    rw [h, F.map_id, Category.comp_id]

private lemma orient_fork (P Q : Form F I) {X : I → ChainComplex (ModuleCat.{0} R) ℕ} (x : ∀ i, Homogeneous (X i)) :
    oriented (fork P Q) x = signed (cross (weight x) P.labels Q.labels)
      (pair (oriented P x) (oriented Q x)) := by
  simp only [oriented, fork, score_append, signed_add _ (_ + _), pair_sign]

private def tensor {P Q T U : Form F I} (a : Move P Q) (b : Move T U) : Move (fork P T) (fork Q U) where
  perm := a.perm.append b.perm
  iso X := tensorIso (a.iso X) (b.iso X)
  act x := by
    erw [tensorIso_hom, orient_fork, map_signed, map_tensor, a.act, b.act, orient_fork,
      cross_perm _ a.perm b.perm]
    rfl
  coord B := Equiv.prodCongr (a.coord B) (b.coord B)
  onFill x := congrArg₂ Prod.mk (a.onFill x) (b.onFill x)
  square B := by
    exact collect_tensor F (a.square B) (b.square B)

private def assoc (P Q T : Form F I) :
    Move (fork (fork P Q) T) (fork P (fork Q T)) where
  perm := by simp only [fork, List.append_assoc, List.Perm.refl]
  iso X := α_ (P.obj X) (Q.obj X) (T.obj X)
  act x := by
    dsimp only [oriented, fork]
    rw [map_signed, map_assoc, List.append_assoc]
  coord _ := Equiv.prodAssoc _ _ _
  onFill _ := rfl
  square B := by
    dsimp only [fork]
    exact collect_assoc F _ _ _

private def left (P : Form F I) : Move (fork (empty F) P) P where
  perm := .refl _
  iso X := λ_ (P.obj X)
  act x := by
    rw [oriented, map_signed]
    exact congrArg (signed _) (map_left _)
  coord _ := Equiv.punitProd _
  onFill _ := rfl
  square B := by
    dsimp only [fork, empty]
    erw [Category.assoc, ε_tensorHom_comp_μ_assoc, ← F.map_comp]
    change _ = _ ≫ _ ≫ F.map ((λ_ _).inv ≫ (λ_ _).hom)
    rw [Iso.inv_hom_id, F.map_id, Category.comp_id, leftUnitor_naturality]

private def right (P : Form F I) : Move (fork P (empty F)) P where
  perm := by simp [fork, empty]
  iso X := ρ_ (P.obj X)
  act x := by
    dsimp only [oriented, fork, empty]
    rw [map_signed, map_right, List.append_nil]
  coord _ := Equiv.prodPUnit _
  onFill _ := rfl
  square B := by
    dsimp only [fork, empty]
    erw [Category.assoc, tensorHom_ε_comp_μ_assoc, ← F.map_comp]
    change _ = _ ≫ _ ≫ F.map ((ρ_ _).inv ≫ (ρ_ _).hom)
    rw [Iso.inv_hom_id, F.map_id, Category.comp_id, rightUnitor_naturality]

private def swap (i j : I) : Move (fork (atom F i) (atom F j))
    (fork (atom F j) (atom F i)) := by
  by_cases h : i = j
  · subst j; exact refl _
  refine ⟨List.Perm.swap j i [], fun X => β_ (X i) (X j), ?_,
    fun _ => Equiv.prodComm _ _, fun _ => rfl, ?_⟩
  · intro X x
    simp only [oriented, fork, atom, List.singleton_append, score, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_signed, map_swap, weight]
    rcases lt_or_gt_of_ne h with hij | hij
    · rw [ite_eq_right hij.not_gt, ite_eq_left hij, signed_zero, Nat.mul_comm]
    · rw [ite_eq_left hij, ite_eq_right hij.not_gt, signed_zero, signed_twice]
  · intro B
    dsimp only [fork, atom]
    erw [tensorHom_id, id_whiskerRight, Category.id_comp,
      tensorHom_id, id_whiskerRight, Category.id_comp]
    exact (Functor.LaxBraided.braided (F := F) _ _).symm

end Move

private def spine (F : Type ⥤ ChainComplex (ModuleCat.{0} R) ℕ) [F.LaxBraided] : List I → Form F I
  | [] => empty F
  | i :: l => fork (atom F i) (spine F l)

private def appendMove (l k : List I) :
    Move (fork (spine F l) (spine F k)) (spine F (l ++ k)) := by
  induction l with
  | nil => exact Move.left _
  | cons i l ih =>
    exact (Move.assoc (atom F i) _ _).trans ((Move.refl _).tensor ih)

private lemma permMove {l k : List I} (h : l.Perm k) :
    Nonempty (Move (spine F l) (spine F k)) := by
  induction h with
  | nil => exact ⟨Move.refl _⟩
  | cons i _ ih => exact ⟨(Move.refl (atom F i)).tensor ih.some⟩
  | swap i j l =>
    exact ⟨(Move.assoc (atom F j) (atom F i) (spine F l)).symm.trans
      (((Move.swap j i).tensor (Move.refl _)).trans (Move.assoc _ _ _))⟩
  | trans _ _ ih ik => exact ⟨ih.some.trans ik.some⟩

private def Flatten (P : Form F I) := Move P (spine F P.labels)

private def flatAtom (i : I) : Flatten (atom F i) := (Move.right _).symm

private def flatFork {P Q : Form F I} (a : Flatten P) (b : Flatten Q) : Flatten (fork P Q) :=
  (Move.tensor a b).trans (appendMove _ _)

private def series_zero (P : Fin 0 → Form F I) :
    Move (empty F) (series P) where
  perm := .refl _
  iso _ := Iso.refl _
  act _ := rfl
  coord B := (Equiv.equivPUnit (∀ i, (P i).tup B)).symm
  onFill _ := funext fun i => Fin.elim0 i
  square B := by
    change 𝟙 _ ≫ 𝟙 _ ≫ _ = _
    erw [Category.id_comp, Category.id_comp]

private def series_succ (P : Fin (r+1) → Form F I) :
    Move (fork (P 0) (series (fun i ↦ P i.succ))) (series P) where
  perm := by dsimp only [fork, series]; rw [blocks_succ]
  iso _ := Iso.refl _
  act x := by
    dsimp only [oriented, series, fork]
    rw [blocks_succ]
    rfl
  coord B := Fin.consEquiv (fun i ↦ (P i).tup B)
  onFill b := Fin.cons_self_tail (fun i ↦ (P i).fill b)
  square B := by
    let G := fun i ↦ (P i).tup B
    let a := (P 0).collect B
    let t := manyMap (fun i : Fin r ↦ (P i.succ).collect B)
    let g := shuffleFamily F (fun i : Fin r ↦ G i.succ)
    change 𝟙 _ ≫ (a ⊗ₘ t) ≫ (𝟙 _ ⊗ₘ g) ≫ μ F _ _ ≫ F.map (↾Fin.consEquiv G) =
      ((a ⊗ₘ (t ≫ g)) ≫ μ F _ _) ≫ _
    erw [Category.id_comp, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]
    rfl

private def flatSeries (P : Fin r → Form F I) (h : ∀ i, Flatten (P i)) :
    Flatten (series P) := by
  induction r with
  | zero => exact (series_zero P).symm
  | succ r ih =>
    refine (series_succ P).symm.trans ?_
    unfold series
    dsimp only
    rw [blocks_succ]
    exact flatFork (h 0) (ih (fun i ↦ P i.succ) (fun i ↦ h i.succ))

private def rearrange {P Q : Form F I} (a : Flatten P) (b : Flatten Q)
    (h : P.labels.Perm Q.labels) : Move P Q :=
  Move.trans a ((permMove h).some.trans (Move.symm b))

section
variable (F)

private lemma blocks_one (u : Fin r → I) :
    blocks (fun i ↦ [u i]) = (List.finRange r).map u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [blocks_succ, ih (fun i ↦ u i.succ), List.finRange_succ, List.map_cons, List.map_map]
    rfl

private def reorder (ρ : Equiv.Perm (Fin r)) :
    Move (series (fun i : Fin r ↦ atom F i)) (series (fun i ↦ atom F (ρ i))) :=
  rearrange (flatSeries _ (fun i ↦ flatAtom i)) (flatSeries _ (fun i ↦ flatAtom (ρ i))) (by
    dsimp only [series, atom]
    rw [blocks_one (fun i ↦ i), blocks_one ρ]
    simpa using ρ.map_finRange_perm.symm)

private def permute (ρ : Equiv.Perm (Fin r)) (Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ) :
    many Y ≅ many (fun i ↦ Y (ρ i)) := (reorder F ρ).iso Y

private theorem permute_pure (ρ : Equiv.Perm (Fin r)) {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ}
    (y : ∀ i, Homogeneous (Y i)) :
    map (permute F ρ Y).hom (pack y) =
      signed (inversions ρ (fun i ↦ (y i).deg)) (pack (fun i ↦ y (ρ i))) := by
  have h := (reorder F ρ).act y
  have hz : score (weight y) (blocks (fun i : Fin r ↦ [i])) = 0 := by
    rw [singles _ (fun i ↦ i)]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : i < j
    · simp only [hj, hj.not_gt, weight, ite_true, ite_false]
    · simp only [hj, ite_false]
  dsimp only [oriented, series, atom] at h
  rw [hz, signed_zero, singles _ ρ] at h
  simp only [weight, ← ite_and] at h
  exact h

private lemma gather_atoms (u : Fin r → I) (B : I → Type) :
    (series (fun i ↦ atom F (u i))).collect B = shuffleFamily F (fun i ↦ B (u i)) := by
  dsimp only [series, atom]
  rw [manyMap_id, Category.id_comp]

private lemma permute_square (ρ : Equiv.Perm (Fin r)) (B : Fin r → Type) :
    (permute F ρ (fun i ↦ F.obj (B i))).hom ≫ shuffleFamily F (fun i ↦ B (ρ i)) =
      shuffleFamily F B ≫ F.map (↾fun x i ↦ x (ρ i)) := by
  have h := (reorder F ρ).square B
  erw [gather_atoms F ρ, gather_atoms F id] at h
  have hc : ⇑((reorder F ρ).coord B) = fun (x : ∀ i, B i) i ↦ x (ρ i) :=
    funext fun x => (reorder F ρ).onFill x
  rw [hc] at h
  exact h

end

section
variable {k : Fin r → ℕ}
local notation "L" => Fin r ⊕ₗ Fin m
local notation "par" => fun i : Fin r ↦ (toLex (Sum.inl i) : L)
local notation "leaf" => fun a : Fin m ↦ (toLex (Sum.inr a) : L)

private def children (b : (Σ i, Fin (k i)) ≃ Fin m) (i : Fin r) :=
  blocks (fun j ↦ [leaf (b ⟨i, j⟩)])

private lemma count_as_sum (l : List I) (x : I) :
    l.count x = (l.map fun y ↦ if y = x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.count_cons, ih, add_comm]

private lemma perm_of_sums {l k : List I} (h : ∀ f : I → ℕ, (l.map f).sum = (k.map f).sum) :
    l.Perm k := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_as_sum, count_as_sum]
  exact h _

private lemma group_perm (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (blocks (fun i ↦ [par i]) ++ blocks (fun a ↦ [leaf a])).Perm
      (blocks fun i ↦ par i :: children b i) := by
  apply perm_of_sums
  intro f
  rw [List.map_append, List.sum_append]
  simp only [children, blocks_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Finset.sum_add_distrib]
  congr 1
  rw [← b.sum_comp, Fintype.sum_sigma]

private lemma ascending (p : I → ℕ) (u : Fin r → I) (h : StrictMono u) :
    score (fun i j ↦ if j < i then p i * p j else 0) (blocks (fun i ↦ [u i])) = 0 := by
  rw [singles _ u]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases g : i < j
  · simp only [g, (h g).not_gt, ite_true, ite_false]
  · simp only [g, ite_false]

private lemma group_zero (p : L → ℕ) :
    score (fun i j ↦ if j < i then p i * p j else 0)
      (blocks (fun i ↦ [par i]) ++ blocks (fun a ↦ [leaf a])) = 0 := by
  rw [score_append, ascending p par (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h),
    ascending p leaf (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)]
  simp [cross, blocks_sum]

private def leafCost (q : Fin m → ℕ) (a a' : Fin m) :=
  if a' < a then q a * q a' else 0

private lemma crossing_blocks (b : (Σ i, Fin (k i)) ≃ Fin m) (p : L → ℕ)
    (i i' : Fin r) (h : i < i') :
    cross (fun u v ↦ if v < u then p u * p v else 0)
      (par i :: children b i) (par i' :: children b i') =
    (∑ j, p (par i') * p (leaf (b ⟨i,j⟩))) +
      ∑ j, ∑ j', leafCost (fun a ↦ p (leaf a)) (b ⟨i,j⟩) (b ⟨i',j'⟩) := by
  simp only [cross, children, List.map_cons, List.sum_cons, blocks_sum, List.map_nil,
    List.sum_nil, add_zero, Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff,
    Sum.Lex.inl_lt_inr, Sum.Lex.not_inr_lt_inl, h.not_gt, ite_true, ite_false,
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, leafCost]
  simp only [Nat.mul_comm]

private lemma leaf_score (b : (Σ i, Fin (k i)) ≃ Fin m) (p : L → ℕ) (i : Fin r) :
    score (fun u v ↦ if v < u then p u * p v else 0) (par i :: children b i) =
      ∑ j, ∑ j', if j < j' then
        leafCost (fun a ↦ p (leaf a)) (b ⟨i,j⟩) (b ⟨i,j'⟩) else 0 := by
  rw [score, children, singles _ (fun j ↦ leaf (b ⟨i,j⟩))]
  simp [blocks_sum, leafCost]

private lemma parents_sum (b : (Σ i, Fin (k i)) ≃ Fin m) (p : Fin r → ℕ) (q : Fin m → ℕ) :
    (∑ i, ∑ a, if (b.symm a).1 < i then p i * q a else 0) =
    ∑ i, ∑ i', if i < i' then ∑ j, p i' * q (b ⟨i,j⟩) else 0 := by
  rw [Finset.sum_comm]
  rw [← b.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]

private lemma within_sum (b : (Σ i, Fin (k i)) ≃ Fin m) (q : Fin m → ℕ) (i i' : Fin r) :
    (∑ j : Fin (k i), ∑ j' : Fin (k i'),
      if b ⟨i', j'⟩ < b ⟨i, j⟩ ∧ slots k ⟨i,j⟩ < slots k ⟨i',j'⟩
      then q (b ⟨i',j'⟩) * q (b ⟨i,j⟩) else 0) =
    (if i = i' then ∑ j, ∑ j', if j < j' then leafCost q (b ⟨i,j⟩) (b ⟨i,j'⟩) else 0 else 0) +
    (if i < i' then ∑ j, ∑ j', leafCost q (b ⟨i,j⟩) (b ⟨i',j'⟩) else 0) := by
  rcases lt_trichotomy i i' with h | rfl | h
  · simp [slots_lt, h, h.ne, leafCost, Nat.mul_comm]
  · simp [slots_lt, leafCost, ← ite_and, and_comm, Nat.mul_comm]
  · simp [slots_lt, h.not_gt, h.ne']

private lemma leaves_sum (b : (Σ i, Fin (k i)) ≃ Fin m) (q : Fin m → ℕ) :
    (∑ a, ∑ a', if a < a' ∧ slots k (b.symm a') < slots k (b.symm a)
      then q a * q a' else 0) =
    (∑ i, ∑ j, ∑ j', if j < j' then leafCost q (b ⟨i,j⟩) (b ⟨i,j'⟩) else 0) +
    ∑ i, ∑ i', if i < i' then ∑ j, ∑ j', leafCost q (b ⟨i,j⟩) (b ⟨i',j'⟩) else 0 := by
  rw [Finset.sum_comm, ← b.sum_comp, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← b.sum_comp (fun a ↦ if a < _ ∧ _ then _ else (0 : ℕ)), Fintype.sum_sigma,
    Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp only [within_sum, Finset.sum_add_distrib, Fintype.sum_ite_eq]

private lemma group_score (b : (Σ i, Fin (k i)) ≃ Fin m) (p : L → ℕ) :
    score (fun i j ↦ if j < i then p i * p j else 0)
      (blocks fun i ↦ par i :: children b i) =
        crossings b (fun i ↦ p (par i)) (fun a ↦ p (leaf a)) := by
  rw [score_blocks, crossings, parents_sum, leaves_sum]
  simp only [leaf_score]
  conv_rhs => rw [add_left_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  split
  · exact crossing_blocks b p i i' ‹_›
  · simp

variable (F)

private def groupMove (b : (Σ i, Fin (k i)) ≃ Fin m) :
    Move (fork (series (fun i ↦ atom F (par i))) (series (fun a ↦ atom F (leaf a))))
      (series fun i ↦ fork (atom F (par i))
        (series (fun j ↦ atom F (leaf (b ⟨i,j⟩))))) :=
  rearrange
    (flatFork (flatSeries _ (fun _ ↦ flatAtom _)) (flatSeries _ (fun _ ↦ flatAtom _)))
    (flatSeries _ (fun _ ↦ flatFork (flatAtom _) (flatSeries _ (fun _ ↦ flatAtom _))))
    (group_perm b)

private def combine {D : Type*} (Y : Fin r → D) (Z : Fin m → D) (i : L) : D :=
  Sum.elim Y Z (ofLex i)

private def family {D : L → Type} (y : ∀ i, D (par i)) (z : ∀ a, D (leaf a))
    (i : L) : D i :=
  Sum.rec (motive := fun j ↦ D (toLex j)) y z (ofLex i)

private def groupIso (b : (Σ i, Fin (k i)) ≃ Fin m)
    (Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ) (Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ) :
    many Y ⊗ many Z ≅ many (fun i ↦ Y i ⊗ many (fun j ↦ Z (b ⟨i, j⟩))) :=
  (groupMove F b).iso (combine Y Z)

private lemma group_pure (b : (Σ i, Fin (k i)) ≃ Fin m)
    {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ} {Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ}
    (y : ∀ i, Homogeneous (Y i)) (z : ∀ a, Homogeneous (Z a)) :
    map (groupIso F b Y Z).hom (pair (pack y) (pack z)) =
      signed (crossings b (fun i ↦ (y i).deg) (fun a ↦ (z a).deg))
        (pack (fun i ↦ pair (y i) (pack (fun j ↦ z (b ⟨i, j⟩))))) := by
  let x := family (D := fun i ↦ Homogeneous (combine Y Z i)) y z
  have h := (groupMove F b).act (X := combine Y Z) x
  dsimp only [oriented, series, fork, atom] at h
  erw [group_zero (fun i ↦ (x i).deg), signed_zero, group_score b (fun i ↦ (x i).deg)] at h
  exact h

private def groupInputs (b : (Σ i, Fin (k i)) ≃ Fin m) {B : Fin r → Type} {C : Fin m → Type}
    (x : (∀ i, B i) × (∀ a, C a)) (i : Fin r) : B i × (∀ j, C (b ⟨i,j⟩)) :=
  (x.1 i, fun j ↦ x.2 (b ⟨i,j⟩))

private lemma group_square (b : (Σ i, Fin (k i)) ≃ Fin m) (B : Fin r → Type) (C : Fin m → Type) :
    (groupIso F b (fun i ↦ F.obj (B i)) (fun a ↦ F.obj (C a))).hom ≫
      manyMap (fun i ↦ join F (B i) (fun j ↦ C (b ⟨i,j⟩))) ≫
        shuffleFamily F (fun i ↦ B i × (∀ j, C (b ⟨i,j⟩))) =
    ((shuffleFamily F B ⊗ₘ shuffleFamily F C) ≫ μ F _ _) ≫ F.map (↾groupInputs b) := by
  let D := combine B C
  have h := (groupMove F b).square D
  have hc : ⇑((groupMove F b).coord D) = groupInputs b (B := B) (C := C) :=
    funext fun x => (groupMove F b).onFill (family (D := D) x.1 x.2)
  rw [hc] at h
  dsimp only [fork, series, atom] at h
  simp only [manyMap_id, Category.id_comp] at h
  let X := combine (fun i ↦ F.obj (B i)) (fun a ↦ F.obj (C a))
  have hx : X = fun i ↦ F.obj (D i) := by
    funext i
    obtain ⟨i, rfl⟩ := (toLex (α := Fin r ⊕ Fin m)).surjective i
    cases i <;> rfl
  have he : ∀ X Y : L → ChainComplex (ModuleCat.{0} R) ℕ, X = Y →
      HEq ((groupMove F b).iso X).hom ((groupMove F b).iso Y).hom := by
    rintro _ _ rfl
    rfl
  have e : (groupIso F b (fun i ↦ F.obj (B i)) (fun a ↦ F.obj (C a))).hom =
      ((groupMove F b).iso (fun i ↦ F.obj (D i))).hom := eq_of_heq (he _ _ hx)
  rw [e]
  exact h

end

section
variable {D : Type*} [Category* D] [MonoidalCategory D] (G : Type ⥤ D) [G.LaxMonoidal]

private def atPoint {A : Type} (a : A) : 𝟙_ D ⟶ G.obj A :=
  Functor.LaxMonoidal.ε G ≫ G.map (↾fun _ : PUnit ↦ a)

@[reassoc] private lemma prod_left {X : D} {A B : Type} (a : A) (t : X ⟶ G.obj B) :
    (atPoint G a ⊗ₘ t) ≫ μ G A B =
      (λ_ X).hom ≫ t ≫ G.map (↾fun b ↦ (a,b)) := by
  erw [atPoint, ← tensorHom_comp_whiskerRight_assoc, μ_natural_left,
    ε_tensorHom_comp_μ_assoc, leftUnitor_naturality_assoc, ← G.map_comp]
  rfl

@[reassoc] private lemma prod_right {X : D} {A B : Type} (t : X ⟶ G.obj A) (b : B) :
    (t ⊗ₘ atPoint G b) ≫ μ G A B =
      (ρ_ X).hom ≫ t ≫ G.map (↾fun a ↦ (a,b)) := by
  erw [atPoint, ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right,
    tensorHom_ε_comp_μ_assoc, rightUnitor_naturality_assoc, ← G.map_comp]
  rfl

private lemma gather_point {B : Fin r → Type} (b : ∀ i, B i) :
    manyMap (fun i ↦ atPoint G (b i)) ≫ shuffleFamily G B = (collapse D r).hom ≫ atPoint G b := by
  induction r with
  | zero =>
    have h : ⇑(Equiv.equivPUnit (∀ i, B i)).symm = (fun _ : PUnit ↦ b) :=
      funext fun _ => Subsingleton.elim _ _
    erw [shuffleFamily, h]
    rfl
  | succ r ih =>
    let t := fun i : Fin r ↦ b i.succ
    erw [shuffleFamily, manyMap, tensorHom_comp_tensorHom_assoc, Category.comp_id, ih t, prod_left_assoc]
    erw [collapse, Iso.trans_hom, Category.assoc, Category.assoc, atPoint, Category.assoc,
      ← G.map_comp, ← G.map_comp]
    congr 4
    ext u : 3
    exact Fin.cons_self_tail b

private lemma right_join (A : Type) {B : Fin r → Type} (b : ∀ i, B i) :
    (𝟙 (G.obj A) ⊗ₘ manyMap (fun i ↦ atPoint G (b i))) ≫ join G A B =
      (𝟙 _ ⊗ₘ (collapse D r).hom) ≫ (ρ_ _).hom ≫ G.map (↾fun x ↦ (x,b)) := by
  erw [join, tensorHom_comp_tensorHom_assoc, Category.id_comp, gather_point,
    ← tensorHom_comp_whiskerLeft_assoc, ← id_tensorHom (G.obj A) (atPoint G b), prod_right,
    Category.id_comp]

private lemma gather_one (B : Type) :
    shuffleFamily G (fun _ : Fin 1 ↦ B) =
      (ρ_ (G.obj B)).hom ≫ G.map (↾fun x ↦ fun _ : Fin 1 ↦ x) := by
  let b : Fin 0 → B := Fin.elim0
  have h : shuffleFamily G (fun _ : Fin 0 ↦ B) = atPoint G b := by
    have h0 : ⇑(Equiv.equivPUnit (Fin 0 → B)).symm = (fun _ : PUnit ↦ b) :=
      funext fun _ => Subsingleton.elim _ _
    rw [shuffleFamily, h0]; rfl
  erw [shuffleFamily, h, prod_right_assoc, Category.id_comp, ← G.map_comp]
  congr 2
  ext x : 3
  funext i
  have hi : i = 0 := by omega
  subst i
  rfl

private lemma left_join {A : Type} (a : A) (B : Type) :
    (atPoint G a ⊗ₘ 𝟙 _) ≫ join G A (fun _ : Fin 1 ↦ B) =
      (λ_ _).hom ≫ (ρ_ (G.obj B)).hom ≫ G.map (↾fun x ↦ (a, fun _ : Fin 1 ↦ x)) := by
  erw [join, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
    prod_left, gather_one, Category.assoc, ← G.map_comp]
  rfl

private lemma gather_natural {B B' : Fin r → Type} (g : ∀ i, B i → B' i) :
    manyMap (fun i ↦ G.map (↾g i)) ≫ shuffleFamily G B' =
      shuffleFamily G B ≫ G.map (↾fun x i ↦ g i (x i)) := by
  induction r with
  | zero =>
    erw [manyMap, Category.id_comp, shuffleFamily, shuffleFamily, Category.assoc, ← G.map_comp]
    congr 2
    ext x : 3
    exact Subsingleton.elim _ _
  | succ r ih =>
    erw [shuffleFamily, manyMap, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      ih (fun i ↦ g i.succ), shuffleFamily,
      ← Category.id_comp (G.map (↾g 0)), ← tensorHom_comp_tensorHom_assoc,
      μ_natural_assoc, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
    congr 3
    ext x : 3
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rfl

private lemma join_natural {A A' : Type} {B B' : Fin r → Type} (f : A → A')
    (g : ∀ i, B i → B' i) :
    (G.map (↾f) ⊗ₘ manyMap (fun i ↦ G.map (↾g i))) ≫ join G A' B' =
      join G A B ≫ G.map (↾productMap f g) := by
  erw [join, tensorHom_comp_tensorHom_assoc, Category.comp_id, gather_natural,
    ← Category.id_comp (G.map (↾f)), ← tensorHom_comp_tensorHom_assoc, μ_natural,
    join, Category.assoc]
  rfl

private lemma extend_square {X Y : D} {B C : Type} (A : Type) (u : X ⟶ Y)
    (t : X ⟶ G.obj B) (s : Y ⟶ G.obj C) (f : B ⟶ C) (h : u ≫ s = t ≫ G.map f) :
    (𝟙 (G.obj A) ⊗ₘ u) ≫ (𝟙 _ ⊗ₘ s) ≫ μ G A C =
      (𝟙 _ ⊗ₘ t) ≫ μ G A B ≫ G.map (A ◁ f) := by
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, h, ← tensorHom_comp_whiskerLeft_assoc,
    μ_natural_right]

private lemma assoc_square {X Y Z : D} {B C T : Type} (A : Type)
    (a : X ⟶ G.obj B) (b : Y ⟶ G.obj C) (c : Z ⟶ G.obj T)
    (g : X ⊗ Y ⟶ Z) (f : B ⊗ C ⟶ T)
    (h : g ≫ c = ((a ⊗ₘ b) ≫ μ G B C) ≫ G.map f) :
    (((𝟙 _ ⊗ₘ a) ≫ μ G A B) ⊗ₘ 𝟙 Y) ≫ (𝟙 _ ⊗ₘ b) ≫ μ G (A ⊗ B) C ≫
      G.map ((α_ A B C).hom ≫ (A ◁ f)) =
      (α_ (G.obj A) X Y).hom ≫ (𝟙 _ ⊗ₘ g) ≫ (𝟙 _ ⊗ₘ c) ≫ μ G A T := by
  rw [extend_square G A g _ c _ h, ← Category.assoc _ (μ G A (B ⊗ C)),
    ← Category.assoc (α_ _ _ _).hom, collect_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp, G.map_comp, Category.assoc, Category.assoc]

end

section
variable (F) {k : Fin r → ℕ}

private def regroupIso (b : (Σ i, Fin (k i)) ≃ Fin m)
    (X : ChainComplex (ModuleCat.{0} R) ℕ)
    (Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ) (Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ) :
    (X ⊗ many Y) ⊗ many Z ≅ X ⊗ many (fun i ↦ Y i ⊗ many (fun j ↦ Z (b ⟨i, j⟩))) :=
  (α_ X _ _) ≪≫ tensorIso (Iso.refl X) (groupIso F b Y Z)

private theorem regroup_pure (b : (Σ i, Fin (k i)) ≃ Fin m)
    {X : ChainComplex (ModuleCat.{0} R) ℕ}
    {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ} {Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ}
    (x : Homogeneous X) (y : ∀ i, Homogeneous (Y i)) (z : ∀ a, Homogeneous (Z a)) :
    map (regroupIso F b X Y Z).hom (pair (pair x (pack y)) (pack z)) =
      signed (crossings b (fun i ↦ (y i).deg) (fun a ↦ (z a).deg))
        (pair x (pack (fun i ↦ pair (y i) (pack (fun j ↦ z (b ⟨i, j⟩)))))) := by
  rw [regroupIso, Iso.trans_hom, tensorIso_hom, map_comp, map_assoc, map_tensor, group_pure]
  have hs {T : ChainComplex (ModuleCat.{0} R) ℕ} (a : ℕ) (w : Homogeneous T) :
      pair x (signed a w) = signed a (pair x w) := by
    simpa only [zero_add, signed_zero] using (pair_sign 0 a x w).symm
  exact hs _ _

private lemma join_symmetry (A : Type) (B : Fin r → Type) (ρ : Equiv.Perm (Fin r)) :
    (𝟙 _ ⊗ₘ (permute F ρ (fun i ↦ F.obj (B i))).hom) ≫ join F A (fun i ↦ B (ρ i)) =
      join F A B ≫ F.map (↾fun x ↦ (x.1, fun i ↦ x.2 (ρ i))) := by
  rw [join, join, Category.assoc]
  exact extend_square F A _ _ _ _ (permute_square F ρ B)

private lemma join_assoc (b : (Σ i, Fin (k i)) ≃ Fin m)
    (A : Type) (B : Fin r → Type) (C : Fin m → Type) :
    (join F A B ⊗ₘ 𝟙 _) ≫ join F (A × (∀ i, B i)) C ≫ F.map (↾groupProduct b) =
      (regroupIso F b (F.obj A) (fun i ↦ F.obj (B i)) (fun a ↦ F.obj (C a))).hom ≫
        (𝟙 _ ⊗ₘ manyMap (fun i ↦ join F (B i) (fun j ↦ C (b ⟨i, j⟩)))) ≫
          join F A (fun i ↦ B i × (∀ j, C (b ⟨i, j⟩))) := by
  let g := (groupIso F b (fun i ↦ F.obj (B i)) (fun a ↦ F.obj (C a))).hom
  let t := manyMap (fun i ↦ join F (B i) (fun j ↦ C (b ⟨i,j⟩)))
  have h := assoc_square F A (shuffleFamily F B) (shuffleFamily F C)
    (shuffleFamily F (fun i ↦ B i × (∀ j, C (b ⟨i,j⟩)))) (g ≫ t) (↾groupInputs b)
    ((Category.assoc _ _ _).trans (group_square F b B C))
  rw [regroupIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]
  unfold join
  rw [Category.assoc (𝟙 _ ⊗ₘ shuffleFamily F C)]
  exact h

end

/-- Pass from a binary lax symmetric structure on normalized translation
chains to all the ordered tensor products needed for operadic substitution.
The condition on the unit fixes the map from coefficients at each vertex. -/
def finiteShuffle (S : Type) [CommRing S] [(translationChains S).LaxBraided]
    (h : ∀ (A : Type) (a : A), Functor.LaxMonoidal.ε (translationChains S) ≫
      (translationChains S).map (↾fun _ : PUnit ↦ a) = includeVertex S a) :
    LaxSymmetricShuffle S where
  reindex := permute (translationChains S)
  reindex_pure := permute_pure (translationChains S)
  regroup := regroupIso (translationChains S)
  regroup_pure := regroup_pure (translationChains S)
  μ := join (translationChains S)
  naturality f g := join_natural (translationChains S) f g
  left_unit {A B} a := by
    have ht := left_join (translationChains S) a B
    erw [atPoint, h A a] at ht
    exact ht
  right_unit {r} A {B} b := by
    have ht := right_join (translationChains S) A b
    simp only [atPoint, h] at ht
    exact ht
  symmetry := join_symmetry (translationChains S)
  associativity := join_assoc (translationChains S)

/-- Compute the finite shuffle by folding the family, then shuffling
the distinguished input with the resulting tuple. -/
theorem finiteShuffle_μ (S : Type) [CommRing S] [(translationChains S).LaxBraided]
    (h : ∀ (A : Type) (a : A), Functor.LaxMonoidal.ε (translationChains S) ≫
      (translationChains S).map (↾fun _ : PUnit ↦ a) = includeVertex S a)
    (A : Type) (B : Fin r → Type) :
    (finiteShuffle S h).μ A B =
      (𝟙 _ ⊗ₘ shuffleFamily (translationChains S) B) ≫ μ (translationChains S) A _ := by rfl

end Masullo.Complete.EInfinity
