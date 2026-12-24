module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Operations

/-!
# Tensor actions and multilinear operations

Generalization of the coordinate and Leibniz arguments in
`RealizationBEAlgebra_Operations` and `RealizationBEAlgebra_Differential`.
They apply to arbitrary cochains and arbitrary chain maps out of the
tensor powers. No simplicial realization hypothesis is needed.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex BarrattEccles InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

/-- An arity-indexed family of maps of complexes, before imposing the
unit, equivariance and substitution laws. -/
structure BEChainAction (R : CommRingCat.{0}) where
  X : CochainComplex (ModuleCat.{0} R) ℤ
  action (r : ℕ) : beCochains R r ⊗ many (fun _ : Fin r ↦ X) ⟶ X

namespace BEChainAction
open RealizationBE (elem parameter)
variable {R : CommRingCat.{0}} {r : ℕ}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "H" n:max => Homogeneous (DGOperad.obj (EInfinity.BE R) n)
local notation "El" X:max => Element (R := R) X
local notation "Pow" X:max i:max => many (fun _ : Fin i ↦ X)
local notation "dn" => ComplexShape.embeddingDownNat

section
variable {U W Z : ModuleCat.{0} R} {M : Fin r → ModuleCat.{0} R}

private def prependTensor (h : (U ⊗ W) ⟶ Z) (g : (Π i, M i) →ₘₗ[R] W) :
    U →ₗ[R] ((Π i, M i) →ₘₗ[R] Z) where
  toFun x := (h.hom.comp (TensorProduct.mk R U W x)).compMultilinearMap g
  map_add' x y := by
    ext z
    exact (congrArg h.hom (TensorProduct.add_tmul x y (g z))).trans (map_add h.hom _ _)
  map_smul' c x := by
    ext z
    exact (congrArg h.hom (TensorProduct.smul_tmul' c x (g z)).symm).trans (map_smul h.hom _ _)

private lemma exists_pack (X : Ch) (p : Fin r → ℤ) :
    ∃ f : (Π i, X.X (p i)) →ₘₗ[R] (Pow X r).X (∑ i, p i),
      ∀ x, Element.pack (fun i ↦ (⟨p i,x i⟩ : El X)) = ⟨_, f x⟩ := by
  induction r with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ (Element.one R).val, fun _ ↦ rfl⟩
  | succ r ih =>
    obtain ⟨f,hf⟩ := ih (fun i ↦ p i.succ)
    let h := ιTensorObj X (Pow X r) (p 0) (∑ i : Fin r, p i.succ) _ (Fin.sum_univ_succ p).symm
    refine ⟨LinearMap.uncurryLeft (M := fun i ↦ ↥(X.X (p i)))
      (prependTensor (M := fun i : Fin r ↦ X.X (p i.succ)) h f), fun x ↦ ?_⟩
    erw [Element.pack, hf]
    exact Element.pair_eq _ _ (Fin.sum_univ_succ p).symm

end

variable (A : BEChainAction R)
local notation "X" => BEChainAction.X A

/-- Evaluate on a pure homogeneous tensor. -/
@[expose] def eval (a : H r) (x : Fin r → El X) : El X :=
  ((parameter a).pair (Element.pack x)).map (A.action r)

section
private theorem exists_act (p : Fin r → ℤ) (n : ℕ) :
    ∃ f : ((EInfinity.BE R).obj r).X n →ₗ[R]
        ((Π i, (X).X (p i)) →ₘₗ[R] (X).X ((∑ i, p i) - n)),
      ∀ a x, eval A (r := r) ⟨n,a⟩ (fun i ↦ ⟨p i,x i⟩) = ⟨_, f a x⟩ := by
  obtain ⟨g,hg⟩ := exists_pack X p
  let e : -↑n + (∑ i, p i) = (∑ i, p i) - n := by omega
  let h := ιTensorObj (beCochains R r) (Pow X r) _ _ _ e ≫ (A.action r).f _
  refine ⟨(prependTensor (M := fun i ↦ (X).X (p i)) h g).comp
    (((EInfinity.BE R).obj r).extendXIso dn (ComplexShape.embeddingDownNat_f n)).inv.hom,
    fun a x ↦ ?_⟩
  rw [eval, hg, Element.pair_eq _ _ e]
  rfl

def mlAction {n : ℕ} (p : Fin r → ℤ) :
    ((EInfinity.BE R).obj r).X n →ₗ[R] ((Π i, (X).X (p i)) →ₘₗ[R] (X).X ((∑ i, p i) - n)) :=
  (exists_act A p n).choose

private def binaryMap {M : Fin 2 → ModuleCat.{0} R} {N : ModuleCat.{0} R}
    (g : (Π i, M i) →ₘₗ[R] N) : M 0 →ₗ[R] M 1 →ₗ[R] N :=
  LinearMap.mk₂ R (fun x y ↦ (g.curryLeft x).curryLeft y (fun i ↦ Fin.elim0 i))
    (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)
    (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)

def binary (p q : ℤ) : (X).X p →ₗ[R] (X).X q →ₗ[R] (X).X (p+q) :=
  let e : (∑ i, ![p,q] i) - ((0 : ℕ) : ℤ) = p+q := by simp [Fin.sum_univ_two]
  binaryMap (M := fun i ↦ (X).X (![p,q] i)) (N := (X).X (p+q))
    (((X).XIsoOfEq e).hom.hom.compMultilinearMap
      (mlAction A ![p,q] (BEOperations.identityVertex R 2).val))

def nullary : (X).X 0 :=
  let e : (∑ _ : Fin 0, (0 : ℤ)) - ((0 : ℕ) : ℤ) = 0 := by simp
  ((X).XIsoOfEq e).hom (mlAction A (fun _ : Fin 0 ↦ 0) (BEOperations.identityVertex R 0).val
    (fun i ↦ Fin.elim0 i))

end

/-- Operation coordinates with unit and product read off at the identity vertices. -/
@[expose] def ops : BEOperations R where
  «X» := X
  act p := mlAction A p
  mul := binary A
  one := nullary A

/-- The multilinear operation is the evaluation of the tensor action. -/
theorem run (a : H r) (x : Fin r → (Σ i : ℤ, ↥((X).X i))) :
    elem (K := X) ((ops A).run a x) = eval A a (fun i ↦ elem (K := X) (x i)) :=
  ((exists_act A (fun i ↦ (x i).1) a.deg).choose_spec a.val (fun i ↦ (x i).2)).symm

section
private theorem cast_mk {K : Ch} {i j : ℤ} (e : i = j) (x : K.X i) :
    (⟨i,x⟩ : Σ n : ℤ, ↥(K.X n)) = ⟨j,(K.XIsoOfEq e).hom x⟩ := by
  subst j
  rfl
end

theorem binary_run (p q : ℤ) (x : (X).X p) (y : (X).X q) :
    (ops A).run (BEOperations.identityVertex R 2) ![⟨p,x⟩,⟨q,y⟩] =
      ⟨p+q,(ops A).mul p q x y⟩ := by
  let z : ∀ i, (X).X (![p,q] i) := Fin.cons x (Fin.cons y (fun i ↦ Fin.elim0 i))
  have hz : (![⟨p,x⟩,⟨q,y⟩] : Fin 2 → (Σ i : ℤ, ↥((X).X i))) = fun i ↦ ⟨![p,q] i, z i⟩ := by
    funext i
    fin_cases i <;> rfl
  erw [hz]
  exact cast_mk (K := X) (show (∑ i, ![p,q] i) - ((0 : ℕ) : ℤ) = p+q by simp [Fin.sum_univ_two])
    (mlAction A ![p,q] (BEOperations.identityVertex R 2).val z)

theorem nullary_run :
    (ops A).run (BEOperations.identityVertex R 0) Fin.elim0 = ⟨0,(ops A).one⟩ := by
  have he : (Fin.elim0 : Fin 0 → (Σ i : ℤ, ↥((X).X i))) =
      fun i ↦ (⟨0,Fin.elim0 i⟩ : Σ j : ℤ, ↥((X).X j)) := funext fun i ↦ Fin.elim0 i
  erw [he]
  exact cast_mk (K := X) (show (∑ _ : Fin 0, (0 : ℤ)) - ((0 : ℕ) : ℤ) = 0 by simp)
    (mlAction A (fun _ : Fin 0 ↦ 0) (BEOperations.identityVertex R 0).val (fun i ↦ Fin.elim0 i))

open Element

section
variable {U W : CochainComplex (ModuleCat.{0} R) ℤ}

private def diff (x : El U) : El U := ⟨x.deg+1,U.d _ _ x.val⟩

private def step (d : ∀ q, U.X q ⟶ U.X (q+1)) (x : El U) : El U :=
  ⟨x.deg+1,d _ x.val⟩

private lemma step_first (x : El U) (y : El W) :
    step (firstD U W) (x.pair y) = (diff x).pair y := by
  rw [pair_eq (diff x) y (show (diff x).deg+y.deg = x.deg+y.deg+1 by unfold diff; dsimp; omega)]
  exact congrArg (Element.mk _) (ConcreteCategory.congr_hom (ι_firstD U W _ _ _ rfl)
    (x.val ⊗ₜ[R] y.val))

private lemma step_later (d : ∀ q, W.X q ⟶ W.X (q+1)) (x : El U) (y : El W) :
    step (laterD U W d) (x.pair y) = (x.pair (step d y)).sign x.deg.negOnePow := by
  rw [pair_eq x (step d y) (show x.deg+(step d y).deg = x.deg+y.deg+1 by
    unfold step; dsimp; omega)]
  exact congrArg (Element.mk _) (ConcreteCategory.congr_hom (ι_laterD U W d _ _ _ rfl)
    (x.val ⊗ₜ[R] y.val))

private lemma step_pack (x : Fin r → El U) (i : Fin r) :
    step (inputD (fun _ : Fin r ↦ U) i) (Element.pack x) =
      (Element.pack (Function.update x i (diff (x i)))).sign
        (∑ j, if j < i then (x j).deg else 0).negOnePow := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      have he : (fun j : Fin r ↦ Function.update x 0 (diff (x 0)) j.succ) =
          fun j ↦ x j.succ := by funext j; simp
      simp only [Fin.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Int.negOnePow_zero,
        Element.pack, Function.update_self, he]
      erw [Element.sign_one]
      exact step_first (x 0) (Element.pack (fun j : Fin r ↦ x j.succ))
    | succ i =>
      let y := fun j : Fin r ↦ x j.succ
      have he : (fun j : Fin r ↦ Function.update x i.succ (diff (x i.succ)) j.succ) =
          Function.update y i (diff (y i)) := by
        funext j
        by_cases h : j = i
        · subst j; simp [y]
        · simp [Function.update_of_ne, h, y]
      rw [Fin.sum_univ_succ]
      simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff, Int.negOnePow_add,
        Element.pack, Function.update_of_ne (Fin.succ_ne_zero i).symm, he]
      change step (laterD U (Pow U r) (inputD (fun _ : Fin r ↦ U) i))
        ((x 0).pair (Element.pack y)) = _
      rw [step_later, ih y, pair_sign, sign_sign, mul_comm]
      rfl

private def value (n : ℤ) (x : El U) : U.X n :=
  if h : x.deg = n then (U.XIsoOfEq h).hom x.val else 0

private lemma value_mk (n : ℤ) (x : U.X n) : value n (Element.mk («X» := U) n x) = x := by
  rw [value, dite_eq_left rfl]
  rfl

private lemma value_sign (n : ℤ) (x : El U) (s : ℤˣ) :
    value n (x.sign s) = s • value n x := by
  unfold value Element.sign
  dsimp only
  split
  · exact map_zsmul (U.XIsoOfEq _).hom.hom _ _
  · exact (smul_zero _).symm

end

local notation "P" => beCochains R r
local notation "Y" => Pow X r
local notation "dg" => BEChainAction.action A r
local notation "D" => inputD (fun _ : Fin r ↦ X)

open MonoidalPreadditive
section
local notation "Family" => (fun _ : Fin r ↦ X)
private theorem dgAction_leibniz (p q n : ℤ) (e : p+q = n) :
    ιTensorObj P Y p q n e ≫ (A.action r).f n ≫ (X).d n (n+1) =
      ((P).d p (p+1) ▷ (Y).X q) ≫ ιTensorObj P Y (p+1) q (n+1) (by omega) ≫
        (A.action r).f (n+1) +
      p.negOnePow • (((P).X p ◁ (Y).d q (q+1)) ≫ ιTensorObj P Y p (q+1) (n+1) (by omega) ≫
        (A.action r).f (n+1)) := by
  rw [Hom.comm, ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  rfl
private theorem dgAction_leibniz_all (p q n : ℤ) (e : p+q = n) :
    ιTensorObj P Y p q n e ≫ (A.action r).f n ≫ (X).d n (n+1) =
      ((P).d p (p+1) ▷ (Y).X q) ≫ ιTensorObj P Y (p+1) q (n+1) (by omega) ≫
        (A.action r).f (n+1) +
      ∑ i, p.negOnePow • (((P).X p ◁ inputD Family i q) ≫
        ιTensorObj P Y p (q+1) (n+1) (by omega) ≫ (A.action r).f (n+1)) := by
  rw [dgAction_leibniz, many_d, whiskerLeft_sum, Preadditive.sum_comp, Finset.smul_sum]

private lemma val_pair (x : El P) (y : El Y) {n : ℤ} (e : x.deg+y.deg = n) :
    value n ((x.pair y).map dg) =
      (dg).f n (ιTensorObj P Y _ _ _ e (x.val ⊗ₜ[R] y.val)) := by
  rw [pair_eq x y e, Element.map, value_mk]

private lemma chain_rule (x : El P) (y : El Y) :
    let n := x.deg+y.deg+1
    value n (diff ((x.pair y).map dg)) =
      value n (((diff x).pair y).map dg) +
        ∑ i, x.deg.negOnePow • value n ((x.pair (step (D i) y)).map dg) := by
  dsimp only
  rw [val_pair A _ _ (show (diff x).deg+y.deg = x.deg+y.deg+1 by
    change x.deg+1+y.deg = _; omega)]
  have h := congrArg (fun g ↦ ModuleCat.Hom.hom g (x.val ⊗ₜ[R] y.val))
    (dgAction_leibniz_all A (r := r) x.deg y.deg _ rfl)
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at h
  unfold diff
  erw [value_mk]
  refine h.trans ?_
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [val_pair A _ _ (show x.deg+(step (D i) y).deg = x.deg+y.deg+1 by
    change x.deg+(y.deg+1) = _; omega)]
  rfl

private lemma first_factor (a : H r) (y : El Y) (n : ℤ) :
    value n (((diff (parameter a)).pair y).map dg) =
      if a.deg = 0 then 0 else
        value n (((parameter (r := r) (R := R)
          ⟨a.deg-1, ((EInfinity.BE R).obj r).d _ _ a.val⟩).pair y).map dg) := by
  rcases a with ⟨d,v⟩
  let B := (EInfinity.BE R).obj r
  cases d with
  | zero =>
    have hz : (P).d 0 1 = 0 :=
      extend_d_from_eq_zero B dn _ _ 0 (ComplexShape.embeddingDownNat_f 0) (by simp)
    have h : (diff (parameter (R := R) (r := r) ⟨0,v⟩)).val = 0 :=
      by change (P).d 0 1 _ = _; rw [hz]; rfl
    rw [ite_eq_left rfl]
    unfold value Element.map Element.pair
    dsimp only
    rw [h, TensorProduct.zero_tmul, map_zero, map_zero]
    split <;> simp
  | succ d =>
    have hd : (diff (parameter (R := R) (r := r) ⟨d+1,v⟩)) =
        parameter (R := R) (r := r) ⟨d, B.d (d+1) d v⟩ := by
      let i := -((d+1 : ℕ) : ℤ)
      have e : i+1 = -(d : ℤ) := by unfold i; omega
      have h (j : ℤ) (hj : i+1 = j) :
          diff (parameter (R := R) (r := r) ⟨d+1,v⟩) =
            ⟨j,(P).d i j (((B.extendXIso dn (ComplexShape.embeddingDownNat_f (d+1))).inv) v)⟩ :=
        by subst j; rfl
      rw [h _ e]
      apply congrArg (Element.mk _)
      have he := extend_d_eq B dn (ComplexShape.embeddingDownNat_f (d+1))
        (ComplexShape.embeddingDownNat_f d)
      erw [he, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
      rfl
    rw [hd, ite_eq_right (Nat.succ_ne_zero d)]
    rfl

/-- The total Leibniz formula in the indexed coordinates of the algebra laws. -/
theorem differential (a : H r) (x : Fin r → (Σ i : ℤ, ↥((X).X i))) :
    let y := (ops A).run a x
    (X).d y.1 (y.1+1) y.2 = (ops A).firstTerm (y.1+1) a x +
      ∑ i, (ops A).inputTerm (y.1+1) a x i := by
  let z := fun i ↦ elem (K := X) (x i)
  let y := (ops A).run a x
  have hr (b : H r) (w : Fin r → (Σ i : ℤ, ↥((X).X i))) :
      elem (K := X) ((ops A).run b w) =
        ((parameter b).pair (Element.pack (fun i ↦ elem (K := X) (w i)))).map dg :=
    run A b w
  have h := chain_rule A (parameter a) (Element.pack z)
  have he := hr a x
  change elem (K := X) y = ((parameter a).pair (Element.pack z)).map dg at he
  have hn : (parameter a).deg + (Element.pack z).deg = y.1 := congrArg Element.deg he.symm
  dsimp only at h
  rw [← he, hn, first_factor, ← hr _ x] at h
  have hv : value (y.1+1) (diff (elem (K := X) y)) = (X).d y.1 (y.1+1) y.2 :=
    value_mk (U := X) _ _
  rw [hv] at h
  dsimp only
  refine h.trans ?_
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  let w := Function.update x i (⟨(x i).1+1,(X).d _ _ (x i).2⟩ : Σ j : ℤ, ↥((X).X j))
  have hw : Function.update z i (diff (z i)) = fun j ↦ elem (K := X) (w j) := by
    funext j
    by_cases hj : j = i
    · subst j; simp only [w, Function.update_self]; rfl
    · simp only [w, Function.update_of_ne hj]; rfl
  erw [step_pack, hw, pair_sign, map_sign, value_sign, ← hr a w, smul_smul,
    mul_comm]
  unfold BEOperations.inputTerm
  dsimp only
  rw [Int.negOnePow_sub]
  simp only [RealizationBE.parameter, Int.negOnePow_neg]
  rfl
end

end BEChainAction
end Masullo.Complete.EInfinity
