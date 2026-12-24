module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.List.FinRange

/-!
# Finite external products with labelled indexing sets

We track the maps of finite indexing sets through each application of
associativity, graded interchange and the unit laws. The labels record
the intended final positions, independently of parentheses.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}
  {I J K : FintypeCat.{0}}

/-- A homogeneous coefficient with its internal cochain degree. -/
structure Coeff (A : ChainAlgebra R) (I : FintypeCat.{0}) where
  deg : ℤ
  val : (A.level I).X deg

namespace Coeff

@[expose] def rename (u : I ↪ J) (x : Coeff A I) : Coeff A J :=
  ⟨x.deg, (A.rename u).f x.deg x.val⟩

@[expose] def map (f : A ⟶ B) (x : Coeff A I) : Coeff B I :=
  ⟨x.deg, (f.app I).f x.deg x.val⟩

@[expose] def sign (z : ℤˣ) (x : Coeff A I) : Coeff A I := ⟨x.deg, (z:ℤ) • x.val⟩

@[expose] def mul (x : Coeff A I) (y : Coeff A J) : Coeff A (FintypeCat.of (Sum I J)) :=
  ⟨x.deg+y.deg, A.mul I J x.deg y.deg x.val y.val⟩

theorem rename_id (x : Coeff A I) : x.rename (Function.Embedding.refl I) = x := by
  rw [rename, A.rename_id]; rfl

theorem rename_comp (x : Coeff A I) (u : I ↪ J) (v : J ↪ K) :
    x.rename (u.trans v) = (x.rename u).rename v := by
  rw [rename, A.rename_comp]; rfl

theorem rename_sign (x : Coeff A I) (z : ℤˣ) (u : I ↪ J) :
    (x.sign z).rename u = (x.rename u).sign z := by
  unfold sign rename
  simp only [map_zsmul]

theorem sign_one (x : Coeff A I) : x.sign 1 = x := by
  simp only [sign, Units.val_one, one_smul]

theorem sign_mul (x : Coeff A I) (z t : ℤˣ) : (x.sign t).sign z = x.sign (z*t) := by
  unfold sign
  congr 1
  erw [Units.val_mul, mul_smul]

theorem mul_sign (x : Coeff A I) (y : Coeff A J) (z t : ℤˣ) :
    (x.sign z).mul (y.sign t) = (x.mul y).sign (z*t) := by
  unfold mul sign
  congr 1
  erw [Units.val_mul, mul_smul, map_zsmul (A.mul I J x.deg y.deg), LinearMap.smul_apply, map_zsmul]

theorem rename_mul {L : FintypeCat.{0}} (x : Coeff A I) (y : Coeff A J)
    (u : I ↪ K) (v : J ↪ L) :
    (x.mul y).rename (J := FintypeCat.of (Sum K L)) (u.sumMap v) =
      (x.rename u).mul (y.rename v) :=
  congrArg (Coeff.mk (A := A) (I := FintypeCat.of (Sum K L)) _)
    (A.laws.natural u v _ _ x.val y.val)

theorem map_rename (f : A ⟶ B) (x : Coeff A I) (u : I ↪ J) :
    (x.rename u).map f = (x.map f).rename u :=
  congrArg (Coeff.mk (A := B) (I := J) x.deg)
    (ConcreteCategory.congr_hom (congrArg (fun v ↦ Hom.f v x.deg) (f.natural u)) x.val)

theorem ext {x y : Coeff A I} (h : x.deg = y.deg) (v : HEq x.val y.val) : x = y := by
  cases x; cases y
  cases h
  cases v
  rfl

end Coeff

variable {U V D : Type}

/-- A coefficient with a proposed position for every element of its index. -/
structure Labelled (A : ChainAlgebra R) (U : Type) where
  idx : FintypeCat.{0}
  label : idx → U
  x : Coeff A idx

namespace Labelled

@[expose] def one (A : ChainAlgebra R) (U : Type) : Labelled A U :=
  ⟨FintypeCat.of (Fin 0), Fin.elim0, ⟨0,A.unit⟩⟩

@[expose] def mul (P Q : Labelled A U) : Labelled A U :=
  ⟨FintypeCat.of (Sum P.idx Q.idx), Sum.elim P.label Q.label, P.x.mul Q.x⟩

@[expose] def relabel (g : U → V) (P : Labelled A U) : Labelled A V :=
  ⟨P.idx, g ∘ P.label, P.x⟩

@[expose] def map (f : A ⟶ B) (P : Labelled A U) : Labelled B U :=
  ⟨P.idx,P.label,P.x.map f⟩

/-- Place a product in its destination by the specified injection. -/
@[expose] def place (P : Labelled A I) (h : Function.Injective P.label) : Coeff A I :=
  P.x.rename ⟨P.label,h⟩

/-- The witnesses keep the actual injection, including for noninvertible
coefficient transports. -/
@[expose] def Rel (z : ℤˣ) (P Q : Labelled A U) : Prop :=
  ∃ e : P.idx ↪ Q.idx, (∀ i, Q.label (e i) = P.label i) ∧
    P.x.rename e = Q.x.sign z

variable {P Q S P' Q' : Labelled A U} {z t : ℤˣ}

theorem Rel.refl (P : Labelled A U) : Rel 1 P P :=
  ⟨Function.Embedding.refl _, fun _ ↦ rfl, P.x.rename_id.trans P.x.sign_one.symm⟩

theorem Rel.trans (h : Rel z P Q) (g : Rel t Q S) : Rel (z*t) P S := by
  obtain ⟨u,hu,hx⟩ := h
  obtain ⟨v,hv,hy⟩ := g
  refine ⟨u.trans v, fun i ↦ (hv (u i)).trans (hu i), ?_⟩
  rw [Coeff.rename_comp, hx, Coeff.rename_sign, hy, Coeff.sign_mul]

theorem Rel.mul (h : Rel z P P') (g : Rel t Q Q') :
    Rel (z*t) (P.mul Q) (P'.mul Q') := by
  obtain ⟨u,hu,hx⟩ := h
  obtain ⟨v,hv,hy⟩ := g
  refine ⟨u.sumMap v, ?_, ?_⟩
  · rintro (i|j)
    · exact hu i
    · exact hv j
  · exact (Coeff.rename_mul P.x Q.x u v).trans (by rw [hx, hy, Coeff.mul_sign]; rfl)

theorem Rel.mul_one (h : Rel 1 P P') (g : Rel 1 Q Q') :
    Rel 1 (P.mul Q) (P'.mul Q') := by simpa only [one_mul] using h.mul g

theorem Rel.trans_one (h : Rel 1 P Q) (g : Rel 1 Q S) :
    Rel 1 P S := by simpa only [one_mul] using h.trans g

theorem Rel.place {P Q : Labelled A I} (h : Rel z P Q)
    (hp : Function.Injective P.label) (hq : Function.Injective Q.label) :
    P.place hp = (Q.place hq).sign z := by
  obtain ⟨u,hu,hx⟩ := h
  have he : (⟨P.label,hp⟩ : P.idx ↪ I) = u.trans ⟨Q.label,hq⟩ :=
    Function.Embedding.ext (fun i ↦ (hu i).symm)
  unfold Labelled.place
  rw [he, Coeff.rename_comp, hx, Coeff.rename_sign]

theorem Rel.assoc (P Q S : Labelled A U) :
    Rel 1 ((P.mul Q).mul S) (P.mul (Q.mul S)) := by
  refine ⟨(Equiv.sumAssoc P.idx Q.idx S.idx).toEmbedding, ?_, ?_⟩
  · rintro ((i|j)|k) <;> rfl
  · rw [Coeff.sign_one]
    exact Coeff.ext (add_assoc _ _ _) (A.laws.assoc _ _ _ _ _ _ P.x.val Q.x.val S.x.val)

theorem Rel.left (P : Labelled A U) : Rel 1 ((one A U).mul P) P := by
  refine ⟨(Equiv.emptySum (Fin 0) P.idx).toEmbedding, ?_, ?_⟩
  · rintro (i|j)
    · exact Fin.elim0 i
    · rfl
  · rw [Coeff.sign_one]
    exact Coeff.ext (zero_add _) (A.laws.left_unit _ _ P.x.val)

theorem Rel.right (P : Labelled A U) : Rel 1 (P.mul (one A U)) P := by
  refine ⟨(Equiv.sumEmpty P.idx (Fin 0)).toEmbedding, ?_, ?_⟩
  · rintro (i|j)
    · rfl
    · exact Fin.elim0 j
  · rw [Coeff.sign_one]
    exact Coeff.ext (add_zero _) (A.laws.right_unit _ _ P.x.val)

theorem Rel.swap (P Q : Labelled A U) :
    Rel (P.x.deg * Q.x.deg).negOnePow (P.mul Q) (Q.mul P) := by
  refine ⟨(Equiv.sumComm P.idx Q.idx).toEmbedding, ?_, ?_⟩
  · rintro (i|j) <;> rfl
  · apply Coeff.ext (add_comm P.x.deg Q.x.deg)
    have e (d : ℤ) : (d.negOnePow : ℤ) = if Even d then 1 else -1 := by
      split
      · next h => rw [Int.negOnePow_even _ h]; rfl
      · next h => rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]; rfl
    unfold Coeff.sign
    rw [e]
    exact A.laws.comm _ _ _ _ P.x.val Q.x.val

theorem Rel.unassoc (P Q S : Labelled A U) :
    Rel 1 (P.mul (Q.mul S)) ((P.mul Q).mul S) := by
  let e : ((P.mul Q).mul S).idx ≃ (P.mul (Q.mul S)).idx := Equiv.sumAssoc P.idx Q.idx S.idx
  have h : ((P.mul Q).mul S).x.rename e.toEmbedding = (P.mul (Q.mul S)).x :=
    Coeff.ext (add_assoc _ _ _) (A.laws.assoc _ _ _ _ _ _ P.x.val Q.x.val S.x.val)
  refine ⟨e.symm.toEmbedding, ?_, ?_⟩
  · rintro (i|j|k) <;> rfl
  · rw [Coeff.sign_one, ← h, ← Coeff.rename_comp,
      show e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ from
        Function.Embedding.ext (fun i ↦ e.symm_apply_apply i), Coeff.rename_id]

theorem Rel.swapFront (P Q S : Labelled A U) :
    Rel (P.x.deg * Q.x.deg).negOnePow (P.mul (Q.mul S)) (Q.mul (P.mul S)) := by
  simpa only [one_mul, _root_.mul_one] using ((Rel.unassoc P Q S).trans
    ((Rel.swap P Q).mul (Rel.refl S))).trans (Rel.assoc Q P S)

variable (x : D → Labelled A U)

/-- Right-associated external product. The empty list contributes the
unit at the empty index. -/
@[expose] def fold : List D → Labelled A U
  | [] => one A U
  | i :: l => (x i).mul (fold l)

theorem fold_deg (l : List D) :
    (fold x l).x.deg = (l.map fun i ↦ (x i).x.deg).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (x i).x.deg + (fold x l).x.deg = _
    rw [ih, List.map_cons, List.sum_cons]

theorem fold_map {E : Type} (g : E → D) (l : List E) :
    fold x (l.map g) = fold (fun i ↦ x (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, fold, fold, ih]

theorem fold_relabel (g : U → V) (l : List D) :
    (fold x l).relabel g = fold (fun i ↦ (x i).relabel g) l := by
  induction l with
  | nil =>
    unfold fold relabel one
    congr 1
    funext i
    exact Fin.elim0 i
  | cons i l ih =>
    rw [fold, fold, ← ih]
    unfold mul relabel
    congr 1
    funext j
    cases j <;> rfl

theorem fold_natural (f : A ⟶ B) (l : List D) :
    (fold x l).map f = fold (fun i ↦ (x i).map f) l := by
  induction l with
  | nil =>
    simp only [fold, Labelled.map, one, Coeff.map]
    congr 2
    exact f.unit
  | cons i l ih =>
    rw [fold, fold, ← ih]
    simp only [Labelled.map, mul, Coeff.map, Coeff.mul]
    congr 2
    exact f.mul _ _ _ _ _ _

theorem fold_append (l k : List D) :
    Rel 1 (fold x (l ++ k)) ((fold x l).mul (fold x k)) := by
  induction l with
  | nil =>
    let P := fold x k
    let e : ((one A U).mul P).idx ≃ P.idx := Equiv.emptySum (Fin 0) P.idx
    have h : ((one A U).mul P).x.rename e.toEmbedding = P.x :=
      Coeff.ext (zero_add _) (A.laws.left_unit _ _ P.x.val)
    refine ⟨e.symm.toEmbedding, fun _ ↦ rfl, ?_⟩
    change P.x.rename e.symm.toEmbedding = _
    rw [Coeff.sign_one, ← h, ← Coeff.rename_comp,
      show e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ from
        Function.Embedding.ext (fun i ↦ e.symm_apply_apply i), Coeff.rename_id]
    rfl
  | cons i l ih =>
    rw [List.cons_append, fold, fold]
    exact ((Rel.refl _).mul_one ih).trans_one (Rel.unassoc _ _ _)

theorem fold_blocks (y : V → Labelled A U) (g : V → List D)
    (h : ∀ i, Rel 1 (fold x (g i)) (y i)) (l : List V) :
    Rel 1 (fold x (l.flatMap g)) (fold y l) := by
  induction l with
  | nil => exact Rel.refl _
  | cons i l ih =>
    rw [List.flatMap_cons, fold]
    exact (fold_append _ _ _).trans_one ((h i).mul_one ih)

theorem fold_congr (y : D → Labelled A U) (h : ∀ i, Rel 1 (x i) (y i)) (l : List D) :
    Rel 1 (fold x l) (fold y l) := by
  induction l with
  | nil => exact Rel.refl _
  | cons i l ih => exact (h i).mul_one ih

section

private theorem appears (l : List D) (a : (fold x l).idx) :
    ∃ i ∈ l, ∃ b, (fold x l).label a = (x i).label b := by
  induction l with
  | nil => exact Fin.elim0 a
  | cons i l ih =>
    cases a with
    | inl a => exact ⟨i,List.mem_cons_self,a,rfl⟩
    | inr a =>
      obtain ⟨j,h,b,e⟩ := ih a
      exact ⟨j,List.mem_cons_of_mem i h,b,e⟩

end

theorem fold_injective (h : Function.Injective
    (fun a : Σ i, (x i).idx ↦ (x a.1).label a.2)) (l : List D) (hl : l.Nodup) :
    Function.Injective (fold x l).label := by
  induction l with
  | nil => intro a; exact Fin.elim0 a
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have ne (a : (x i).idx) (b : (fold x l).idx) :
        (x i).label a ≠ (fold x l).label b := by
      obtain ⟨j,hj,c,hc⟩ := appears x l b
      intro he
      have hij : i = j := congrArg Sigma.fst (h (a₁ := ⟨i,a⟩) (a₂ := ⟨j,c⟩) (he.trans hc))
      exact hl.1 (hij.symm ▸ hj)
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj
        (h (a₁ := ⟨i,a⟩) (a₂ := ⟨i,b⟩) he)).2)
    · exact (ne a b he).elim
    · exact (ne b a he.symm).elim
    · exact congrArg Sum.inr (ih hl.2 he)

section Permutation

variable [LinearOrder D]

/-- The Koszul exponent of the list of labels relative to increasing order. -/
@[expose] def inversionDegree (p : D → ℤ) : List D → ℤ
  | [] => 0
  | i :: l => (l.map fun j ↦ if j < i then p i * p j else 0).sum + inversionDegree p l

theorem inversionDegree_swap (p : D → ℤ) (i j : D) (l : List D) (h : i ≠ j) :
    inversionDegree p (j :: i :: l) + inversionDegree p (i :: j :: l) =
      p j * p i + 2 * (inversionDegree p l +
        (l.map fun a ↦ if a < i then p i * p a else 0).sum +
        (l.map fun a ↦ if a < j then p j * p a else 0).sum) := by
  rcases lt_or_gt_of_ne h with h|h
  · simp only [inversionDegree, List.map_cons, List.sum_cons, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    ring
  · simp only [inversionDegree, List.map_cons, List.sum_cons, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    ring

theorem fold_perm {l k : List D} (h : l.Perm k) (hl : l.Nodup) :
    let p := fun i ↦ (x i).x.deg
    Rel (inversionDegree p l + inversionDegree p k).negOnePow (fold x l) (fold x k) := by
  let p := fun i ↦ (x i).x.deg
  dsimp only
  induction h with
  | nil => exact Rel.refl _
  | @cons i l k h ih =>
    have hh := (h.map fun j ↦ if j < i then p i * p j else 0).sum_eq
    rw [inversionDegree, inversionDegree, hh, add_add_add_comm, ← two_mul,
      Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]
    simpa only [one_mul, fold] using (Rel.refl (x i)).mul (ih (List.nodup_cons.mp hl).2)
  | swap i j l =>
    have hij : i ≠ j := by
      intro e; subst i
      exact (List.nodup_cons.mp hl).1 List.mem_cons_self
    rw [inversionDegree_swap _ _ _ _ hij, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    exact Rel.swapFront _ _ _
  | @trans l k m h₁ h₂ ih₁ ih₂ =>
    have h := (ih₁ hl).trans (ih₂ (h₁.nodup_iff.mp hl))
    rw [← Int.negOnePow_add, show inversionDegree p l + inversionDegree p k +
        (inversionDegree p k + inversionDegree p m) =
          inversionDegree p l + inversionDegree p m + 2 * inversionDegree p k by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] at h
    exact h

end Permutation

end Labelled
end Masullo.Complete.EInfinity.InjectionBar
