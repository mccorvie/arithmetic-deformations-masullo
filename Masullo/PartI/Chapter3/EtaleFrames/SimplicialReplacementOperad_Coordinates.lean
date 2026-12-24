module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Laws
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Parameters

/-! # Coordinates for the leaves and the word parameters -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex BarrattEccles Element
  Masullo.ADII.Higher Equiv Opposite
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section
variable {r m : ℕ} {k : Fin r → ℕ} {D H : Type}

/-- Concatenate the blocks in increasing order of parent and child. -/
@[expose] def leaves (k : Fin r → ℕ) (x : ∀ i, Fin (k i) → D) : List D :=
  (List.finRange r).flatMap fun i ↦ List.ofFn (x i)

theorem leaves_succ (k : Fin (r+1) → ℕ) (x : ∀ i, Fin (k i) → D) :
    leaves k x = List.ofFn (x 0) ++ leaves (fun i : Fin r ↦ k i.succ) (fun i ↦ x i.succ) := by
  rw [leaves, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  rfl

theorem leaves_length (x : ∀ i, Fin (k i) → D) : (leaves k x).length = ∑ i, k i := by
  induction r with
  | zero => simp [leaves]
  | succ r ih =>
    rw [leaves_succ, List.length_append, List.length_ofFn, ih, Fin.sum_univ_succ]

theorem leaves_map (f : D → H) (x : ∀ i, Fin (k i) → D) :
    (leaves k x).map f = leaves k (fun i j ↦ f (x i j)) := by
  simp only [leaves, List.map_flatMap, List.ofFn_eq_map, List.map_map, Function.comp_def]

private theorem increasing (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  simpa using h

theorem slotOrder (k : Fin r → ℕ) : leafOrder (slots k) = List.finRange (∑ i, k i) := by
  apply (leafOrder_perm _).symm.eq_of_pairwise' _ (increasing _)
  rw [leafOrder, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, (increasing r).imp ?_⟩
  · rw [List.pairwise_map]
    exact (increasing _).imp fun {a b} h ↦ (slots_lt (k := k) i i a b).mpr (Or.inr ⟨rfl,h⟩)
  · intro i j hij x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact (slots_lt i j a b).mpr (Or.inl hij)

theorem leaves_slots (z : Fin (∑ i, k i) → D) :
    leaves k (fun i j ↦ z (slots k ⟨i,j⟩)) = List.ofFn z := by
  rw [List.ofFn_eq_map, ← slotOrder k, leafOrder, List.map_flatMap]
  simp only [leaves, List.map_map, List.ofFn_eq_map, Function.comp_def]

theorem leaves_injective {x y : ∀ i, Fin (k i) → D} (e : leaves k x = leaves k y) : x = y := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [leaves_succ, leaves_succ] at e
    have h : List.ofFn (x 0) = List.ofFn (y 0) :=
      List.append_inj_left e (by simp)
    have g := ih (k := fun i : Fin r ↦ k i.succ)
      (x := fun i ↦ x i.succ) (y := fun i ↦ y i.succ) (List.append_cancel_left (h ▸ e))
    funext i
    refine Fin.cases (List.ofFn_injective h) (fun i ↦ congrFun g i) i

theorem exists_tuple {l : List D} (e : l.length = m) : ∃ z : Fin m → D, List.ofFn z = l := by
  subst m
  exact ⟨l.get,List.ofFn_get _⟩

end

variable {R : CommRingCat.{0}}

private theorem generates_sum {I : Type} {X : I → CochainComplex (ModuleCat.{0} R) ℤ}
    {Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : (i : I) → X i ⟶ Y)
    (h : IsColimit (Cofan.mk Y u)) {D : I → Type} (x : (i : I) → D i → Element (R := R) (X i))
    (hx : ∀ i, Generates (x i)) :
    Generates (fun a : Σ i, D i ↦ (x a.1 a.2).map (u a.1)) := by
  intro M f g e n
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.eval _ _ n) _ u h) _ _ fun i ↦ ?_
  exact hx i M (fun p ↦ (u i).f p ≫ f p) (fun p ↦ (u i).f p ≫ g p) (fun j ↦ e ⟨i,j⟩) n

variable (R) (S : SSet.{0}) {s : SimplexCategoryᵒᵖ}

@[expose] def atom (x : S.obj s) : Element (R := R) ((parameters R S).obj s) :=
  (Element.one R).map (parameter R S x)

theorem atom_generates :
    Generates (fun x : S.obj s ↦ atom R S x) := by
  intro M f g e
  exact generates_sum (fun x : S.obj s ↦ parameter R S x) (coproductIsCoproduct _)
    (D := fun _ ↦ Unit) (fun _ _ ↦ Element.one R) (fun _ ↦ Generates.unit R) M f g (fun i ↦ e i.1)

variable {R} (A : ChainAlgebra R)

/-- A row generator retains the specific summand and its homogeneous coefficient. -/
structure Input (A : ChainAlgebra R) (s : SimplexCategory) where
  flag : Flag s
  coeff : Coeff A flag.start

variable {A} {t : SimplexCategory}

@[expose] def Input.elem (x : Input A t) : Element (R := R) (row A t) :=
  insert A x.flag x.coeff

theorem input_generates : Generates (fun x : Input A t ↦ x.elem) := by
  intro M f g e
  refine generates_sum (ι A (s := t)) (coproductIsCoproduct _)
    (D := fun F ↦ Coeff A F.start) (fun _ x ↦ x.elem) ?_ M f g (fun i ↦ e ⟨i.1,i.2⟩)
  intro F N u v h n
  ext x
  exact h ⟨n,x⟩

theorem tuple_generates (n : ℕ) :
    Generates (fun x : Fin n → Input A t ↦ Element.pack (fun i ↦ (x i).elem)) := by
  induction n with
  | zero => exact fun M f g h ↦ Generates.unit R M f g (fun _ ↦ h Fin.elim0)
  | succ n ih =>
    intro M f g h
    exact input_generates.pair ih M f g (fun ⟨x,y⟩ ↦ h (Fin.cons x y))

end Masullo.Complete.EInfinity.InjectionBar
