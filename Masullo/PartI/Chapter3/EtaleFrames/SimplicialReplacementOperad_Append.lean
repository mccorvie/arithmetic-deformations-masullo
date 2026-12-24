module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Mix

/-! # Concatenation of input tensors before and after realization -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex BarrattEccles Element
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {n m l : ℕ}
local notation "Pow" X:max n:max => many (fun _ : Fin n ↦ X)
local notation "Ch" => CochainComplex (ModuleCat R) ℤ
local notation "Sm" => SimplicialObject Ch

section

variable {D : Type*} [Category* D] [MonoidalCategory D]
  (T : SimplicialObject D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [T.LaxMonoidal]
  (S : SimplicialObject D)

/-- Shuffle a family of inputs, including the final unit. -/
@[expose] def batch (x : Fin n → Element (R := R) (T.obj S)) : Element (T.obj (power S n)) :=
  (Element.pack x).map (shufflePower T S n)

theorem batch_nil (x : Fin 0 → Element (R := R) (T.obj S)) :
    batch T S x = Element.empty T := rfl

theorem batch_succ (x : Fin (n+1) → Element (R := R) (T.obj S)) :
    batch T S x = mix T (x 0) (batch T S (fun i : Fin n ↦ x i.succ)) := by
  erw [batch, Element.pack, shufflePower, Element.map_comp, Element.tensor, Element.map_id]
  rfl

theorem batch_degree (x : Fin n → Element (R := R) (T.obj S)) :
    (batch T S x).deg = ∑ i, (x i).deg := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [batch_succ, Fin.sum_univ_succ, ← ih (fun i ↦ x i.succ)]
    rfl

end

variable (T : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) ⥤
  CochainComplex (ModuleCat.{0} R) ℤ) [T.LaxMonoidal]
  (S : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))

/-- A concatenation simultaneously computed on the rows and on shuffled inputs. -/
structure Append (n m l : ℕ) where
  app : power S n ⊗ power S m ⟶ power S l
  row (s : SimplexCategoryᵒᵖ) (x : Fin n → Element (R := R) (S.obj s))
      (y : Fin m → Element (R := R) (S.obj s)) (z : Fin l → Element (R := R) (S.obj s))
      (e : List.ofFn x ++ List.ofFn y = List.ofFn z) :
    ((Element.pack x).pair (Element.pack y)).map (app.app s) = Element.pack z
  total (x : Fin n → Element (R := R) (T.obj S))
      (y : Fin m → Element (R := R) (T.obj S)) (z : Fin l → Element (R := R) (T.obj S))
      (e : List.ofFn x ++ List.ofFn y = List.ofFn z) :
    (mix T (batch T S x) (batch T S y)).map (T.map app) = batch T S z

section

variable {T S}

private def nilAppend (m : ℕ) : Append T S 0 m m where
  app := (λ_ (power S m)).hom
  row s x y z e := by
    have h : y = z := List.ofFn_injective (by simpa using e)
    subst z
    exact Element.map_left (Element.pack y)
  total x y z e := by
    have h : y = z := List.ofFn_injective (by simpa using e)
    subst z
    exact mix_left T (batch T S y)

private def stepMap {D : Type*} [Category* D] [MonoidalCategory D]
    (S : SimplicialObject D) (g : power S n ⊗ power S m ⟶ power S l) :
    power S (n+1) ⊗ power S m ⟶ power S (l+1) :=
  (α_ S (power S n) (power S m)).hom ≫ (𝟙 S ⊗ₘ g)

private theorem step_pair {W X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}
    (w : Element W) (x : Element X) (y : Element Y) (z : Element Z) (f : X ⊗ Y ⟶ Z)
    (e : (x.pair y).map f = z) :
    ((w.pair x).pair y).map ((α_ W X Y).hom ≫ (𝟙 W ⊗ₘ f)) = w.pair z := by
  rw [Element.map_comp, Element.map_assoc, Element.tensor, Element.map_id, e]

private theorem step_mix {D : Type*} [Category* D] [MonoidalCategory D]
    (F : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [F.LaxMonoidal] {W X Y Z : D}
    (w : Element (F.obj W)) (x : Element (F.obj X)) (y : Element (F.obj Y)) (z : Element (F.obj Z))
    (f : X ⊗ Y ⟶ Z) (e : (mix F x y).map (F.map f) = z) :
    (mix F (mix F w x) y).map (F.map ((α_ W X Y).hom ≫ (𝟙 W ⊗ₘ f))) = mix F w z := by
  rw [F.map_comp, Element.map_comp, mix_assoc, mix_map, F.map_id, Element.map_id, e]

private def stepAppend (a : Append T S n m l) : Append T S (n+1) m (l+1) where
  app := stepMap S a.app
  row s x y z e := by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_append, List.cons.injEq] at e
    have h := a.row s (fun i : Fin n ↦ x i.succ) y (fun i : Fin l ↦ z i.succ) e.2
    have u := step_pair (x 0) _ _ _ _ h
    change _ = (z 0).pair (Element.pack fun i : Fin l ↦ z i.succ)
    rw [← e.1]
    exact u
  total x y z e := by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_append, List.cons.injEq] at e
    have h := a.total (fun i : Fin n ↦ x i.succ) y (fun i : Fin l ↦ z i.succ) e.2
    rw [batch_succ T S x, batch_succ T S z, ← e.1]
    exact step_mix T (x 0) _ _ _ _ h

end

/-- The comparison exists for every pair of lengths with the prescribed sum. -/
def append (n m l : ℕ) (h : n+m = l) : Append T S n m l := by
  subst l
  induction n with
  | zero => rw [zero_add]; exact nilAppend m
  | succ n ih => rw [Nat.succ_add]; exact stepAppend ih

end Masullo.Complete.EInfinity.InjectionBar
