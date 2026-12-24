module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Signs
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # The symmetric products of a strict commutative dg algebra -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.StrictBE

open CategoryTheory MonoidalCategory HomologicalComplex Equiv
open BarrattEccles InjectionBar Element Labelled
open scoped MonObj Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {r m : ℕ} {k : Fin r → ℕ}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
local notation "E₀" => Element (R := R) (CommMon.X A)

/-- Product on homogeneous elements. -/
@[expose] def multiply (x y : E₀) : E₀ := (x.pair y).map μ[A.X]

/-- The homogeneous unit element. -/
@[expose] def neutral : E₀ := (Element.one R).map η[A.X]

section

theorem left (x : E₀) : multiply A (neutral A) x = x := by
  have h := congrArg (fun f ↦ ((Element.one R).pair x).map f) (MonObj.one_mul A.X)
  rw [← tensorHom_id, Element.map_comp, Element.tensor, Element.map_id, map_left] at h
  exact h

theorem right (x : E₀) : multiply A x (neutral A) = x := by
  have h := congrArg (fun f ↦ (x.pair (Element.one R)).map f) (MonObj.mul_one A.X)
  rw [← id_tensorHom, Element.map_comp, Element.tensor, Element.map_id] at h
  refine h.trans ?_
  rw [pair_eq x (Element.one R) (add_zero x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f A.X x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

private theorem assoc (x y z : E₀) :
    multiply A (multiply A x y) z = multiply A x (multiply A y z) := by
  have h := congrArg (fun f ↦ ((x.pair y).pair z).map f) (MonObj.mul_assoc A.X)
  rw [← tensorHom_id, ← id_tensorHom] at h
  simp only [Element.map_comp, Element.tensor, Element.map_id, Element.map_assoc] at h
  exact h

private theorem swap (x y z : E₀) :
    multiply A x (multiply A y z) =
      (multiply A y (multiply A x z)).sign (x.deg*y.deg).negOnePow := by
  have h := congrArg (fun f ↦ (x.pair y).map f) (IsCommMonObj.mul_comm A.X)
  rw [Element.map_comp, map_swap, map_sign] at h
  rw [← assoc, ← assoc]
  unfold multiply
  rw [← h, sign_pair, map_sign]

end

variable {I J : Type}

/-- Right-associated product, with the unit as the empty product. -/
@[expose] def product (x : I → E₀) : List I → E₀
  | [] => neutral A
  | i :: l => multiply A (x i) (product x l)

section

theorem product_map (x : I → E₀) (g : J → I) (l : List J) :
    product A x (l.map g) = product A (fun i ↦ x (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, product, product, ih]

private theorem product_append (x : I → E₀) (l t : List I) :
    product A x (l ++ t) = multiply A (product A x l) (product A x t) := by
  induction l with
  | nil => exact (left A _).symm
  | cons i l ih => rw [List.cons_append, product, product, ih, assoc]

private theorem product_blocks (x : I → E₀) (g : J → List I) (l : List J) :
    product A x (l.flatMap g) = product A (fun j ↦ product A x (g j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, product_append, ih, product]

private theorem product_perm [LinearOrder I] (x : I → E₀) {l t : List I} (h : l.Perm t) (hl : l.Nodup) :
    let p := fun i ↦ (x i).deg
    product A x l = (product A x t).sign (inversionDegree p l + inversionDegree p t).negOnePow := by
  let p := fun i ↦ (x i).deg
  dsimp only
  induction h with
  | nil => rw [inversionDegree, zero_add, Int.negOnePow_zero, Element.sign_one]
  | @cons i l t h ih =>
    have hh := (h.map fun j ↦ if j < i then p i * p j else 0).sum_eq
    rw [inversionDegree, inversionDegree, hh, add_add_add_comm, ← two_mul,
      Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, product, product,
      ih (List.nodup_cons.mp hl).2, multiply, multiply, pair_sign, map_sign]
  | swap i j l =>
    have hij : i ≠ j := by
      intro e
      subst i
      exact (List.nodup_cons.mp hl).1 List.mem_cons_self
    rw [inversionDegree_swap _ _ _ _ hij, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    exact swap A _ _ _
  | @trans l t u h₁ h₂ ih₁ ih₂ =>
    rw [ih₁ hl, ih₂ (h₁.nodup_iff.mp hl), sign_sign, mul_comm, ← Int.negOnePow_add,
      show inversionDegree p l + inversionDegree p t + (inversionDegree p t + inversionDegree p u) =
        inversionDegree p l + inversionDegree p u + 2 * inversionDegree p t by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

end

theorem product_permute (g : Perm (Fin r)) (x : Fin r → E₀) :
    product A x (List.finRange r) =
      (product A (fun j ↦ x (g.symm j)) (List.finRange r)).sign
        (inversions g.symm (fun i ↦ (x i).deg.natAbs) : ℤ).negOnePow := by
  have h := product_perm A (fun j ↦ x (g.symm j)) g.map_finRange_perm
    (g.map_finRange_perm.nodup_iff.mpr (List.nodup_finRange _))
  dsimp only at h
  rw [inversionDegree_finRange, add_zero, product_map,
    RealizationBE.permutation_sign g (fun i ↦ (x i).deg)] at h
  simpa only [symm_apply_apply] using h

theorem product_sub (b : (Σ i, Fin (k i)) ≃ Fin m) (x : Fin m → E₀) :
    product A x (List.finRange m) =
      (product A (fun i ↦ product A (fun j ↦ x (b ⟨i,j⟩)) (List.finRange (k i)))
        (List.finRange r)).sign (inversionDegree (fun i ↦ (x i).deg) (leafOrder b)).negOnePow := by
  have h := product_perm A x (leafOrder_perm b) (List.nodup_finRange m)
  dsimp only at h
  rw [inversionDegree_finRange, zero_add] at h
  exact h.trans (congrArg (fun y ↦ Element.sign _ y) (by
    rw [leafOrder, product_blocks]
    simp only [product_map]))

/-- The strict multiplication of an entire tensor power as a cochain map. -/
@[expose] def iterated : (r : ℕ) → many (fun _ : Fin r ↦ A.X) ⟶ A.X
  | 0 => η[A.X]
  | r+1 => (𝟙 A.X ⊗ₘ iterated r) ≫ μ[A.X]

theorem iterated_pack (x : Fin r → E₀) :
    (Element.pack x).map (iterated A r) = product A x (List.finRange r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    erw [iterated, Element.pack, Element.map_comp, Element.tensor, Element.map_id,
      ih, List.finRange_succ, product, product_map]
    rfl

theorem iterated_natural {B : CommMon Ch} (f : A ⟶ B) (r : ℕ) :
    iterated A r ≫ f.hom.hom =
      manyMap (fun _ : Fin r ↦ f.hom.hom) ≫ iterated B r := by
  induction r with
  | zero => exact (IsMonHom.one_hom f.hom.hom).trans (Category.id_comp _).symm
  | succ r ih =>
    erw [iterated, iterated, Category.assoc, IsMonHom.mul_hom f.hom.hom, tensorHom_comp_tensorHom_assoc,
      manyMap, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih]
    rfl

end Masullo.Complete.EInfinity.StrictBE
