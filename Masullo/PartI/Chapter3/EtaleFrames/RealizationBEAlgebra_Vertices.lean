module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Core

/-! # The degree-zero Moore inclusion and the normalized shuffle -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "T" => simplicialTotal R
local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "πₙ" => PInftyToNormalizedMooreComplex
local notation "El" X:max => Element (R := R) X

section
variable (X Y : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))

private theorem positive (i : ℤ) (hi : 0 < i) : IsZero (((mooreRows R).obj X).X i) :=
  isZero_extend_X _ dn _ (fun n ↦ by rw [ComplexShape.embeddingDownNat_f]; omega)

private def column : ((mooreRows R).obj X).X 0 ⟶ (T).obj X where
  f p := ιTotal ((mooreRows R).obj X) c 0 p p (zero_add p)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hz := (positive X 1 (by decide)).eq_of_tgt (((mooreRows R).obj X).d 0 (0+1)) 0
    have h := EInfinity.total_d X 0 i i (zero_add i)
    simp only [hz, zero_f, zero_comp, zero_add, Int.negOnePow_zero, one_smul] at h
    exact h

/-- Include vertices by Moore projection in simplicial degree zero. -/
def includeZero : X _⦋0⦌ ⟶ (T).obj X :=
  (πₙ X).f 0 ≫ (rowIso X 0).inv ≫ column X

theorem includeZero_f (p : ℤ) :
    (includeZero X).f p = ((πₙ X).f 0).f p ≫ summand X 0 p p (by simp) := by rfl

theorem includeZero_natural {X Y : SimplicialObject C} (f : X ⟶ Y) :
    includeZero X ≫ (T).map f = f.app (op ⦋0⦌) ≫ includeZero Y := by
  have h := congrArg (fun u ↦ Hom.f u 0) (PInftyToNormalizedMooreComplex_naturality f)
  rw [comp_f, comp_f] at h
  ext1 p
  erw [comp_f, includeZero_f, Category.assoc, summand_natural, ← Category.assoc,
    ← comp_f, ← h, comp_f, Category.assoc, comp_f, includeZero_f]
  rfl

private theorem zero_shuffle :
    ((πₙ X).f 0 ⊗ₘ (πₙ Y).f 0) ≫ ιTensorObj N[X] N[Y] 0 0 0 rfl ≫
      (normShuffle X Y).f 0 = (πₙ (X ⊗ Y)).f 0 := by
  have h := congrArg (fun f ↦ ιTensorObj K[X] K[Y] 0 0 0 rfl ≫ f.f 0) (normShuffle_desc X Y)
  have h0 : (Path.col 0).fst = 𝟙 _ := Subsingleton.elim _ _
  rw [comp_f, ι_tensorHom_f_assoc, comp_f, ι_modShuffle_assoc,
    Fintype.sum_eq_single (Path.col 0) (fun s hs ↦ (hs (Path.eq_col s rfl)).elim),
    Path.col_sign, one_smul, h0, Path.col_snd, op_id, X.map_id, Y.map_id, id_tensorHom_id] at h
  exact h.trans (Category.id_comp _)

private theorem includeZero_tensor (p q : ℤ) :
    ((includeZero X).f p ⊗ₘ (includeZero Y).f q) ≫
      ιTensorObj ((T).obj X) ((T).obj Y) p q (p+q) rfl ≫ (realizationShuffle X Y).f (p+q) =
    ιTensorObj (X _⦋0⦌) (Y _⦋0⦌) p q (p+q) rfl ≫ (includeZero (X ⊗ Y)).f (p+q) := by
  erw [includeZero_f, includeZero_f, includeZero_f, ← tensorHom_comp_tensorHom,
    Category.assoc, realizationShuffle_summand, Nat.cast_zero, mul_zero,
    Int.negOnePow_zero, Units.val_one, one_smul, ← ι_tensorHom_f_assoc, ← comp_f_assoc,
    ← comp_f_assoc, zero_shuffle]
  rfl

/-- No extra sign occurs on two degree-zero simplicial summands. -/
theorem mix_zero (x : El (X _⦋0⦌)) (y : El (Y _⦋0⦌)) :
    mix T (x.map (includeZero X)) (y.map (includeZero Y)) =
      (x.pair y).map (includeZero (X ⊗ Y)) :=
  congrArg (Element.mk (x.deg+y.deg)) (ConcreteCategory.congr_hom
    (includeZero_tensor X Y x.deg y.deg) (x.val ⊗ₜ[R] y.val))

local notation "I" => 𝟙_ (SimplicialObject C)

/-- The tensor unit is the vertex with coefficient one. -/
theorem empty_zero (R : CommRingCat.{0}) :
    Element.empty (simplicialTotal R) = (Element.one R).map
      (includeZero (R := R) (𝟙_ (SimplicialObject (CochainComplex (ModuleCat R) ℤ)))) := by
  let U := CochainComplex (ModuleCat.{0} R) ℤ
  let S := 𝟙_ (SimplicialObject U)
  have h := congrArg (fun z : (𝟙_ U) ⟶ N[S].X 0 ↦ z.f 0) (InjectionBar.normUnit_zero U)
  have hu : ((normUnit U).f 0).f 0 = ((πₙ S).f 0).f 0 := by
    erw [comp_f, id_f, Category.id_comp] at h
    exact h
  have ht : (singleObjXSelf c 0 (𝟙_ (ModuleCat.{0} R))).inv ≫
      (Mixed.unit (ModuleCat.{0} R) ≫
      total.map (extendMap (normUnit U) dn) c).f 0 = (includeZero (R := R) S).f 0 := by
    erw [comp_f, ← Category.assoc, Mixed.unit_zero, Mixed.incl_map, hu, includeZero_f]
    rfl
  exact congrArg (Element.mk 0) (ConcreteCategory.congr_hom ht (1 : R))

end

section
variable (X : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)) {r : ℕ}

theorem batch_zero (x : Fin r → El (X _⦋0⦌)) :
    batch T X (fun i ↦ (x i).map (includeZero X)) =
      (Element.pack x).map (includeZero (power X r)) := by
  induction r with
  | zero => exact empty_zero R
  | succ r ih =>
    erw [batch_succ, ih (fun i ↦ x i.succ), mix_zero]
    rfl

/-- The parameter and the inputs are all vertices. This evaluates the actual
simplicial operation in the zero summand, in every arity. -/
theorem evaluate_zero (A : ChainAlgebra R) (g : Perm (Fin r))
    (x : Fin r → El (row A ⦋0⦌)) :
    evaluate A (n := r) ⟨0, vertex R g 1⟩
      (fun i ↦ (x i).map (includeZero (replacement A))) =
      ((Element.pack x).map (rowAction A ((word _ _).symm (fun _ ↦ g)))).map
        (includeZero (replacement A)) := by
  let S := parameters R (E (Perm (Fin r)))
  let w := (word _ (op ⦋0⦌)).symm (fun _ ↦ g)
  have h : realizeWord R (A := Perm (Fin r)) ⟨0,vertex R g 1⟩ =
      (atom R _ w).map (includeZero (R := R) S) := by
    erw [realizeWord_vertex, empty_zero, ← Element.map_comp, includeZero_natural,
      pointWord_app, Element.map_comp]
  erw [evaluate, h, batch_zero (replacement A) x, mix_zero, ← Element.map_comp,
    includeZero_natural, Element.map_comp, atom_action]
  rfl

end

end RealizationBE
end Masullo.Complete.EInfinity
