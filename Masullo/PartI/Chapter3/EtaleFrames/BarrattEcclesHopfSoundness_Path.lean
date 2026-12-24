module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Interval
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Path_Imports

/-!
# Functorial paths on the underlying cochains

The contraction survives tensoring with every complex, including unbounded
complexes of nonflat modules. Surjectivity in each degree follows from
extending the two prescribed endpoint values separately.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Interval
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "C" => (ModuleCat R : Type 1)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "K" => cochains R

/-- Tensor with the interval cochains, covariantly in the variable complex. -/
@[expose] def path : Ch ⥤ Ch := tensorRight (K)

variable (X : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Constant paths. -/
@[expose] def enter : X ⟶ (path R).obj X := (ρ_ X).inv ≫ (𝟙 X ⊗ₘ constant R)

/-- The two endpoint chain maps. -/
@[expose] def evaluate (t : Bool) : (path R).obj X ⟶ X :=
  (𝟙 X ⊗ₘ endpoint R t) ≫ (ρ_ X).hom

theorem enter_evaluate (t : Bool) : enter R X ≫ evaluate R X t = 𝟙 X := by
  erw [enter, evaluate, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    constant_endpoint, id_tensorHom, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

theorem enter_natural {X Y : Ch} (f : X ⟶ Y) :
    f ≫ enter R Y = enter R X ≫ (path R).map f := by
  change f ≫ (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ constant R) =
    ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ constant R)) ≫ f ▷ (K)
  erw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
    whiskerRight_comp_tensorHom, Category.comp_id, Category.assoc,
    tensorHom_comp_whiskerRight, Category.id_comp]

theorem evaluate_natural {X Y : Ch} (f : X ⟶ Y) (t : Bool) :
    (path R).map f ≫ evaluate R Y t = evaluate R X t ≫ f := by
  change f ▷ (K) ≫ (𝟙 Y ⊗ₘ endpoint R t) ≫ (ρ_ Y).hom =
    ((𝟙 X ⊗ₘ endpoint R t) ≫ (ρ_ X).hom) ≫ f
  erw [whiskerRight_comp_tensorHom_assoc, Category.comp_id, Category.assoc,
    ← rightUnitor_naturality, tensorHom_comp_whiskerRight_assoc, Category.id_comp]

private def homotopy (A : Ch) {f g : A ⟶ A} (h : Homotopy f g) :
    Homotopy (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) :=
  mapBifunctorMapHomotopy₂ (𝟙 X) h (curriedTensor C) (ComplexShape.up ℤ)

/-- Tensoring the interval contraction gives a deformation retraction. -/
def pathEquiv : HomotopyEquiv X ((path R).obj X) where
  hom := enter R X
  inv := evaluate R X false
  homotopyHomInvId := Homotopy.ofEq (enter_evaluate R X false)
  homotopyInvHomId := by
    erw [evaluate, enter, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      Category.id_comp]
    exact (homotopy R X (K) (contraction R).symm).trans
      (Homotopy.ofEq (by rw [id_tensorHom, whiskerLeft_id]; rfl))

theorem pathEquiv_hom : (pathEquiv R X).hom = enter R X := by rfl

theorem enter_quasiIso : QuasiIso (enter R X) := by
  rw [← pathEquiv_hom]
  exact (pathEquiv R X).quasiIso_hom

private def extend {n : ℤ} (x : X.X n) (a b : R) : ((path R).obj X).X n :=
  ιTensorObj X (K) n 0 n (add_zero n) (x ⊗ₜ[R] values R a b)

private theorem evaluate_extend {n : ℤ} (x : X.X n) (a b : R) (t : Bool) :
    (evaluate R X t).f n (extend R X x a b) = (if t then b else a) • x := by
  erw [evaluate, comp_f, extend, ← ModuleCat.comp_apply, ι_tensorHom_f_assoc,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, values_endpoint,
    ι_rightUnitor_hom_f]
  rfl

/-- Surjectivity onto the degreewise product, with no assumption on the terms of X. -/
theorem endpoints_surjective (n : ℤ) :
    Function.Surjective (fun x : ((path R).obj X).X n =>
      ((evaluate R X false).f n x, (evaluate R X true).f n x)) := by
  rintro ⟨x,y⟩
  refine ⟨extend R X x 1 0 + extend R X y 0 1, ?_⟩
  simp only [map_add, evaluate_extend, Bool.false_eq_true, ite_false, ite_true, one_smul,
    zero_smul, add_zero, zero_add]

end Masullo.Complete.EInfinity.Interval
