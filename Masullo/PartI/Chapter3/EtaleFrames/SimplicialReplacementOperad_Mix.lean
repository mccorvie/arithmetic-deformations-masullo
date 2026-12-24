module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Symmetry

/-! # Homogeneous formulas for lax symmetric monoidal functors -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar.Element
open CategoryTheory Limits MonoidalCategory HomologicalComplex BarrattEccles
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

section
variable {W X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}

theorem map_id (x : Element X) : x.map (𝟙 X) = x := rfl

theorem map_unassoc (x : Element X) (y : Element Y) (z : Element Z) :
    (x.pair (y.pair z)).map (α_ X Y Z).inv = (x.pair y).pair z := by
  rw [← map_assoc, ← map_comp, Iso.hom_inv_id, map_id]

theorem map_left (x : Element X) :
    ((one R).pair x).map (λ_ X).hom = x := by
  rw [pair_eq (one R) x (zero_add x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_leftUnitor_hom_f X x.deg))
      ((1 : R) ⊗ₜ[R] x.val)).trans (one_smul R x.val))

theorem map_left_inv (x : Element X) :
    x.map (λ_ X).inv = (one R).pair x := by
  rw [← map_left x, ← map_comp, Iso.hom_inv_id, map_id, map_left]

private lemma middle {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (W X Y Z : D) :
    tensorμ W X Y Z = (α_ W X (Y ⊗ Z)).hom ≫
      (𝟙 W ⊗ₘ ((α_ X Y Z).inv ≫ ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom)) ≫
        (α_ W Y (X ⊗ Z)).inv := by
  rw [tensorμ, id_tensorHom, tensorHom_id, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, Category.assoc]

private lemma swapThree (x : Element X) (y : Element Y) (z : Element Z) :
    (x.pair (y.pair z)).map ((α_ X Y Z).inv ≫ ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom) =
      (y.pair (x.pair z)).sign (x.deg*y.deg).negOnePow := by
  rw [map_comp, map_unassoc, map_comp, tensor, map_id, map_swap, sign_pair, map_sign, map_assoc]

theorem interchange (w : Element W) (x : Element X) (y : Element Y) (z : Element Z) :
    ((w.pair x).pair (y.pair z)).map (tensorμ W X Y Z) =
      ((w.pair y).pair (x.pair z)).sign (x.deg*y.deg).negOnePow := by
  rw [middle, map_comp, map_assoc, map_comp, tensor, map_id, swapThree, pair_sign,
    map_sign, map_unassoc]

end

local notation "Ch" => CochainComplex (ModuleCat R) ℤ
local notation "μ" => Functor.LaxMonoidal.μ
local notation "ε" => Functor.LaxMonoidal.ε

section
variable {D : Type*} [Category* D] [MonoidalCategory D]
  (T : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [T.LaxMonoidal] {W X Y Z : D}

/-- Multiply homogeneous images with the tensorator. -/
@[expose] def mix (x : Element (T.obj X)) (y : Element (T.obj Y)) :
    Element (T.obj (X ⊗ Y)) := (x.pair y).map (μ T X Y)

@[expose] def empty : Element (T.obj (𝟙_ D)) := (one R).map (ε T)

theorem mix_sign (x : Element (T.obj X)) (y : Element (T.obj Y)) (z : ℤˣ) :
    mix T (x.sign z) y = (mix T x y).sign z := by rw [mix, sign_pair, map_sign]; rfl

theorem sign_mix (x : Element (T.obj X)) (y : Element (T.obj Y)) (z : ℤˣ) :
    mix T x (y.sign z) = (mix T x y).sign z := by rw [mix, pair_sign, map_sign]; rfl

theorem mix_map (f : X ⟶ Y) (g : W ⟶ Z) (x : Element (T.obj X)) (y : Element (T.obj W)) :
    (mix T x y).map (T.map (f ⊗ₘ g)) = mix T (x.map (T.map f)) (y.map (T.map g)) := by
  rw [mix, ← map_comp, ← Functor.LaxMonoidal.μ_natural, map_comp, tensor]
  rfl

theorem mix_assoc (x : Element (T.obj X)) (y : Element (T.obj Y)) (z : Element (T.obj Z)) :
    (mix T (mix T x y) z).map (T.map (α_ X Y Z).hom) = mix T x (mix T y z) := by
  have h := Functor.LaxMonoidal.associativity T X Y Z
  rw [← tensorHom_id, ← id_tensorHom] at h
  have he := congrArg (fun f ↦ ((x.pair y).pair z).map f) h
  simp only [map_comp, tensor, map_id, map_assoc] at he
  exact he

theorem mix_unassoc (x : Element (T.obj X)) (y : Element (T.obj Y)) (z : Element (T.obj Z)) :
    (mix T x (mix T y z)).map (T.map (α_ X Y Z).inv) = mix T (mix T x y) z := by
  rw [← mix_assoc, ← map_comp, ← T.map_comp, Iso.hom_inv_id, T.map_id, map_id]

theorem mix_left (x : Element (T.obj X)) :
    (mix T (empty T) x).map (T.map (λ_ X).hom) = x := by
  have h := Functor.LaxMonoidal.left_unitality T X
  rw [← tensorHom_id] at h
  have he := congrArg (fun f ↦ ((one R).pair x).map f) h
  simp only [map_comp, tensor, map_id, map_left] at he
  exact he.symm

theorem mix_left_inv (x : Element (T.obj X)) :
    x.map (T.map (λ_ X).inv) = mix T (empty T) x := by
  rw [← mix_left T x, ← map_comp, ← T.map_comp, Iso.hom_inv_id, T.map_id, map_id, mix_left]

end

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
  (T : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [T.LaxBraided] {W X Y Z : D}

theorem mix_swap (x : Element (T.obj X)) (y : Element (T.obj Y)) :
    (mix T x y).map (T.map (β_ X Y).hom) =
      (mix T y x).sign (x.deg*y.deg).negOnePow := by
  rw [mix, ← map_comp, Functor.LaxBraided.braided, map_comp, map_swap, map_sign]
  rfl

private lemma mix_swapThree (x : Element (T.obj X)) (y : Element (T.obj Y))
    (z : Element (T.obj Z)) :
    (mix T x (mix T y z)).map (T.map ((α_ X Y Z).inv ≫ ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫
      (α_ Y X Z).hom)) = (mix T y (mix T x z)).sign (x.deg*y.deg).negOnePow := by
  rw [T.map_comp, T.map_comp, map_comp, mix_unassoc, map_comp, mix_map, T.map_id, map_id,
    mix_swap, mix_sign, map_sign, mix_assoc]

theorem mix_interchange (w : Element (T.obj W)) (x : Element (T.obj X))
    (y : Element (T.obj Y)) (z : Element (T.obj Z)) :
    (mix T (mix T w x) (mix T y z)).map (T.map (tensorμ W X Y Z)) =
      (mix T (mix T w y) (mix T x z)).sign (x.deg*y.deg).negOnePow := by
  rw [middle, T.map_comp, T.map_comp, map_comp, mix_assoc, map_comp, mix_map, T.map_id,
    map_id, mix_swapThree, sign_mix, map_sign, mix_unassoc]

end

end Masullo.Complete.EInfinity.InjectionBar.Element
