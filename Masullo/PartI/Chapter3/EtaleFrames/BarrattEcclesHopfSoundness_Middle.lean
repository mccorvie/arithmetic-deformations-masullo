module

public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapterFinite

/-!
# Interchange on pure tensors of chains

We use the homogeneous tensor calculations of the finite shuffle adapter,
with explicit source and target degrees for the summands in the diagonal.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.ShuffleCut
open CategoryTheory MonoidalCategory HomologicalComplex BarrattEccles SimplicialShuffle AlgebraicTopology DoldKan
open Homogeneous
open scoped TensorProduct
variable {R : Type} [CommRing R]
variable {X Y Z W : ChainComplex (ModuleCat.{0} R) ℕ}

namespace ChainTensor

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Homogeneous X) :
    map (f ≫ g) x = map g (map f x) := rfl

lemma map_signed (f : X ⟶ Y) (a : ℕ) (x : Homogeneous X) :
    map f (signed a x) = signed a (map f x) :=
  congrArg (Homogeneous.mk x.deg) (map_smul (f.f _).hom _ x.val)

lemma signed_add (a b : ℕ) (x : Homogeneous X) :
    signed (a+b) x = signed a (signed b x) := by
  simp only [signed, pow_add, mul_smul]
  rfl

lemma signed_zero (x : Homogeneous X) : signed 0 x = x := by
  simp only [signed, pow_zero, one_smul]

private lemma sign_aux {A B C : ModuleCat R} (f : A ⊗ B ⟶ C)
    (x : A) (y : B) (a b : ℕ) :
    (-1 : R)^(a+b) • f (x ⊗ₜ[R] y) = f (((-1 : R)^a • x) ⊗ₜ[R] ((-1 : R)^b • y)) := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, pow_add, mul_smul,
    ← map_smul f.hom, ← map_smul f.hom]

private lemma pair_sign (a b : ℕ) (x : Homogeneous X) (y : Homogeneous Y) :
    signed (a+b) (pair x y) = pair (signed a x) (signed b y) := by
  exact congrArg (Homogeneous.mk (x.deg+y.deg))
    (sign_aux (ιTensorObj X Y _ _ _ rfl) x.val y.val a b)

lemma map_tensor (f : X ⟶ Z) (g : Y ⟶ W) (x : Homogeneous X) (y : Homogeneous Y) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y) :=
  congrArg (Homogeneous.mk (x.deg+y.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_tensorHom f g x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

lemma pair_eq {n : ℕ} (x : Homogeneous X) (y : Homogeneous Y)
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

lemma map_id (x : Homogeneous X) : map (𝟙 X) x = x := rfl

private lemma map_unassoc (x : Homogeneous X) (y : Homogeneous Y) (z : Homogeneous Z) :
    map (α_ X Y Z).inv (pair x (pair y z)) = pair (pair x y) z := by
  rw [← map_assoc, ← map_comp, Iso.hom_inv_id, map_id]

private lemma middle {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (W X Y Z : D) :
    tensorμ W X Y Z = (α_ W X (Y ⊗ Z)).hom ≫
      (𝟙 W ⊗ₘ ((α_ X Y Z).inv ≫ ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom)) ≫
        (α_ W Y (X ⊗ Z)).inv := by
  rw [tensorμ, id_tensorHom, tensorHom_id, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, Category.assoc]

lemma pair_l (a : ℕ) (x : Homogeneous X) (y : Homogeneous Y) :
    pair (signed a x) y = signed a (pair x y) := by
  simpa only [Nat.add_zero, signed_zero] using (pair_sign a 0 x y).symm

lemma pair_r (a : ℕ) (x : Homogeneous X) (y : Homogeneous Y) :
    pair x (signed a y) = signed a (pair x y) := by
  simpa only [Nat.zero_add, signed_zero] using (pair_sign 0 a x y).symm

lemma interchange (w : Homogeneous W) (x : Homogeneous X)
    (y : Homogeneous Y) (z : Homogeneous Z) :
    map (tensorμ W X Y Z) (pair (pair w x) (pair y z)) =
      signed (x.deg*y.deg) (pair (pair w y) (pair x z)) := by
  rw [middle, map_comp, map_assoc, map_comp, map_tensor, map_id, map_comp,
    map_unassoc, map_comp, map_tensor, map_swap, map_id, pair_l, map_signed,
    map_assoc, pair_r, map_signed, map_unassoc]

end ChainTensor

open ChainTensor
variable {a b c d p q n m l : ℕ}

/-- Pure tensor in a specified summand of the total complex. -/
@[expose] def box (e : p+q = n) (x : X.X p) (y : Y.X q) : (X ⊗ Y).X n :=
  ιTensorObj X Y p q n e (x ⊗ₜ[R] y)

theorem box_map (f : X ⟶ W) (g : Y ⟶ Z) (e : p+q = n) (x : X.X p) (y : Y.X q) :
    (f ⊗ₘ g).f n (box e x y) = box e (f.f p x) (g.f q y) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_tensorHom f g p q n e)) (x ⊗ₜ[R] y)

private lemma eq_val {x y : X.X n} (h : Homogeneous.mk (X := X) n x = ⟨n,y⟩) :
    x = y := by cases h; rfl

private lemma pair_box (e : p+q = n) (x : X.X p) (y : Y.X q) :
    pair (Homogeneous.mk (X := X) p x) (Homogeneous.mk (X := Y) q y) =
      ⟨n,box e x y⟩ := by subst n; rfl

theorem box_middle (e : a+b = p) (f : c+d = q) (g : p+q = n)
    (i : a+c = m) (j : b+d = l) (k : m+l = n)
    (w : W.X a) (x : X.X b) (y : Y.X c) (z : Z.X d) :
    (tensorμ W X Y Z).f n (box g (box e w x) (box f y z)) =
      ((-1 : ℤ)^(b*c)) • box k (box i w y) (box j x z) := by
  have h := interchange (Homogeneous.mk (X := W) a w) (Homogeneous.mk (X := X) b x)
    (Homogeneous.mk (X := Y) c y) (Homogeneous.mk (X := Z) d z)
  rw [pair_box e, pair_box f, pair_box g, pair_box i, pair_box j, pair_box k] at h
  rw [pow_sign]
  exact eq_val (X := (W ⊗ Y) ⊗ (X ⊗ Z)) h

end Masullo.Complete.EInfinity.ShuffleCut
