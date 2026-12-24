module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffleMaps
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Koszul symmetry and the two lax braided functors

The nonnegative chain version of the hexagon is checked on homogeneous
summands. The braiding itself is TauCeti's signed chain isomorphism.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology
open scoped DoldKan

namespace Masullo.Complete.SimplicialShuffle

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

scoped instance chainCoproducts [HasCoproducts.{0} C] :
    HasCoproducts.{0} (ChainComplex C ℕ) := ⟨fun _ => inferInstance⟩

section Koszul
variable [SymmetricCategory C]

theorem hexagon (X Y Z : ChainComplex C ℕ) :
    (α_ X Y Z).hom ≫ (tensorBraiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((tensorBraiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (tensorBraiding X Z).hom) := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro p q r e
  change p+q+r = n at e
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p+q) n rfl e]
  simp only [comp_f, Category.assoc]
  erw [ι_ι_associator_hom_assoc X Y Z p q r (p+q) (q+r) n rfl rfl e (by omega),
    ιTensorObj_tensorBraiding_hom_f_assoc, Units.smul_def, ComplexShape.val_σ_down_ℕ,
    Preadditive.zsmul_comp, Category.assoc, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_right_assoc,
    ι_ι_associator_hom Y Z X q r p (q+r) (p+r) n rfl (by omega) (by omega) (by omega)]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, ιTensorObj_tensorBraiding_hom_f,
    Units.smul_def, ComplexShape.val_σ_down_ℕ, zsmul_whiskerRight, Preadditive.zsmul_comp,
    comp_whiskerRight, Category.assoc,
    ι_ι_associator_hom_assoc Y X Z q p r (p+q) (p+r) n (by omega) rfl (by omega) (by omega),
    ι_whiskerLeft, ← whiskerLeft_comp_assoc, ιTensorObj_tensorBraiding_hom_f,
    Units.smul_def, ComplexShape.val_σ_down_ℕ, whiskerLeft_zsmul]
  simp only [whiskerLeft_comp, Category.assoc, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    smul_smul, Nat.mul_add, pow_add, BraidedCategory.hexagon_forward_assoc]
  rfl

theorem hexagon' (X Y Z : ChainComplex C ℕ) :
    (α_ X Y Z).inv ≫ (tensorBraiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (tensorBraiding Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((tensorBraiding X Z).hom ▷ Y) := by
  apply (Iso.inv_eq_inv
    ((α_ X Y Z).symm ≪≫ tensorBraiding (X ⊗ Y) Z ≪≫ (α_ Z X Y).symm)
    (whiskerLeftIso X (tensorBraiding Y Z) ≪≫ (α_ X Z Y).symm ≪≫
      whiskerRightIso (tensorBraiding X Z) Y)).1
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    tensorBraiding_inv, Category.assoc]
  exact hexagon Z X Y

/-- The signed braiding on nonnegative chain complexes over symmetric coefficients. -/
scoped instance chainSymmetric : SymmetricCategory (ChainComplex C ℕ) where
  braiding X Y := tensorBraiding X Y
  braiding_naturality_right X _ _ f := tensorBraiding_hom_naturality (𝟙 X) f
  braiding_naturality_left f Z := tensorBraiding_hom_naturality f (𝟙 Z)
  hexagon_forward := hexagon
  hexagon_reverse := hexagon'
  symmetry X Y := tensorBraiding_hom_comp_tensorBraiding_hom X Y

@[reassoc]
theorem ι_braiding (X Y : ChainComplex C ℕ) (p q n : ℕ) (h : p+q = n) :
    ιTensorObj X Y p q n h ≫ (β_ X Y).hom.f n =
      (-1 : ℤ)^(p*q) • ((β_ (X.X p) (Y.X q)).hom ≫ ιTensorObj Y X q p n (by omega)) := by
  erw [ιTensorObj_tensorBraiding_hom_f, Units.smul_def, ComplexShape.val_σ_down_ℕ]

end Koszul

variable (C) [HasCoproducts.{0} C] [SymmetricCategory C]

/-- Paper: RS Proposition 2.16, p. 9. The unnormalized lax symmetric monoidal structure. -/
scoped instance modLax : (alternatingFaceMapComplex C).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (modUnit C) modShuffle
    modShuffle_naturality (fun A B D => by
      rw [tensorHom_id, id_tensorHom]
      exact modShuffle_assoc A B D)
    (fun A => by rw [tensorHom_id]; exact modShuffle_left_unit A)
    (fun A => by rw [id_tensorHom]; exact modShuffle_right_unit A)
  braided A B := (modShuffle_symmetry A B).symm

/-- Paper: RS Proposition 2.16, p. 9. The normalized lax symmetric monoidal structure. -/
scoped instance normLax : (normalizedMooreComplex C).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (normUnit C) normShuffle
    normShuffle_naturality (fun A B D => by
      erw [tensorHom_id, id_tensorHom]
      exact normShuffle_assoc A B D)
    (fun A => by erw [tensorHom_id]; exact normShuffle_left_unit A)
    (fun A => by erw [id_tensorHom]; exact normShuffle_right_unit A)
  braided A B := (normShuffle_symmetry A B).symm

end Masullo.Complete.SimplicialShuffle
