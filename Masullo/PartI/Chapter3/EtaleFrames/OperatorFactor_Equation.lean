module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Span

/-!
# Strictness of the cofork

The functoriality square of the augmentation makes the two extensions agree on the nose.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

theorem relation_cofork (f : X ⟶ Y) : relation R f ≫ cofork R f = 0 := by
  rw [relation,cofork,biprod.lift_desc,Preadditive.neg_comp,(aug R).naturality f]
  exact add_neg_cancel _

theorem relation_natural (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    relation R f ≫ biprod.map a ((resolution R).map b) =
      (resolution R).map a ≫ relation R g := by
  apply biprod.hom_ext
  · rw [Category.assoc,biprod.map_fst,← Category.assoc,relation_fst,
      Category.assoc,relation_fst]
    exact ((aug R).naturality a).symm
  · rw [Category.assoc,biprod.map_snd,← Category.assoc,relation_snd,
      Category.assoc,relation_snd,Preadditive.neg_comp,Preadditive.comp_neg,
      ← CategoryTheory.Functor.map_comp,h,CategoryTheory.Functor.map_comp]

theorem cofork_natural (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    biprod.map a ((resolution R).map b) ≫ cofork R g = cofork R f ≫ b := by
  apply biprod.hom_ext'
  · simp only [cofork,biprod.inl_map_assoc,biprod.inl_desc,biprod.inl_desc_assoc,h]
  · simp only [cofork,biprod.inr_map_assoc,biprod.inr_desc,biprod.inr_desc_assoc]
    exact (aug R).naturality b

end Masullo.Complete.EInfinity.RelativeFlat
