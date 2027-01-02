module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Diagram

/-!
# The cone triangle after localization

Projection to the first summand is a retraction up to an invertible augmentation. Hence the connecting map vanishes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

attribute [local instance] HasDerivedCategory.standard

open DerivedCategory

theorem relation_mono (f : X ⟶ Y) : Mono (Q.map (relation R f)) := by
  have hu : IsIso (Q.map ((aug R).app X)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (aug_quasi R X)
  have ht : Mono (Q.map (relation R f) ≫ Q.map biprod.fst) := by
    rw [← CategoryTheory.Functor.map_comp,relation_fst]
    infer_instance
  exact mono_of_mono _ (Q.map biprod.fst)

theorem cone_epi (f : X ⟶ Y) : Epi (Q.map (mappingCone.inr (relation R f))) := by
  have h := mappingCone_triangle_distinguished (relation R f)
  exact Triangle.epi₂ _ h (Triangle.mor₃_eq_zero_of_mono₁ _ h (relation_mono R f))

theorem cone_zero (f : X ⟶ Y) :
    Q.map (relation R f) ≫ Q.map (mappingCone.inr (relation R f)) = 0 :=
  comp_distTriang_mor_zero₁₂ _ (mappingCone_triangle_distinguished (relation R f))

theorem cone_eq (f : X ⟶ Y) :
    Q.map ((aug R).app X) ≫ Q.map (left R f) =
      Q.map ((resolution R).map f) ≫ Q.map (right R f) := by
  have h := cone_zero R f
  have he : Q.map (relation R f) =
      Q.map ((aug R).app X) ≫ Q.map biprod.inl +
        -(Q.map ((resolution R).map f) ≫ Q.map biprod.inr) := by
    rw [relation,biprod.lift_eq,Preadditive.neg_comp,CategoryTheory.Functor.map_add,
      CategoryTheory.Functor.map_neg,CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    rfl
  rw [he,Preadditive.add_comp,Preadditive.neg_comp,Category.assoc,Category.assoc] at h
  rw [left,right,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg];exact h)

end Masullo.Complete.EInfinity.RelativeFlat
