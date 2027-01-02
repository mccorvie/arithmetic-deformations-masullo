module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Triangle

/-!
# Detecting equality on the resolved target

The two inclusions are jointly epimorphic in the derived category. The source augmentation is invertible, so the second inclusion alone detects equality.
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

theorem sum_ext {Z : DerivedCategory (ModuleCat.{0} R)}
    {u v : Q.obj (X ⊞ Y) ⟶ Z} (hl : Q.map biprod.inl ≫ u = Q.map biprod.inl ≫ v)
    (hr : Q.map biprod.inr ≫ u = Q.map biprod.inr ≫ v) : u = v := by
  have h : Q.map (biprod.fst : X ⊞ Y ⟶ X) ≫ Q.map biprod.inl +
      Q.map biprod.snd ≫ Q.map biprod.inr = 𝟙 (Q.obj (X ⊞ Y)) := by
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add,biprod.total,CategoryTheory.Functor.map_id]
  rw [← Category.id_comp u,← Category.id_comp v,← h,Preadditive.add_comp,
    Preadditive.add_comp,Category.assoc,Category.assoc,hl,hr,Category.assoc,Category.assoc]

theorem right_epi (f : X ⟶ Y) : Epi (Q.map (right R f)) := by
  have he : IsIso (Q.map ((aug R).app X)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (aug_quasi R X)
  have := cone_epi R f
  refine ⟨fun {Z} u v hv => ?_⟩
  apply (cancel_epi (Q.map (mappingCone.inr (relation R f)))).mp
  apply sum_ext R
  · rw [← Category.assoc,← Category.assoc,← CategoryTheory.Functor.map_comp]
    apply (cancel_epi (Q.map ((aug R).app X))).mp
    change Q.map ((aug R).app X) ≫ Q.map (left R f) ≫ u =
      Q.map ((aug R).app X) ≫ Q.map (left R f) ≫ v
    rw [← Category.assoc,← Category.assoc,cone_eq,Category.assoc,Category.assoc,hv]
  · rw [← Category.assoc,← Category.assoc,← CategoryTheory.Functor.map_comp]
    exact hv

end Masullo.Complete.EInfinity.RelativeFlat
