module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Inverse

/-!
# A functorial factorization of maps from K-flat complexes

The inverse in the derived category is given by the inverse target augmentation followed by the second inclusion.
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

theorem proj_quasi (f : X ⟶ Y) : QuasiIso (proj R f) := by
  let p := Q.map (proj R f)
  let j := Q.map (right R f)
  let e := Q.map ((aug R).app Y)
  have h : j ≫ p = e := by
    unfold j p e
    rw [← CategoryTheory.Functor.map_comp,right_proj]
  have he : IsIso e := (isIso_Q_map_iff_quasiIso _ _).mpr (aug_quasi R Y)
  have hj : Epi j := right_epi R f
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  change IsIso p
  refine ⟨inv e ≫ j,?_,?_⟩
  · apply (cancel_epi j).mp
    rw [← Category.assoc,h,IsIso.hom_inv_id_assoc,Category.comp_id]
  · rw [Category.assoc,h,IsIso.inv_hom_id]

/-- With a K-flat source the middle object is K-flat and the projection is a
quasi-isomorphism. Every naturality square is strict. -/
theorem factor (f : X ⟶ Y) (hX : X.KFlat) :
    (object R f).KFlat ∧ QuasiIso (proj R f) ∧ left R f ≫ proj R f = f :=
  ⟨object_flat R f hX,proj_quasi R f,left_proj R f⟩

end Masullo.Complete.EInfinity.RelativeFlat
