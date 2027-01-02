module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Cobase
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Gluing along a simplicial subcomplex

Adjoining the range of a monomorphism amounts to pushing out along the inverse image of the previous subcomplex.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

variable {X Y : SSet.{u}}

theorem weak_range (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i] :
    IsWeakHomotopyEquivalence (Subcomplex.range i).ι := by
  have h : IsWeakHomotopyEquivalence (Subcomplex.toRange i ≫ (Subcomplex.range i).ι) :=
    (show IsWeakHomotopyEquivalence i by infer_instance)
  exact IsWeakHomotopyEquivalence.of_precomp (Subcomplex.toRange i) _

theorem inter_image (U : Y.Subcomplex) (i : X ⟶ Y) :
    U ⊓ Subcomplex.range i = (U.preimage i).image i := by
  ext a y
  constructor
  · rintro ⟨hy,x,rfl⟩
    exact ⟨x,hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,x,rfl⟩

theorem image_weak (U : X.Subcomplex) (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence U.ι] :
    IsWeakHomotopyEquivalence (Subcomplex.homOfLE (U.image_le_range i)) := by
  have hi : Mono (U.toImage i) := mono_of_mono_fac (U.toImage_ι i)
  have hiso : IsIso (U.toImage i) := isIso_of_mono_of_epi _
  have e : U.toImage i ≫ Subcomplex.homOfLE (U.image_le_range i) =
      U.ι ≫ Subcomplex.toRange i := rfl
  have h : IsWeakHomotopyEquivalence (U.toImage i ≫ Subcomplex.homOfLE (U.image_le_range i)) :=
    e.symm ▸ (inferInstance : IsWeakHomotopyEquivalence (U.ι ≫ Subcomplex.toRange i))
  exact IsWeakHomotopyEquivalence.of_precomp (U.toImage i) _

theorem enlarge (U : Y.Subcomplex) (i : X ⟶ Y) [Mono i]
    [IsWeakHomotopyEquivalence (U.preimage i).ι] :
    IsWeakHomotopyEquivalence (Subcomplex.homOfLE
      (le_sup_left : U ≤ U ⊔ Subcomplex.range i)) := by
  have sq : Subcomplex.BicartSq ((U.preimage i).image i) U (Subcomplex.range i)
      (U ⊔ Subcomplex.range i) := ⟨rfl,inter_image U i⟩
  have := image_weak (U.preimage i) i
  exact weak_push (Subcomplex.BicartSq.isPushout sq)

end Masullo.Complete.EInfinity.OperatorDescent
