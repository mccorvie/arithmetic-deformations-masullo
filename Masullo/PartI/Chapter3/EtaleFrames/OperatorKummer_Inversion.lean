module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Reflection

/-!
# Detecting the equivalence on the unmarked chart category

Paper: Complete I.3.5.3.1, pp. 102–103. Surjectivity on vertices suffices to reflect invertibility of the arrow after an equivalence of the pulled back diagrams.
-/

universe u

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.modelCategoryQuillen
open scoped Simplicial
open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Strings

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable {Q : SSet.{u}} [Quasicategory Q] {F G : nerve C ⟶ Q} {A B : nerve D ⟶ Q}

theorem reflect_arrow (hp : ∀ Y, ∃ X, P.obj X = Y) {e : Edge point(F) point(G)}
    {z : Edge point(A) point(B)} (he : e.IsEquivalence)
    (h : Equivalent _ (arrows e) (nerveMap P ≫ arrows z)) : z.IsEquivalence := by
  have ht := transfer_range h ((image_iff e).mpr he)
  rw [← image_iff, range_le_isom_iff]
  rw [range_le_isom_iff] at ht
  intro y
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨X, rfl⟩ := hp Y
  have hh := ht (nerveEquiv.symm X)
  erw [NatTrans.comp_app_apply, nerveMap_app_nerveEquiv_symm] at hh
  exact hh

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
