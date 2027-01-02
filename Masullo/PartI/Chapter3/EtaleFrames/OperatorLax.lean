module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Action

/-!
# Parameter maps and maps of operators

The two restrictions agree with the original transformation on each position and with the induced operator.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D]
open CategoryOfOperators

open scoped CategoryTheory.Prod

variable {S : Type w'} [Category S] (P : S ⥤ LaxBraidedFunctor C D)
variable {s t : S} {X Y : CategoryOfOperators.{w} C}

theorem family_fixed (s : S) (f : X ⟶ Y) :
    (family P).map (𝟙 s ×ₘ f) = send (P.obj s).toFunctor f := by
  change (((P ⋙ action).map (𝟙 s)).app X) ≫ (operators (P.obj s).toFunctor).map f = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact Category.id_comp (send (P.obj s).toFunctor f)

theorem family_parameter (f : s ⟶ t) (X : CategoryOfOperators.{w} C) :
    (family P).map (f ×ₘ 𝟙 X) = entry (component (P.map f)) X := by
  rw [family_map]
  erw [send_id, Category.comp_id]

theorem family_over :
    family.{u,v,u',v',w,w'} P ⋙ toFinPointed D =
      CategoryTheory.Prod.snd S (CategoryOfOperators.{w} C) ⋙ toFinPointed C := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
  simp only [Functor.comp_map,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact family_base P f

end Masullo.Complete.EInfinity.OperatorLax
