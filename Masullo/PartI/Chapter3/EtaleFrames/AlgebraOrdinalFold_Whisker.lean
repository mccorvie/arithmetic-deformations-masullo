module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Operator

/-!
# Whiskering mixed cylinders

Paper: Complete I.3.5.5.1, pp. 107–108. Precomposition of the tensor cylinder and postcomposition of a vertical edge are computed by the corresponding mixed-universe natural transformations.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


variable {C D B : Type 1} [Category.{0} C] [Category.{0} B] [Category.{1} D]

theorem mixed_left (A : B ⥤ C) {F G : C ⥤ D} (τ : F ⟶ G) :
    nerveMap A ▷ Δ[1] ≫ mixedCylinder τ = mixedCylinder (Functor.whiskerLeft A τ) := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerLeft A τ)) =
      (𝟭 _).prod A ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ) := by
    refine CategoryTheory.Functor.ext (fun ⟨i,b⟩ ↦ ?_) (fun ⟨i,b⟩ ⟨j,c⟩ ⟨f,g⟩ ↦ ?_)
    · fin_cases i <;> rfl
    · have h := leOfHom f
      fin_cases i <;> fin_cases j <;> dsimp at h <;> try omega
      all_goals erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      all_goals rfl
  refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change _ = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerLeft A τ))
  rw [h]
  rfl

@[expose] def mixedNerve (A : B ⥤ D) : nerve B ⟶ nerve D where
  app _ := ↾fun x ↦ x ⋙ A
  naturality _ _ _ := rfl

theorem mixed_right (A : B ⥤ D) {F G : C ⥤ B} (τ : F ⟶ G) :
    τ.nerveHomotopy.h ≫ mixedNerve A = mixedCylinder (Functor.whiskerRight τ A) := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight τ A)) =
      Functor.uncurry.obj (ComposableArrows.mk₁ τ) ⋙ A := by
    refine CategoryTheory.Functor.ext (fun ⟨i,b⟩ ↦ ?_) (fun ⟨i,b⟩ ⟨j,c⟩ ⟨f,g⟩ ↦ ?_)
    · fin_cases i <;> rfl
    · have h := leOfHom f
      fin_cases i <;> fin_cases j <;> dsimp at h <;> try omega
      all_goals erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      all_goals simp [Functor.uncurry, ComposableArrows.mk₁, ComposableArrows.Mk₁.map]
  refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change _ = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight τ A))
  rw [h, NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app]
  rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
