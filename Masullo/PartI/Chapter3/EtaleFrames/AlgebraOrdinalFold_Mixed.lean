module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Tensor

/-!
# Families of diagrams in the operator category

Paper: Complete I.3.5.5.1, pp. 107–108. The operator category has large hom sets. Its mixed-universe evaluation still carries a composable pair of natural transformations to a single coherent triangle.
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


variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
    {F G W : C ⥤ D}

@[expose] def mixedEvaluation (C D : Type 1) [Category.{0} C] [Category.{1} D] :
    nerve C ⊗ nerve (C ⥤ D) ⟶ nerve D where
  app _ := ↾fun x ↦ x.2.prod' x.1 ⋙ Functor.uncurry.obj (𝟭 (C ⥤ D))
  naturality _ _ _ := rfl

@[expose] def mixedCylinder (f : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ f)
  naturality _ _ _ := rfl

variable (w : nerve D ⟶ X)

theorem mixed_edge (f : F ⟶ G) :
    ((nerve.edgeMk f).map (curry (mixedEvaluation C D ≫ w))).edge =
      SSet.yonedaEquiv (curry (mixedCylinder f ≫ w)) := by
  rfl


theorem mixed_comp (f : F ⟶ G) (g : G ⟶ W) {x y z : ((ihom (nerve C)).obj X) _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (ha : a.edge = SSet.yonedaEquiv (curry (mixedCylinder f ≫ w)))
    (hb : b.edge = SSet.yonedaEquiv (curry (mixedCylinder g ≫ w)))
    (hc : c.edge = SSet.yonedaEquiv (curry (mixedCylinder (f ≫ g) ≫ w))) :
    homMk a ≫ homMk b = homMk c := by
  let d := ((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map (curry (mixedEvaluation C D ≫ w))
  apply homMk_comp_homMk
  exact Edge.CompStruct.mk d.simplex
    (by rw [ha, ← mixed_edge]; exact d.d₂)
    (by rw [hb, ← mixed_edge]; exact d.d₀)
    (by rw [hc, ← mixed_edge]; exact d.d₁)


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
