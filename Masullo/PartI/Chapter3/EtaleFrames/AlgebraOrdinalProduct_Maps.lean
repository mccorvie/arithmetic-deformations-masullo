module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Computation

/-!
# Composition of localized natural transformations

Paper: Complete I.3.5.5.1, pp. 107–108. The cylinder used in the markings preserves composition in the homotopy category of the diagram category.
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


open CAlgEndpoint
variable {B C D : Type 1} [Category.{0} B] [Category.{0} C] [Category.{0} D]
    {F G W : C ⥤ D}
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

private def stageEvaluation (C D : Type 1) [Category.{0} C] [Category.{0} D] :
    nerve C ⊗ nerve (C ⥤ D) ⟶ nerve D where
  app _ := ↾fun x ↦ x.2.prod' x.1 ⋙ Functor.uncurry.obj (𝟭 (C ⥤ D))
  naturality _ _ _ := rfl

variable (w : nerve D ⟶ X)

private theorem stage_edge (f : F ⟶ G) :
    (mapTransformation w f).edge =
      ((nerve.edgeMk f).map (curry (stageEvaluation C D ≫ w))).edge := by
  let H : nerve C ⊗ Δ[1] ⟶ nerve D :=
    { app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
          Functor.uncurry.obj (ComposableArrows.mk₁ f)
      naturality _ _ _ := rfl }
  have h : f.nerveHomotopy.h = H := by
    refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact NatTrans.nerveHomotopy_h_app f x
  rw [mapTransformation_edge, h]
  rfl

theorem stage_comp (f : F ⟶ G) (g : G ⟶ W) :
    M w f ≫ M w g = M w (f ≫ g) := by
  let d := ((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map (curry (stageEvaluation C D ≫ w))
  apply homMk_comp_homMk
  exact Edge.CompStruct.mk d.simplex
    (by rw [stage_edge]; exact d.d₂)
    (by rw [stage_edge]; exact d.d₀)
    (by rw [stage_edge]; exact d.d₁)

theorem stage_square {V : C ⥤ D} (f : F ⟶ G) (g : G ⟶ W)
    (k : F ⟶ V) (l : V ⟶ W) (h : f ≫ g = k ≫ l) :
    M w f ≫ M w g = M w k ≫ M w l := by
  rw [stage_comp, h, stage_comp]


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
