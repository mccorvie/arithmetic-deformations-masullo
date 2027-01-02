module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Evaluation

/-!
# The coherent action on all arrows

Paper: Complete I.3.5.3.1, pp. 102–103. The cylinder for a natural transformation is the edge of the simplicial family classified by evaluation.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {D : Type 1} [SmallCategory D] {X : SSet.{1}}

/-- Evaluate an arbitrary simplex of functors against an equally long string in the source. -/
@[expose] def evaluate (C D : Type 1) [SmallCategory C] [SmallCategory D] :
    nerve C ⊗ nerve (C ⥤ D) ⟶ nerve D where
  app _ := ↾fun x => x.2.prod' x.1 ⋙ Functor.uncurry.obj (𝟭 (C ⥤ D))
  naturality _ _ _ := rfl

/-- The map on the quasicategory of diagrams, restricted to strict diagrams. -/
@[expose] def actions (p : nerve D ⟶ X) (C : Type 1) [SmallCategory C] :
    nerve (C ⥤ D) ⟶ (ihom (nerve C)).obj X :=
  curry (evaluate C D ≫ p)

theorem evaluate_cylinder {F G : C ⥤ D} (a : F ⟶ G) :
    nerve C ◁ SSet.yonedaEquiv.symm (nerve.edgeMk a).edge ≫ evaluate C D =
      a.nerveHomotopy.h := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app]
  rfl

theorem action_edge (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    ((nerve.edgeMk a).map (actions p C)).edge = (mapTransformation p a).edge := by
  erw [Edge.map_edge, mapTransformation_edge,
    ← SSet.yonedaEquiv.apply_symm_apply (nerve.edgeMk a).edge, ← SSet.yonedaEquiv_comp, actions, ← curry_natural_left,
    ← Category.assoc, evaluate_cylinder]

end Masullo.Complete.EInfinity.AlgebraRoof.Family
