module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Projected
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Reverse

/-!
# Restriction of the string diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The assignment of a simplicial space to a relative functor is compatible with precomposition by the projection. This is an equality on all the parameter simplices.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings
variable {n m : ℕ}

theorem evaluate_project (n : ℕ) :
    Δ[n] ◁ nerveMap (projected P n) ≫ evaluate (𝟭 D) n =
      evaluate P n ≫ nerveMap P := by
  refine NatTrans.ext (funext fun t => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (P.map_comp _ _).symm

variable {Q : SSet.{u}} (F : nerve D ⟶ Q)

theorem inverts_id : Inverts (𝟭 D) F := by
  intro x y f h
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := (Edge.id (nerveEquiv.symm x)).map F) ?_).mpr
  · exact (Edge.isEquivalence_id _).map F
  exact congrArg (fun a => F.app (op ⦋1⦌) a) (Rigid.nerve_equality f h)

theorem inverts_pre : Inverts P (nerveMap P ≫ F) := by
  intro x y f h
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := (nerve.edgeMk (P.map f)).map F) ?_).mpr
  · exact inverts_id F (P.map f) h
  exact congrArg (fun a => F.app (op ⦋1⦌) a) (nerveMap_app_mk₁ P f)

variable [Quasicategory Q]

theorem project_relative :
    projectRows P ≫ relative (𝟭 D) F (inverts_id F) =
      relative P (nerveMap P ≫ F) (inverts_pre P F) := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ?_)
  change nerveMap (projected P n) ≫ value (𝟭 D) F (inverts_id F) n =
    value P (nerveMap P ≫ F) (inverts_pre P F) n
  rw [← cancel_mono ((ihom Δ[n]).obj Q).core.ι, Category.assoc,
    value_ι, value_ι, ← curry_natural_left, ← Category.assoc, evaluate_project, Category.assoc]

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
