module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Restrict

/-!
# Agreement of the projected edges

Rigidity in the ordinary nerve promotes agreement of the components to equality of the projected transformations.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (q : X ⟶ nerve B) (G : nerve D ⟶ X) (b : nerve D ⟶ nerve B)

theorem projected_lift [Quasicategory X] [CategoricalFibration q] (a : Strings.Contraction P 0)
    (e : Edge point(nerveMap P ≫ (G ≫ q)) point(nerveMap P ≫ b))
    (he : e.IsEquivalence) :
    ∃ H : nerve D ⟶ X, ∃ d : Edge point(nerveMap P ≫ G) point(nerveMap P ≫ H),
      d.IsEquivalence ∧ ((ihom (nerve C)).map q).app _ d.edge = e.edge := by
  obtain ⟨H,c,hc,hcq⟩ := lift_family P q G b a e he
  refine ⟨H,restrictEdge P G c,restrict_equiv P G c hc,?_⟩
  let u := (restrictEdge P G c).map ((ihom (nerve C)).map q)
  have hs : ((ihom (nerve C)).map q).app _ point(nerveMap P ≫ G) =
      point(nerveMap P ≫ (G ≫ q)) := by rw [post_vertex,Category.assoc]
  have h : ∀ x, (e.map (evalAt x (nerve B))).edge =
      ((u.ofEq hs rfl).map (evalAt x (nerve B))).edge := by
    intro x
    refine Eq.trans ?_ (congrArg (fun z => (evalAt x (nerve B)).app (op ⦋1⦌) z)
      (Edge.ofEq_edge u hs rfl).symm)
    exact (at_rep P a e x).trans ((hcq _).symm.trans (restrict_project P q G c x).symm)
  exact (Edge.ofEq_edge u hs rfl).symm.trans (eval_ext e (u.ofEq hs rfl) he h).symm

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
