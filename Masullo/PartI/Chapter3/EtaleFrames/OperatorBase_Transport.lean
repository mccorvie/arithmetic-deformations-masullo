module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Projection

/-!
# Transporting to equal projected edges

Replace a diagram on the base by an equivalent one whose pullback gives the prescribed projected transformation.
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


theorem match_projection [Quasicategory X] [CategoricalFibration q]
    (a : Strings.Contraction P 0) (F : nerve C ⟶ X) (hF : F ≫ q = nerveMap P ≫ b)
    (e : Edge point(nerveMap P ≫ G) point(F)) (he : e.IsEquivalence) :
    ∃ H : nerve D ⟶ X, ∃ d : Edge point(nerveMap P ≫ G) point(nerveMap P ≫ H),
      d.IsEquivalence ∧ ((ihom (nerve C)).map q).app _ d.edge =
        ((ihom (nerve C)).map q).app _ e.edge := by
  have hs : ((ihom (nerve C)).map q).app _ point(nerveMap P ≫ G) =
      point(nerveMap P ≫ (G ≫ q)) := by rw [post_vertex,Category.assoc]
  have ht : ((ihom (nerve C)).map q).app _ point(F) =
      point(nerveMap P ≫ b) := by rw [post_vertex,hF]
  let u := e.map ((ihom (nerve C)).map q)
  obtain ⟨H,d,hd,hdq⟩ := projected_lift P q G b a (u.ofEq hs ht)
    ((Edge.isEquivalence_ofEq_iff hs ht).mpr (he.map _))
  exact ⟨H,d,hd,hdq.trans (Edge.ofEq_edge u hs ht)⟩

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
