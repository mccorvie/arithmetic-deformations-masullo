module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Transport

/-!
# Strict control of the base

An equality after restriction determines the base map. Composition with inverse produces an equivalence with identity projection.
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


theorem rectify [Quasicategory X] [CategoricalFibration q] [Epi (nerveMap P)]
    (a : Strings.Contraction P 0) (F : nerve C ⟶ X) (hF : F ≫ q = nerveMap P ≫ b)
    (e : Edge point(nerveMap P ≫ G) point(F)) (he : e.IsEquivalence) :
    ∃ H : nerve D ⟶ X, H ≫ q = b ∧ ∃ d : Edge point(F) point(nerveMap P ≫ H),
      d.IsEquivalence ∧ ((ihom (nerve C)).map q).app _ d.edge =
        (Edge.id point(nerveMap P ≫ b)).edge := by
  obtain ⟨H,d,hd,hdq⟩ := match_projection P q G b a F hF e he
  have ht := edge_tgt ((ihom (nerve C)).map q) d (e.map ((ihom (nerve C)).map q)) hdq
  rw [post_vertex,post_vertex,hF] at ht
  have hH : H ≫ q = b := by
    apply (cancel_epi (nerveMap P)).mp
    rw [← Category.assoc]
    exact (ihomObj₀Equiv _ _).symm.injective ht
  obtain ⟨c,hc,hcq⟩ := vertical_between ((ihom (nerve C)).map q) e d he hd hdq.symm
  refine ⟨H,hH,c,hc,?_⟩
  rw [hcq,post_vertex,Category.assoc,hH]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
