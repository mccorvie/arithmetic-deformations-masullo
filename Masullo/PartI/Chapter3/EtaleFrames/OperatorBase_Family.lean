module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Vertex

/-!
# Lifting the components simultaneously

Choose the lifts once on the smaller diagram and extend them by the trivial fibration from the space of equivalences.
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

theorem lift_family [Quasicategory X] [CategoricalFibration q] (a : Strings.Contraction P 0)
    (e : Edge point(nerveMap P ≫ (G ≫ q)) point(nerveMap P ≫ b))
    (he : e.IsEquivalence) :
    ∃ H : nerve D ⟶ X, ∃ d : Edge point(G) point(H), d.IsEquivalence ∧
      ∀ y, q.app _ (d.map (evalAt y X)).edge =
        (e.map (evalAt (sectionVertex P a y) (nerve B))).edge := by
  choose z c hc hcq using lift_vertex P q G b a e he
  obtain ⟨t, d, hd, hde⟩ := extend_components G z c hc
  obtain ⟨H, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective t
  exact ⟨H,d,hd,fun y => (congrArg (q.app (op ⦋1⦌)) (hde y)).trans (hcq y)⟩

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
