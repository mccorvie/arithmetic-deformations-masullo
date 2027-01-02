module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTransport_Fibres

/-!
# Cancellation on the fibre of a coCartesian family

Paper: Complete I.3.5.5.1, pp. 107–108. For a family of operators over a fixed edge, the triangle in the total category determines the vertical operation uniquely.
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

section Inclusion
variable {W : SSet.{1}} (i : W ⟶ X) {w : X _⦋0⦌} {x y : W _⦋0⦌}

/-- The composite in the total category before cancelling the initial edge. -/
@[expose] def operatorPath (f : Edge w (i.app _ x)) (g : Edge x y) :
    hm w ⟶ hm (i.app (op ⦋0⦌) y) := homMk f ≫ homMk (g.map i)

theorem cancel_inclusion [X.Quasicategory] [Y.IsStrictSegal] [Mono i]
    (p : X ⟶ Y) (t : Y _⦋0⦌)
    (hi : i ≫ p = SSet.const t) (hl : LiftsFaces i p t)
    (f : Edge w (i.app _ x)) (hf : LiftThree p f)
    (g g' : Edge x y) (h : operatorPath i f g = operatorPath i f g') :
    homMk g = homMk g' :=
  vertical_faithful i p t hi hl g g'
    (cancel_vertical p f _ _ hf (vertical_over i p t hi g) (vertical_over i p t hi g') h)
end Inclusion


theorem cancel_operator (K : SSet.{1}) (p : X ⟶ Y) (t : Y _⦋0⦌)
    [InnerFibration p] [((ihom K).obj X).Quasicategory] [((ihom K).obj Y).IsStrictSegal]
    {w : ((ihom K).obj X) _⦋0⦌} {x y : ((ihom K).obj (fiber p t : SSet)) _⦋0⦌}
    (f : Edge w (((ihom K).map (fiber p t).ι).app _ x)) (e : Y _⦋1⦌)
    (he : ((ihom K).map p).app _ f.edge = (curry (snd K Y)).app _ e)
    (hc : ∀ k : K _⦋0⦌, (f.map (evalAt k X)).IsCoCartesian p)
    (g g' : Edge x y)
    (h : operatorPath ((ihom K).map (fiber p t).ι) f g =
      operatorPath ((ihom K).map (fiber p t).ι) f g') :
    homMk g = homMk g' :=
  cancel_inclusion _ _ _ (fibre_over K p t) (fibre_faces K p t)
    f (family_lift_three p f e he hc) g g' h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
