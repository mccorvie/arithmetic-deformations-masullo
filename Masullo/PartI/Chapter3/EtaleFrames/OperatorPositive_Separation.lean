module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Square

/-!
# Joint detection of operators

Inclusions on each input tuple are jointly epimorphic on operators, including for empty fibres.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent

variable {m n : FinPointed.{1}}
variable {X X' : Fin m.len → Label} {Y Y' : Fin n.len → Label}

theorem pair_joint (f g : (ι Label m).obj (Label.pairs X X') ⟶ (ι Label n).obj Y)
    (l : (ι Label m).map (Label.lside X X') ≫ f = (ι Label m).map (Label.lside X X') ≫ g)
    (r : (ι Label m).map (Label.rside X X') ≫ f = (ι Label m).map (Label.rside X X') ≫ g) :
    f = g := by
  obtain ⟨u,a⟩ := f
  obtain ⟨v,b⟩ := g
  change (ι Label m).map (Label.lside X X') ≫ op (X := Label.pairs X X') (Y := Y) u a =
    (ι Label m).map (Label.lside X X') ≫ op (X := Label.pairs X X') (Y := Y) v b at l
  rw [pre,pre] at l
  have h : u = v := (CategoryOfOperators.Hom.mk.inj l).1
  subst v
  change (ι Label m).map (Label.rside X X') ≫ op (X := Label.pairs X X') (Y := Y) u a =
    (ι Label m).map (Label.rside X X') ≫ op (X := Label.pairs X X') (Y := Y) u b at r
  rw [pre,pre] at r
  apply congrArg (op (X := Label.pairs X X') (Y := Y) u)
  funext j
  exact Label.split_joint X X' (u.fiber j) (a j) (b j)
    (congrFun (op_injective u l) j) (congrFun (op_injective u r) j)

end Masullo.Complete.EInfinity.OperatorLabels
