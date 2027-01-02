module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_ParamLift

/-!
# Contraction for families of choices

Each fixed parameter diagram admits the same lift contraction, over its entire arity diagram.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (T : Type u) [SmallCategory T]

theorem contractions_param (r : Reach P) (s : Addition P) (n : ℕ) :
    Nonempty (Strings.Contraction (withParam P T) n) :=
  contractions _ (reach_param P T r) (paramAddition P T s) n

end Masullo.Complete.EInfinity.OperatorDescent.Union
