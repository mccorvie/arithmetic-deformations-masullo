module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Param

/-!
# Adding in the indexing fibre

Take the first parameter as the common parameter, transporting the second one by the supplied equality.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (T : Type u) [SmallCategory T]

variable (s : Addition P)

/-- Two diagrams over the same parameter and arity have a pair with that parameter. -/
@[expose] def pairParam {x y : T × C}
    (e : (withParam P T).obj x = (withParam P T).obj y) : Pair (withParam P T) x y where
  obj := (x.1,(s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).obj)
  l := (𝟙 x.1,(s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).l)
  r := (eqToHom (congrArg (@Prod.fst T D) e.symm),
    (s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).r)
  left := vertical_param P T rfl (s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).left
  right := vertical_param P T (congrArg (@Prod.fst T D) e.symm)
    (s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).right
  joint f g hl hr := by
    apply CategoryTheory.Prod.hom_ext
    · exact (Category.id_comp f.1).symm.trans
        ((congrArg Prod.fst hl).trans (Category.id_comp g.1))
    · exact (s.pair (x := x.2) (y := y.2) (congrArg Prod.snd e)).joint _ _
        (congrArg Prod.snd hl) (congrArg Prod.snd hr)

end Masullo.Complete.EInfinity.OperatorDescent.Union
