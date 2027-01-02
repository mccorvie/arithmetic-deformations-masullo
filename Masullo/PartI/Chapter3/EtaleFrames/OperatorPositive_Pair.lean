module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Reach

/-!
# A pair above each arity

The two vertical inclusions jointly determine a map of labelled tuples.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent


/-- Combine tuples in the same fibre of the arity projection. -/
@[expose] def pair {x y : positive.FullSubcategory} (e : arity.obj x = arity.obj y) :
    Union.Pair arity x y := by
  obtain ⟨⟨m,X⟩,hx⟩ := x
  obtain ⟨⟨n,Y⟩,hy⟩ := y
  change m = n at e
  subst n
  exact
    { obj := paired (m := m) X Y hx
      l := ObjectProperty.homMk ((ι Label m).map (Label.lside X Y))
      r := ObjectProperty.homMk ((ι Label m).map (Label.rside X Y))
      left := ⟨rfl,rfl⟩
      right := ⟨rfl,rfl⟩
      joint := by
        rintro ⟨⟨k,Z⟩,hz⟩ f g hl hr
        apply ObjectProperty.hom_ext
        exact pair_joint (m := m) (n := k) (X := X) (X' := Y) (Y := Z) f.hom g.hom
          (congrArg positive.ι.map hl)
          (congrArg positive.ι.map hr) }

end Masullo.Complete.EInfinity.OperatorLabels
