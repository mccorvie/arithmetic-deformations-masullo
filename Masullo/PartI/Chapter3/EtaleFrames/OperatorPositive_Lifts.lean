module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive_Pair

/-!
# Extending arrows over a common pointed map

The operation on the sum is the ordered disjoint union on every output.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorLabels

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators

open OperatorDescent


/-- The pair of positive tuples extends arbitrary pairs of arrows over a common base map. -/
def addition : Union.Addition arity where
  pair := pair
  lift := by
    rintro ⟨⟨m,X⟩,hx⟩ ⟨⟨m',X'⟩,hx'⟩ ⟨⟨n,Y⟩,hy⟩ ⟨⟨n',Y'⟩,hy'⟩ e e' f g h
    change m = m' at e
    change n = n' at e'
    subst m' n'
    change f.hom.base = 𝟙 m ≫ g.hom.base ≫ 𝟙 n at h
    rw [Category.id_comp,Category.comp_id] at h
    obtain ⟨a,ha,hb⟩ := extend (m := m) (n := n) (X := X) (X' := X') (Y := Y) (Y' := Y')
      f.hom g.hom h
    exact ⟨ObjectProperty.homMk a,ObjectProperty.hom_ext positive ha,ObjectProperty.hom_ext positive hb⟩

end Masullo.Complete.EInfinity.OperatorLabels
