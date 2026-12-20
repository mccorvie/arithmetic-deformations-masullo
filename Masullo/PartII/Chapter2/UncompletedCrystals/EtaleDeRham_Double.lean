module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Order.Fin.Basic

/-! # Doubling a simplex

The ordinal sum of two copies of the same simplex provides two natural
inclusions. Either block can be assigned its own list of lifts.
-/

namespace Masullo.PartII.Chapter2.Double
open CategoryTheory CategoryTheory.Limits
variable {a b c : SimplexCategory}

@[expose] public def two (a : SimplexCategory) := SimplexCategory.mk (a.len+1+a.len)

@[expose] public def incl (a : SimplexCategory) (s : WalkingPair) : a ⟶ two a :=
  match s with
  | .left => SimplexCategory.Hom.mk ⟨Fin.castAdd (a.len+1), fun _ _ h => h⟩
  | .right => SimplexCategory.Hom.mk ⟨Fin.natAdd (a.len+1), fun _ _ h =>
    (Fin.natAdd_le_natAdd_iff _).mpr h⟩

@[expose] public def both {Z : Type*} (a : SimplexCategory)
    (f : WalkingPair → Fin (a.len+1) → Z) : Fin ((two a).len+1) → Z :=
  Fin.addCases (m := a.len+1) (n := a.len+1) (f .left) (f .right)

public theorem both_incl {Z : Type*} (a : SimplexCategory)
    (f : WalkingPair → Fin (a.len+1) → Z) (s : WalkingPair) (i : Fin (a.len+1)) :
    both a f ((incl a s).toOrderHom i) = f s i := by
  cases s
  · exact Fin.addCases_left _
  · exact Fin.addCases_right _

public theorem cases_incl (a : SimplexCategory) (i : Fin ((two a).len+1)) :
    ∃ s j, (incl a s).toOrderHom j = i :=
  Fin.addCases (m := a.len+1) (n := a.len+1)
    (motive := fun i => ∃ s j, (incl a s).toOrderHom j = i)
    (fun j => ⟨.left,j,rfl⟩) (fun j => ⟨.right,j,rfl⟩) i

@[expose] public def twice (θ : a ⟶ b) : two a ⟶ two b :=
  SimplexCategory.Hom.mk ⟨both a (fun s i => (incl b s).toOrderHom (θ.toOrderHom i)), by
    intro i j hij
    obtain ⟨s,i,rfl⟩ := cases_incl a i
    obtain ⟨t,j,rfl⟩ := cases_incl a j
    rw [both_incl,both_incl]
    cases s <;> cases t
    · exact (incl b .left).toOrderHom.monotone (θ.toOrderHom.monotone (show i ≤ j from hij))
    · change (θ.toOrderHom i).val ≤ b.len+1 + (θ.toOrderHom j).val
      omega
    · change a.len+1 + i.val ≤ j.val at hij
      omega
    · have he : Fin.natAdd (a.len+1) i ≤ Fin.natAdd (a.len+1) j := hij
      exact (incl b .right).toOrderHom.monotone
        (θ.toOrderHom.monotone ((Fin.natAdd_le_natAdd_iff _).mp he))⟩

public theorem twice_incl (θ : a ⟶ b) (s : WalkingPair) (i : Fin (a.len+1)) :
    (twice θ).toOrderHom ((incl a s).toOrderHom i) =
      (incl b s).toOrderHom (θ.toOrderHom i) :=
  both_incl a (fun s i => (incl b s).toOrderHom (θ.toOrderHom i)) s i

@[expose] public def pair : SimplexCategory ⥤ SimplexCategory where
  obj := two
  map g := twice g
  map_id a := by
    apply SimplexCategory.Hom.ext
    ext i : 2
    obtain ⟨s,j,rfl⟩ := cases_incl a i
    exact twice_incl (𝟙 a) s j
  map_comp {a b c} g h := by
    apply SimplexCategory.Hom.ext
    ext i : 2
    obtain ⟨s,j,rfl⟩ := cases_incl a i
    exact (twice_incl (g ≫ h) s j).trans ((congrArg (twice h).toOrderHom
      (twice_incl g s j)).trans (twice_incl h s _)).symm

@[expose] public def side (s : WalkingPair) : 𝟭 SimplexCategory ⟶ pair where
  app a := incl a s
  naturality a b g := by
    apply SimplexCategory.Hom.ext
    ext i : 2
    exact (twice_incl g s i).symm

end Masullo.PartII.Chapter2.Double
