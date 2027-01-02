module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Latching

/-!
# Gluing on a jointly surjective family

Compatibility is tested on simplices of equal image, so no functorial choices of representatives are needed.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

variable {X Y : SSet.{u}}

theorem glue {J : Type*} (K : J → SSet.{u}) (a : ∀ j, K j ⟶ X) (b : ∀ j, K j ⟶ Y)
    (cover : ∀ t (x : X.obj t), ∃ j, ∃ y, (a j).app t y = x)
    (matchOn : ∀ t j k y z, (a j).app t y = (a k).app t z → (b j).app t y = (b k).app t z) :
    ∃ h : X ⟶ Y, ∀ j, a j ≫ h = b j := by
  have hs := cover
  choose j y e using hs
  let g (t) (x : X.obj t) := (b (j t x)).app t (y t x)
  have hg (t) (l : J) (z : (K l).obj t) : g t ((a l).app t z) = (b l).app t z :=
    matchOn t _ _ _ _ (e _ _)
  let h : X ⟶ Y :=
    { app := fun t => ↾(g t)
      naturality := by
        intro s t f
        ext x
        obtain ⟨l,z,rfl⟩ := cover s x
        change g t (X.map f ((a l).app s z)) = Y.map f (g s ((a l).app s z))
        have ea : X.map f ((a l).app s z) = (a l).app t ((K l).map f z) :=
          ConcreteCategory.congr_hom ((a l).naturality f).symm z
        rw [ea,hg,hg]
        exact ConcreteCategory.congr_hom ((b l).naturality f) z }
  exact ⟨h,fun l => by ext t z; exact hg t l z⟩

end Masullo.Complete.EInfinity.OperatorDescent
