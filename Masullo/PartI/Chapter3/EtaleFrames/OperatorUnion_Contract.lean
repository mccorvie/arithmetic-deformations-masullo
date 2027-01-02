module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Diagram

/-!
# A common target for diagrams of strings

Each pair of diagrams over the same base string at each object admits a common target in the lift category.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {n : ℕ} {K : Type u} [SmallCategory K] (F G : K ⥤ Strings P n)

/-- Combine two families of lifts of the same family of base strings. -/
@[expose] def alongside (h : ∀ i, (F.obj i).seq ⋙ P = (G.obj i).seq ⋙ P) :
    K ⥤ Strings P n where
  obj i := pairString P s _ _ (h i)
  map {i j} a := pairMap P s (h i) (h j) (F.map a) (G.map a)
  map_id i := by
    apply joint P s (h i)
    · rw [pairMap_l,F.map_id,Category.id_comp,Category.comp_id]
    · rw [pairMap_r,G.map_id,Category.id_comp,Category.comp_id]
  map_comp {i j k} a b := by
    apply joint P s (h i)
    · rw [pairMap_l,← Category.assoc,pairMap_l,Category.assoc,pairMap_l,F.map_comp,
        Category.assoc]
    · rw [pairMap_r,← Category.assoc,pairMap_r,Category.assoc,pairMap_r,G.map_comp,
        Category.assoc]

include s in
theorem link (h : ∀ i, (F.obj i).seq ⋙ P = (G.obj i).seq ⋙ P) : Linked F G := by
  let l : F ⟶ alongside P s F G h :=
    { app := fun i => inl P s _ _ (h i)
      naturality := fun i j a => (pairMap_l P s (h i) (h j) (F.map a) (G.map a)).symm }
  let r : G ⟶ alongside P s F G h :=
    { app := fun i => inr P s _ _ (h i)
      naturality := fun i j a => (pairMap_r P s (h i) (h j) (F.map a) (G.map a)).symm }
  exact (Linked.of_arrow l).trans (Linked.of_arrow r).symm

end Masullo.Complete.EInfinity.OperatorDescent.Union
