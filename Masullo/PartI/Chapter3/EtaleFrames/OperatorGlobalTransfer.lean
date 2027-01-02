module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Transfer

/-!
# Descent of the three module markings

Paper: Complete I.3.5.3.1, pp. 102–103. Transfer the two comparisons and
their composite along a single isomorphism of the middle arrows.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable {E : Type v} [Category.{w} E]
variable {F G H I J K : D ⥤ E} {X Y Z : C ⥤ E}

/-- Descend the three markings together. Both arrows on the left are compared
with the given strict legs via the same isomorphism on their common source. -/
theorem transfer_triangle (r : Reach P) (a : Addition P)
    (f : F ⟶ G) (g : G ⟶ H) (α : I ⟶ J) (β : J ⟶ K) (γ : I ⟶ K)
    (hα : IsIso α) (ht : α ≫ β = γ)
    (l : X ≅ Y) (m : Y ⟶ Z) (n : X ⟶ Z) (hl : l.hom ≫ m = n)
    (x : P ⋙ F ≅ X) (y : P ⋙ G ≅ Y) (z : Z ≅ P ⋙ H)
    (hf : x.hom ≫ l.hom = Functor.whiskerLeft P f ≫ y.hom)
    (hg : y.hom ≫ m ≫ z.hom = Functor.whiskerLeft P g)
    (i : Arrow.mk m ≅ Arrow.mk (Functor.whiskerLeft P β)) :
    ∃ (o : X ≅ P ⋙ I) (p : F ≅ I) (q : G ≅ J) (s : K ≅ H),
      o.hom ≫ Functor.whiskerLeft P α = l.hom ≫ i.hom.left ∧
      o.hom ≫ Functor.whiskerLeft P γ = n ≫ i.hom.right ∧
      Functor.whiskerLeft P p.hom = x.hom ≫ o.hom ∧
      Functor.whiskerLeft P q.hom = y.hom ≫ i.hom.left ∧
      Functor.whiskerLeft P s.hom = i.inv.right ≫ z.hom ∧
      p.hom ≫ α = f ≫ q.hom ∧ q.hom ≫ β ≫ s.hom = g ∧
      p.hom ≫ γ ≫ s.hom = f ≫ g := by
  obtain ⟨q, s, hq, v, w⟩ := transfer P r a g β m y z hg i
  let o : X ≅ P ⋙ I := l ≪≫ Arrow.leftFunc.mapIso i ≪≫
    Functor.isoWhiskerLeft P (asIso α).symm
  have ho : o.hom ≫ Functor.whiskerLeft P α = l.hom ≫ i.hom.left := by
    change (l.hom ≫ i.hom.left ≫ Functor.whiskerLeft P (inv α)) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp,
      IsIso.inv_hom_id, Functor.whiskerLeft_id']
    exact congrArg (l.hom ≫ ·) (Category.comp_id i.hom.left)
  obtain ⟨p, u⟩ := exists_iso P r a (x ≪≫ o)
  change Functor.whiskerLeft P p.hom = x.hom ≫ o.hom at u
  have hp : p.hom ≫ α = f ≫ q.hom := by
    apply nat_eq P r
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, u, v, Category.assoc, ho,
      ← Category.assoc, hf, Category.assoc]
  refine ⟨o, p, q, s, ho, ?_, u, v, w, hp, hq, ?_⟩
  · have hi : i.hom.left ≫ Functor.whiskerLeft P β = m ≫ i.hom.right := i.hom.w
    rw [← ht, Functor.whiskerLeft_comp, ← Category.assoc, ho, Category.assoc, hi,
      ← Category.assoc, hl]
  · rw [← ht, Category.assoc, ← Category.assoc, hp, Category.assoc, hq]

end Masullo.Complete.EInfinity.OperatorDescent.Union
