module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Isomorphism

/-!
# Descending two markings of a given comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The commuting square may be provided by an isomorphism of arrows. It supplies both endpoint maps and identifies the original comparison after descending the markings.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (P : C ⥤ D) {E : Type v} [Category.{w} E] {F G : D ⥤ E}


/-- Transport the comparison square along an ordinary functor. -/
noncomputable def under_functor {H K : D ⥤ E} {X Y : C ⥤ E} {M : Type*} [Category* M]
    (U : E ⥤ M) (w : X ⟶ Y) (g : H ⟶ K)
    (i : Arrow.mk w ≅ Arrow.mk (Functor.whiskerLeft P g)) :
    Arrow.mk (Functor.whiskerRight w U) ≅
      Arrow.mk (Functor.whiskerLeft P (Functor.whiskerRight g U)) :=
  ((Functor.whiskeringRight C E M).obj U).mapArrow.mapIso i

theorem transfer (r : Reach P) (a : Addition P) {H K : D ⥤ E} {X Y : C ⥤ E}
    (f : F ⟶ G) (g : H ⟶ K) (w : X ⟶ Y)
    (s : P ⋙ F ≅ X) (t : Y ≅ P ⋙ G)
    (h : s.hom ≫ w ≫ t.hom = Functor.whiskerLeft P f)
    (i : Arrow.mk w ≅ Arrow.mk (Functor.whiskerLeft P g)) :
    ∃ (l : F ≅ H) (m : K ≅ G), l.hom ≫ g ≫ m.hom = f ∧
      Functor.whiskerLeft P l.hom = s.hom ≫ i.hom.left ∧
      Functor.whiskerLeft P m.hom = i.inv.right ≫ t.hom := by
  refine exists_square P r a f g (s ≪≫ Arrow.leftFunc.mapIso i)
    (Arrow.rightFunc.mapIso i.symm ≪≫ t) ?_
  change (s.hom ≫ i.hom.left) ≫ Functor.whiskerLeft P g ≫ i.inv.right ≫ t.hom = _
  have e : w = i.hom.left ≫ Functor.whiskerLeft P g ≫ i.inv.right := Arrow.iso_w' i.symm
  rw [← h]
  conv_rhs => rw [e]
  simp only [Category.assoc]

end Masullo.Complete.EInfinity.OperatorDescent.Union
