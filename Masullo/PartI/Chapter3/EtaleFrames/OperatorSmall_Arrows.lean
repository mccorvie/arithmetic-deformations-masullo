module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Restrict

/-!
# Transporting an identified arrow along a functor

Paper: Complete I.3.5.3.1, pp. 102–103. Both endpoint identifications are prescribed before the
equation for the comparison. Only transport along the equality of
restricted arrows is inserted.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty.Boundary

open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F G X Y : D ⥤ E} {U V A B : C ⥤ E} (P : C ⥤ D)

theorem under_restriction {K : Type*} [Category* K] (T : E ⥤ K)
    (w : A ⟶ B) (g : F ⟶ G)
    (h : Arrow.mk w = Arrow.mk (Functor.whiskerLeft P g)) :
    Arrow.mk (Functor.whiskerRight w T) =
      Arrow.mk (Functor.whiskerLeft P (Functor.whiskerRight g T)) :=
  congrArg (((Functor.whiskeringRight C E K).obj T).mapArrow.obj) h

theorem restrict_square (w : A ⟶ B) (g : F ⟶ G) (t : X ⟶ Y) (u : U ⟶ V)
    (l : X ≅ F) (m : G ≅ Y) (s : U ≅ P ⋙ X) (b : P ⋙ Y ≅ V)
    (h : l.hom ≫ g ≫ m.hom = t) (k : s.hom ≫ Functor.whiskerLeft P t ≫ b.hom = u)
    (hw : Arrow.mk w = Arrow.mk (Functor.whiskerLeft P g)) :
    ∃ (d : U ≅ A) (e : B ≅ V), d.hom ≫ w ≫ e.hom = u ∧
      d.hom = s.hom ≫ Functor.whiskerLeft P l.hom ≫ (eqToIso hw).inv.left ∧
      e.hom = (eqToIso hw).hom.right ≫ Functor.whiskerLeft P m.hom ≫ b.hom := by
  let i := eqToIso hw
  refine ⟨s ≪≫ Functor.isoWhiskerLeft P l ≪≫ Arrow.leftFunc.mapIso i.symm,
    Arrow.rightFunc.mapIso i ≪≫ Functor.isoWhiskerLeft P m ≪≫ b, ?_, rfl, rfl⟩
  change (s.hom ≫ Functor.whiskerLeft P l.hom ≫ i.inv.left) ≫
    w ≫ i.hom.right ≫ Functor.whiskerLeft P m.hom ≫ b.hom = u
  have hw' : Functor.whiskerLeft P g = i.inv.left ≫ w ≫ i.hom.right := Arrow.iso_w' i
  rw [← h, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, hw'] at k
  simp only [Category.assoc] at k ⊢
  exact k

end Masullo.Complete.EInfinity.OperatorEmpty.Boundary
