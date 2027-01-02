module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Descent

/-!
# Descent of identifications and commutative squares

Paper: Complete I.3.5.3.1, pp. 102–103. Both endpoint isomorphisms of a comparison descend along the forgetful functor. Their equation after restriction determines the equation over the base, and the endpoint identifications retain their prescribed values.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (P : C ⥤ D) {E : Type v} [Category.{w} E] {F G : D ⥤ E}

theorem exists_iso (r : Reach P) (a : Addition P) (i : P ⋙ F ≅ P ⋙ G) :
    ∃ u : F ≅ G, Functor.whiskerLeft P u.hom = i.hom := by
  obtain ⟨u, hu⟩ := exists_nat P r a i.hom
  have hi : ∀ d, IsIso (u.app d) := by
    intro d
    obtain ⟨x, rfl⟩ := r.hits P d
    rw [show u.app (P.obj x) = i.hom.app x from NatTrans.congr_app hu x]
    exact (i.app x).isIso_hom
  have := NatIso.isIso_of_isIso_app u
  exact ⟨asIso u, hu⟩

theorem exists_square (r : Reach P) (a : Addition P) {H K : D ⥤ E}
    (f : F ⟶ G) (g : H ⟶ K) (i : P ⋙ F ≅ P ⋙ H) (j : P ⋙ K ≅ P ⋙ G)
    (h : i.hom ≫ Functor.whiskerLeft P g ≫ j.hom = Functor.whiskerLeft P f) :
    ∃ (l : F ≅ H) (m : K ≅ G), l.hom ≫ g ≫ m.hom = f ∧
      Functor.whiskerLeft P l.hom = i.hom ∧ Functor.whiskerLeft P m.hom = j.hom := by
  obtain ⟨l, hl⟩ := exists_iso P r a i
  obtain ⟨m, hm⟩ := exists_iso P r a j
  refine ⟨l, m, nat_eq P r ?_, hl, hm⟩
  rw [← h, ← hl, ← hm]
  rfl

end Masullo.Complete.EInfinity.OperatorDescent.Union
