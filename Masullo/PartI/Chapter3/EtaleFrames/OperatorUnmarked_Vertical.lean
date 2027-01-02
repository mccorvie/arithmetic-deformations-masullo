module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Pair
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Path

/-!
# Independence of lifts in an ordinary diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The marked category admits common extensions over each object. Thus a natural transformation on the pullbacks of two unmarked diagrams gives an unambiguous component at every base object.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (P : C ⥤ D) {E : Type v} [Category.{w} E] {F G : D ⥤ E}

theorem Reach.hits (r : Reach P) (d : D) : ∃ x, P.obj x = d := by
  obtain ⟨x, ⟨u⟩⟩ := r.start d
  obtain ⟨y, _, e, _⟩ := r.step x d u
  exact ⟨y, e⟩

/-- Transport a component through an identification of the underlying object. -/
@[expose] def liftedComponent (t : P ⋙ F ⟶ P ⋙ G) {d : D} (x : C) (e : P.obj x = d) :
    F.obj d ⟶ G.obj d :=
  eqToHom (congrArg F.obj e.symm) ≫ t.app x ≫ eqToHom (congrArg G.obj e)

theorem component_fixed (t : P ⋙ F ⟶ P ⋙ G) {x y : C} (a : x ⟶ y) (ha : OverId P a)
    {d : D} (ex : P.obj x = d) (ey : P.obj y = d) :
    liftedComponent P t x ex = liftedComponent P t y ey := by
  obtain ⟨e, he⟩ := ha
  have h := t.naturality a
  rw [Functor.comp_map, Functor.comp_map, he, eqToHom_map, eqToHom_map] at h
  unfold liftedComponent
  have g := congrArg (fun k => eqToHom (congrArg F.obj ex.symm) ≫ k ≫
    eqToHom (congrArg G.obj ey)) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at g
  exact g.symm

theorem component_common (a : Addition P) (t : P ⋙ F ⟶ P ⋙ G) {d : D} {x y : C}
    (ex : P.obj x = d) (ey : P.obj y = d) :
    liftedComponent P t x ex = liftedComponent P t y ey := by
  let z := a.pair (ex.trans ey.symm)
  have ez := z.left.choose.symm.trans ex
  exact (component_fixed P t z.l z.left ex ez).trans (component_fixed P t z.r z.right ey ez).symm

end Masullo.Complete.EInfinity.OperatorDescent.Union
