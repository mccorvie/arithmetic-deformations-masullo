module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Vertical

/-!
# Full faithfulness of restriction to marked charts

Paper: Complete I.3.5.3.1, pp. 102–103. An arbitrary map in the unmarked category lifts starting at any marking. Apply naturality at a lift and independence at both endpoints. This also detects equality of ordinary transformations.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (P : C ⥤ D) {E : Type v} [Category.{w} E] {F G : D ⥤ E}

theorem component_arrow (r : Reach P) (a : Addition P) (t : P ⋙ F ⟶ P ⋙ G)
    {d d' : D} (f : d ⟶ d') {x y : C} (ex : P.obj x = d) (ey : P.obj y = d') :
    F.map f ≫ liftedComponent P t y ey = liftedComponent P t x ex ≫ G.map f := by
  subst d
  obtain ⟨z, v, ez, hv⟩ := r.step x d' f
  rw [component_common P a t ey ez]
  clear ey
  subst d'
  have h := t.naturality v
  rw [Functor.comp_map, Functor.comp_map, hv] at h
  simpa only [liftedComponent, eqToHom_refl, Category.id_comp, Category.comp_id] using h

theorem nat_eq (r : Reach P) {α β : F ⟶ G}
    (h : Functor.whiskerLeft P α = Functor.whiskerLeft P β) : α = β := by
  ext d
  obtain ⟨x, rfl⟩ := r.hits P d
  exact NatTrans.congr_app h x

theorem exists_nat (r : Reach P) (a : Addition P) (t : P ⋙ F ⟶ P ⋙ G) :
    ∃ α : F ⟶ G, Functor.whiskerLeft P α = t := by
  choose x hx using r.hits P
  let α : F ⟶ G := {
    app d := liftedComponent P t (x d) (hx d)
    naturality i j f := component_arrow P r a t f (hx i) (hx j) }
  refine ⟨α, ?_⟩
  ext y
  change liftedComponent P t (x (P.obj y)) (hx (P.obj y)) = t.app y
  rw [component_common P a t (hx (P.obj y)) (x := x (P.obj y)) (y := y) rfl]
  simp only [liftedComponent, eqToHom_refl, Category.id_comp, Category.comp_id]

end Masullo.Complete.EInfinity.OperatorDescent.Union
