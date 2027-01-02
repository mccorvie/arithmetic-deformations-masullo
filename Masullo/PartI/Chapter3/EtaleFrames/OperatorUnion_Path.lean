module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Descent

/-!
# Lifting strings with prescribed incoming arrows

The successive targets can be chosen independently, provided every base arrow lifts from each object above its source.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- Enough choices for lifting strings. No compatibility with composition is required. -/
structure Reach : Prop where
  start (d : D) : ∃ x : C, Nonempty (P.obj x ⟶ d)
  step (x : C) (d : D) (u : P.obj x ⟶ d) :
    ∃ y : C, ∃ f : x ⟶ y, ∃ e : P.obj y = d, P.map f = u ≫ eqToHom e.symm

theorem lift_from (r : Reach P) {n : ℕ} (d : ComposableArrows D n)
    (x : C) (u : P.obj x ⟶ d.left) :
    ∃ y : ComposableArrows C n, ∃ f : x ⟶ y.left, ∃ e : y ⋙ P = d,
      P.map f = u ≫ eqToHom (CategoryTheory.Functor.congr_obj e.symm 0) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,f,e,h⟩ := r.step x d.left u
    exact ⟨mk₀ y,f,ext₀ e,h⟩
  | succ n ih =>
    obtain ⟨y,f,e,h⟩ := r.step x d.left u
    obtain ⟨z,g,t,w⟩ := ih d.δ₀ y (eqToHom e ≫ d.map' 0 1)
    have q : z.precomp g ⋙ P = d := by
      refine ext_succ e t ?_
      rw [← Category.assoc]
      exact w
    exact ⟨z.precomp g,f,q,h⟩

theorem lift (r : Reach P) {n : ℕ} (d : ComposableArrows D n) :
    ∃ x : Strings P n, x.seq ⋙ P = d := by
  obtain ⟨x,⟨u⟩⟩ := r.start d.left
  obtain ⟨y,_,e,_⟩ := lift_from P r d x u
  exact ⟨⟨y⟩,e⟩

end Masullo.Complete.EInfinity.OperatorDescent.Union
