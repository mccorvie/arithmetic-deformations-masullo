module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Verticals

/-!
# Extending natural transformations by zero

Paper: Complete I.3.5.3.1, pp. 102–103. The terminal value of the target determines all components and
compatibilities outside the original category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty.Boundary

open CategoryTheory CategoryTheory.Limits WithTerminal

variable {C : Type*} [Category* C] {E : Type*} [Category* E]
  {F G : WithTerminal C ⥤ E}

theorem restrict_injective (k : IsZero (G.obj .star)) {u v : F ⟶ G}
    (h : Functor.whiskerLeft incl u = Functor.whiskerLeft incl v) : u = v := by
  apply NatTrans.ext
  funext X
  cases X with
  | of x => exact NatTrans.congr_app h x
  | star => exact k.eq_of_tgt _ _

/-- Extend using the unique map at the terminal chart. -/
@[expose] def fill (k : IsZero (G.obj .star)) (u : incl ⋙ F ⟶ incl ⋙ G) : F ⟶ G where
  app X := match X with
    | of x => u.app x
    | .star => k.isTerminal.from _
  naturality X Y f := by
    cases Y with
    | star => exact k.eq_of_tgt _ _
    | of y =>
      cases X with
      | star => exact (false_of_from_star f).elim
      | of x => exact u.naturality (down f)

theorem fill_restrict (k : IsZero (G.obj .star)) (u : incl ⋙ F ⟶ incl ⋙ G) :
    Functor.whiskerLeft incl (fill k u) = u := rfl

theorem fill_isIso (k : IsZero (G.obj .star)) (h : IsZero (F.obj .star))
    (u : incl ⋙ F ⟶ incl ⋙ G) [IsIso u] : IsIso (fill k u) := by
  have : ∀ X, IsIso ((fill k u).app X) := by
    rintro (x | _)
    · exact NatIso.isIso_app_of_isIso u x
    · exact h.isIso k _
  exact NatIso.isIso_of_isIso_app _

end Masullo.Complete.EInfinity.OperatorEmpty.Boundary
