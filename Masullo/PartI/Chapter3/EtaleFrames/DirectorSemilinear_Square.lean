module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Lax

/-!
# Extending a square of lax monoidal functors

An ordinary square at each label supplies the parameter part of the
naturality proof for all operators. The operation part uses the
monoidal natural transformation at the target of the parameter arrow.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Functor.LaxMonoidal OperatorLax
open scoped CategoryTheory.Prod

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [SymmetricCategory C] [SymmetricCategory D] [SymmetricCategory E]

variable {F G : C ⥤ D} [F.LaxBraided] [G.LaxBraided]
  {P Q : C ⥤ E} [P.LaxBraided] [Q.LaxBraided]
  (H : D ⥤ E) [H.Braided] (α : F ⟶ G) (β : P ⟶ Q)
  (τ : F ⋙ H ⟶ P) (σ : G ⋙ H ⟶ Q)

theorem entry_square
    (h : ∀ i, H.map (α.app i) ≫ σ.app i = τ.app i ≫ β.app i)
    (X : CategoryOfOperators.{1} C) :
    applyOp H (entry α X) ≫ entry σ X = entry τ X ≫ entry β X := by
  unfold entry
  erw [applyOp_family, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  apply congrArg (ι E X.base).map
  exact funext fun i => h (X.obj i)

theorem operation_square [NatTrans.IsMonoidal σ]
    (h : ∀ i, H.map (α.app i) ≫ σ.app i = τ.app i ≫ β.app i)
    {X Y : CategoryOfOperators.{1} C} (f : X ⟶ Y) :
    applyOp H (entry α X ≫ send G f) ≫ entry σ Y =
      entry τ X ≫ entry β X ≫ send Q f := by
  have hw : applyOp H (entry α X ≫ send G f) =
      applyOp H (entry α X) ≫ applyOp H (send G f) :=
    (AlgebraScalar.operators H).map_comp _ _
  erw [hw, applyOp_send, Category.assoc, entry_natural σ, ← Category.assoc,
    entry_square H α β τ σ h, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
