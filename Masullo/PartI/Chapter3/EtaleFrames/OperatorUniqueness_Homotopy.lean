module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUniqueness_Core

/-!
# Vertical comparison of the entire spaces of strings

Paper: Complete I.3.5.3.1, pp. 102–103. An invertible transformation between relative diagrams gives a homotopy compatible with all restrictions in the simplicial direction.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

namespace Strings
variable {n m : ℕ}

variable {Q : SSet.{u}} [Quasicategory Q] {F G : nerve C ⟶ Q}

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- Restrict the given edge over every simultaneous string. -/
@[expose] def relative_path (hF : Inverts P F) (hG : Inverts P G)
    (e : Edge point(F) point(G)) (he : e.IsEquivalence) (n : ℕ) :
    nerve (Strings P n) ⊗ Δ[1] ⟶ ((ihom Δ[n]).obj Q).core.toSSet :=
  Subcomplex.lift _ (restricted_core (evaluate P n) e he
    (range_core P F hF n) (range_core P G hG n))

theorem relative_path_ι (hF : Inverts P F) (hG : Inverts P G)
    (e : Edge point(F) point(G)) (he : e.IsEquivalence) (n : ℕ) :
    relative_path P hF hG e he n ≫ ((ihom Δ[n]).obj Q).core.ι =
      restrictedPath (evaluate P n) e := Subcomplex.lift_ι _ _

theorem relative_natural (hF : Inverts P F) (hG : Inverts P G)
    (e : Edge point(F) point(G)) (he : e.IsEquivalence) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (reindex P (SimplexCategory.toCat.map f).toFunctor) ▷ Δ[1] ≫
      relative_path P hF hG e he m =
    relative_path P hF hG e he n ≫ res Q (stdSimplex.map f) := by
  apply (cancel_mono ((ihom Δ[m]).obj Q).core.ι).mp
  rw [Category.assoc, relative_path_ι, Category.assoc, res, core.map_ι,
    ← Category.assoc (relative_path _ _ _ _ _ _), relative_path_ι]
  exact path_horizontal _ _ _ _ (evaluate_horizontal P f) e

/-- A homotopy on the simplicial spaces of relative strings. -/
@[expose] def relative_homotopy (hF : Inverts P F) (hG : Inverts P G)
    (e : Edge point(F) point(G)) (he : e.IsEquivalence) :
    Vertical (relative P F hF) (relative P G hG) where
  app t := relative_path P hF hG e he t.unop.len
  atZero t := by
    apply (cancel_mono ((ihom (stdSimplex.obj t.unop)).obj Q).core.ι).mp
    erw [Category.assoc, relative_path_ι, restricted_zero]
    exact (value_ι P F hF _).symm
  atOne t := by
    apply (cancel_mono ((ihom (stdSimplex.obj t.unop)).obj Q).core.ι).mp
    erw [Category.assoc, relative_path_ι, restricted_one]
    exact (value_ι P G hG _).symm
  natural f := relative_natural P hF hG e he f.unop

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
