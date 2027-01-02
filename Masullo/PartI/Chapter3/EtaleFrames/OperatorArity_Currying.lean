module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Vertical

/-!
# Currying the vertical equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. The whole path between the uncurried families lifts to a family of coherent sections, before imposing inertness.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {K X : SSet.{1}}
local notation "B" => nerve (FinPointed : Type 1)
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable (q : X ⟶ B)

/-- The uncurried family of sections. -/
@[expose] def run (f : K ⟶ (inertSections q : SSet)) : B ⊗ K ⟶ X :=
  (ihomOver.homEquiv (f ≫ (inertSections q).ι)).val

theorem run_over (f : K ⟶ (inertSections q : SSet)) :
    run q f ≫ q = fst B K := by
  exact (ihomOver.homEquiv (f ≫ (inertSections q).ι)).property.trans (Category.comp_id _)

theorem run_curry (f : K ⟶ (inertSections q : SSet)) :
    curry (run q f) = f ≫ (inertSections q).ι ≫ (coherentSections q).ι := by
  erw [run, ihomOver.homEquiv_apply_coe, curry_uncurry, Category.assoc]

variable {q} {f g : K ⟶ (inertSections q : SSet)}

theorem path_sections (e : Edge point(run q f) point(run q g))
    (hv : ((ihom (B ⊗ K)).map q).app _ e.edge = (Edge.id point(run q g ≫ q)).edge) :
    Subcomplex.range (restrictedPath (𝟙 (B ⊗ K)) e) ≤ coherentSections q := by
  rw [range_le_ihomOver_iff, restrictedPath, uncurry_curry, Category.assoc, Category.assoc,
    path_over e hv, run_over, Category.comp_id]
  rfl

end Masullo.Complete.EInfinity.OperatorDescent.Arity
