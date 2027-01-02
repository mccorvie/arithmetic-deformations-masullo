module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Families

/-!
# Equivalence detected on the full arity diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison of uncurried diagrams respects all arities and all changes of parameter. It induces a natural equivalence inside the actual algebra category.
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

variable {C : Type 1} [SmallCategory C]

/-- Write the parameters first on the ordinary category of pairs. -/
@[expose] def order : nerve (C × FinPointed.{1}) ⟶ B ⊗ nerve C :=
  lift (nerveMap (CategoryTheory.Prod.snd _ _)) (nerveMap (CategoryTheory.Prod.fst _ _))

theorem pair_order :
    OperatorRealization.pair ≫ order (C := C) = 𝟙 _ := rfl

/-- The full operator diagram of a family of inert sections. -/
@[expose] def diagram (f : nerve C ⟶ (inertSections q : SSet)) :
    nerve (C × FinPointed.{1}) ⟶ X :=
  order ≫ run q f

theorem diagram_over (f : nerve C ⟶ (inertSections q : SSet)) :
    diagram q f ≫ q = nerveMap (CategoryTheory.Prod.snd C FinPointed.{1}) := by
  rw [diagram, Category.assoc, run_over, order, lift_fst]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Detect equivalences of families of
algebras by restricting their operadic diagrams to contractible auxiliary choices. -/
theorem detect [InnerFibration q] {D : Type 1} [SmallCategory D] (P : D ⥤ C × FinPointed.{1})
    (hc : ∀ n : ℕ, Nonempty (Strings.Contraction P n))
    (f g : nerve C ⟶ (inertSections q : SSet))
    (h : Equivalent X (nerveMap P ≫ diagram q f) (nerveMap P ≫ diagram q g)) :
    Equivalent (inertSections q : SSet) f g := by
  have := quasicategory_of_innerFibration q
  have k := (over_base q _ _ (diagram_over q f) (diagram_over q g)
    (Strings.detect_equivalence P hc h)).pre OperatorRealization.pair
  rw [diagram, diagram, ← Category.assoc, ← Category.assoc, pair_order, Category.id_comp,
    Category.id_comp] at k
  exact detect_vertical q f g k

end Masullo.Complete.EInfinity.OperatorDescent.Arity
