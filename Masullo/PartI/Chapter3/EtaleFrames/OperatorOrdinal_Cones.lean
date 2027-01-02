module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Index
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsStrict
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization

/-!
# Simultaneous cones on the nerve

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The ordinary structure maps give a cone on the entire nerve of parameters, preserving the vertex and the full restricted family.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits

attribute [local instance] CategoryTheory.uliftCategory

variable {J : Type} [Category.{0} J]
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]

open SSet Opposite CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

variable {U : A ⥤ B} {V : A ⥤ J ⥤ B}
  (t : U ⋙ Functor.const J ⟶ V) {X : SSet.{1}} (p : nerve B ⟶ X)

local notation "K" => (ULift J : Type 1)
local notation "D" => (ULift.downFunctor : K ⥤ J)

/-- Every parameter at once, in the internal mapping object. -/
@[expose] def cones : join Δ[0] (nerve K) ⟶ (ihom (nerve A)).obj X :=
  RowLimit.strict (index J) (indexCone J) ≫ families (extendFamily t) p

theorem cones_apex : apexFunctor (cones t p) = nerveMap U ≫ p := by
  erw [apexFunctor, cones, apex_comp, apex, RowLimit.strict_left, SSet.yonedaEquiv_const,
    families_vertex, at_star, Equiv.apply_symm_apply]

theorem cones_at (a : A) :
    cones t p ≫ evalAt (nerveEquiv.symm a) X =
      RowLimit.strict (index J) (indexCone J) ≫ nerveMap ((extendFamily t).obj a) ≫ p := by
  rw [cones, Category.assoc, families_at]

theorem cones_over :
    join.inr _ _ ≫ cones t p =
      families (V ⋙ (Functor.whiskeringLeft _ _ _).obj D) p := by
  rw [cones, ← Category.assoc, RowLimit.strict_right, families, families, ← curry_natural_left]
  rfl

end Masullo.Complete.EInfinity.OperatorOrdinal
