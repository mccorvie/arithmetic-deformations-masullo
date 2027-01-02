module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Factors

/-!
# The algebra for a singleton covering

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Use the algebra of sections on the unique member with its actual restriction map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  (F : Dᵒᵖ ⥤ CommRingCat.{1})

variable [Subsingleton E.I₀] (i : E.I₀)

local notation "R" => F.obj (op U)
local notation "S" => F.obj (op (E.X i))

/-- Restriction along the single covering arrow. -/
@[expose, instance_reducible] def memberAlgebra : Algebra (R) (S) :=
  (F.map (E.f i).op).hom.toAlgebra

attribute [local instance] memberAlgebra

/-- All projections use the same member. -/
@[expose] def singletonAlgebra : CoverAlgebra E F (S) where
  atIndex j := (F.map (eqToHom (congrArg E.X (Subsingleton.elim j i))).op).hom
  overBase j r := by
    obtain rfl : j = i := Subsingleton.elim j i
    rw [eqToHom_refl, op_id, F.map_id]
    rfl

theorem singletonAlgebra_at (x : S) :
    (singletonAlgebra E F i).atIndex i x = x := by
  unfold singletonAlgebra
  change (F.map (eqToHom (congrArg E.X (Subsingleton.elim i i))).op).hom x = x
  rw [eqToHom_refl, op_id, F.map_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
