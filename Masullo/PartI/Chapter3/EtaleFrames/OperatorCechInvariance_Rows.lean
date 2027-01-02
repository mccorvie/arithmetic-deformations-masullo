module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Pairing

/-!
# The base of the cone of strings

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the functorial homotopy limit
construction to the restriction of a product diagram of complexes. Its base
diagram is the original family after replacement.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R


open AlgebraTotalization DiscreteResolution
variable {C : Type 1} [Category.{0} C] (W : C ⥤ S)
variable (A : S × J ⥤ ChainAlgebra R)

variable (G : S × J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

theorem strings_over :
    join.inr _ _ ≫ Indexed.projectionCone (pull W G) =
      families (lifted W G) (replaced R) := by
  rw [Indexed.projectionCone_right, families, families, replaced,
    ← Category.assoc, ← Indexed.pairing_map]
  rfl

theorem strings_point :
    Alike (apexFunctor (Indexed.projectionCone (pull W G)))
      (nerveMap (pull W G ⋙ totalFunctor R J) ≫ replaced R) := by
  rw [Indexed.projectionCone_apex]
  exact alike_strict_replaced (pull W G ⋙ totalFunctor R J) fun c =>
    (Diagram.ofFunctor ((pull W G).obj c)).limit.property

end Masullo.Complete.EInfinity.CechLimit
