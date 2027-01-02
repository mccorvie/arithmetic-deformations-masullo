module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_AtVertex
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Pointwise

/-!
# Coherent limits parametrized by an arbitrary small category

Paper: Complete I.3.5.3.1, pp. 102–103. The cones vary coherently in the parameter. At each parameter the diagram and the limiting property are those of the given row.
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

variable (A : S × J ⥤ ChainAlgebra R)

/-- A family of limits in derived algebras, including the chosen cones. -/
structure Total where
  cone : join Δ[0] (nerve (ULift.{1} J)) ⟶ (ihom (nerve S)).obj (D₀).obj
  along : join.inr _ _ ≫ cone = family A
  limits : ∀ s, IsLimitCone (cone ≫ evalAt s (D₀).obj)

theorem exists_total : Nonempty (Total A) := by
  have := (D₀).property
  have h : ∀ s, Admits (family A ≫ evalAt s (D₀).obj) := by
    intro s
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective s
    exact at_limit A x
  obtain ⟨c, e, _, hl⟩ := exists_isLimitCone_of_evalAt_vertex (family A) h
  exact ⟨⟨c, e, hl⟩⟩

end Masullo.Complete.EInfinity.CechLimit
