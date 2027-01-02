module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Period

/-!
# The comparison square over the original span

Paper: Complete I.3.5.3.1, pp. 102–103. Record the endpoint identifications induced by the chosen limits and by the equivalence descending the arrow. Any ordinary functor, including change of universe, carries this square to the corresponding square.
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

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

open WalkingSpan
variable {A B C : S × J ⥤ ChainAlgebra R} {K : Type 1} [SmallCategory K]
variable (P : S ⥤ K) (a : C ⟶ A) (b : C ⟶ B)
local notation "V" => CategoryTheory.Limits.span a b
local notation "δ" => derived R S J

open CategoryTheory.Functor
variable (t : Realization P a b)

theorem marked_equation {C : Type*} [Category* C] {s t u v : C}
    (i : s ≅ u) (j : t ≅ v) (f : s ⟶ t) (g : u ⟶ v)
    (h : i.inv ≫ f ≫ j.hom = g) :
    i.symm.hom ≫ f = g ≫ j.symm.hom := by
  rw [Iso.symm_hom, Iso.symm_hom, ← h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The isomorphism of arrows is made from the row markings before descent. -/
@[expose] def markedSquare (ha : Good a) :
    Arrow.mk (ratio a b ha) ≅ Arrow.mk (readOver t.descent.comparison) := by
  refine Arrow.isoMk' _ _ (label t.total t.marks WalkingSpan.left).symm
    (label t.total t.marks WalkingSpan.right).symm ?_
  exact marked_equation _ _ _ _ (t.equation ha)

theorem under (ha : Good a)
    {E : Type*} [Category* E] (U : DerivedCategory (ModuleCat.{0} R) ⥤ E) :
    Nonempty (Arrow.mk (whiskerRight (ratio a b ha) U) ≅
      Arrow.mk (whiskerLeft P (whiskerRight (readOver t.descent.arrow) U))) := by
  obtain ⟨i⟩ := t.descent.square
  exact ⟨Union.under_functor P U (ratio a b ha) (readOver t.descent.arrow)
    (markedSquare P a b t ha ≪≫ i)⟩

end Rows

end Masullo.Complete.EInfinity.CechLimit
