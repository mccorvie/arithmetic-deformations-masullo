module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Changes

/-!
# One marking for all vertices and arrows

Paper: Complete I.3.5.3.1, pp. 102–103. The ordinary derived diagram is recovered by a single isomorphism over the product. In particular the marking is natural in every row change.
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

open CategoryTheory.Functor
variable {W : Type} [Category.{0} W]

/-- Apply the ordinary derived localization to all complexes in all rows. -/
@[expose] def derived (R : CommRingCat.{0}) (S : Type 1) [SmallCategory S]
    (J : Type) [Category.{0} J] :
    (S × J ⥤ ChainAlgebra R) ⥤ S ⥤ DerivedCategory (ModuleCat.{0} R) :=
  collect R S J ⋙ (whiskeringRight S _ _).obj DerivedCategory.Q

variable (V : W ⥤ S × J ⥤ ChainAlgebra R) (T : Total (together V))

theorem mark [LocallySmall.{0} S] :
    Nonempty (curry.obj T.values ≅ V ⋙ derived R S J) := by
  have : LocallySmall.{0} (W × S) := by
    constructor
    intro x y
    exact small_of_injective (f := fun f : x ⟶ y => (f.1, f.2))
      (fun _ _ h => Prod.hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨e⟩ := T.reading
  have d := curry.mapIso e
  rw [curry_post, together_totals] at d
  exact ⟨d⟩

end Rows

end Masullo.Complete.EInfinity.CechLimit
