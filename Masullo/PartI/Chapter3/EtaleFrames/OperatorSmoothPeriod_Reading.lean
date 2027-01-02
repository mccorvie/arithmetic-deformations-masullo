module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Universe

/-!
# The ordinary complex underlying a family of algebra limits

Paper: Complete I.3.5.3.1, pp. 102–103. Compare on the whole parameter category with small hom sets. This retains all maps, including arrows in roofs.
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
variable {C : Type 1} [Category.{0} C] (W : C ⥤ S)

variable {A : S × J ⥤ ChainAlgebra R} (T : Total A)

/-- The unbounded derived diagram underlying the chosen family of limits. -/
@[expose] def Total.values : S ⥤ DerivedCategory (ModuleCat.{0} R) :=
  read T.functor ⋙ AlgebraRoof.forget R


theorem diagrams_alike {X : SSet.{1}} [Quasicategory X] (F : nerve S ⟶ X)
    (G : nerve C ⟶ X) (a : Alike G (raiseNerve W ≫ F)) :
    Nonempty (W ⋙ read F ≅ diagram G) := by
  obtain ⟨e, he⟩ := alike_iff_exists.mp a
  exact ⟨(eqToIso (diagram_raise W F)).symm ≪≫ (diagramIso e he).symm⟩

theorem singleton_over
    (F : nerve S ⟶ (TotalLoc.derivedAlgebras R).obj)
    (G : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (h : Alike (nerveMap G ≫ toSingleton R) (raiseNerve W ≫ F ≫ TotalLoc.underlying R)) :
    Nonempty (W ⋙ read F ⋙ AlgebraRoof.forget R ≅ G ⋙ DerivedCategory.Q) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨d⟩ := diagrams_alike W (F ≫ TotalLoc.underlying R) _ h
  rw [read_post, diagram_pre] at d
  let b := CategoryTheory.Functor.isoWhiskerRight d
    (singletonEquivalence R (TotalLoc.endpoint R).2).functor
  let t := CategoryTheory.Functor.isoWhiskerLeft G (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2)
  exact ⟨b ≪≫ t⟩

theorem Total.reading_over : Nonempty
    (W ⋙ T.values ≅ W ⋙ totals A ⋙ DerivedCategory.Q) := by
  have := TotalLoc.quasicategory_singleton R
  exact singleton_over W T.functor (W ⋙ totals A) (T.alike_strings W)

end Masullo.Complete.EInfinity.CechLimit
