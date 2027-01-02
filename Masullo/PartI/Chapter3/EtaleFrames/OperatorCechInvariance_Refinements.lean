module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Detect

/-!
# Independence of refinements as a test on complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The test on strict complexes
works for every system of coherent limit cones for the given diagram of algebras.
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

open OperatorDescent
variable {B : Type 1} [SmallCategory B] (P : S ⥤ B)

/-- Refinements induce quasi-isomorphisms on the unmodified complexes of strings. -/
@[expose] def Stable : Prop :=
  ∀ ⦃x y : S⦄ (f : x ⟶ y), OverId P f →
    QuasiIso (System.limMap (System.homOfNatTrans ((cochains A).map f)))

theorem stable_iff :
    Stable A P ↔ ∀ ⦃x y : S⦄ (f : x ⟶ y), OverId P f → QuasiIso ((totals A).map f) := by
  constructor
  · exact fun h _ _ f hf => (strict_iff ((cochains A).map f)).mpr (h f hf)
  · exact fun h _ _ f hf => (strict_iff ((cochains A).map f)).mp (h f hf)

variable {A P}

theorem Total.stable (T : Total A) (h : Stable A P) : Strings.Inverts P T.functor :=
  fun _ _ f hf => T.invert f ((stable_iff A P).mp h f hf)

end Masullo.Complete.EInfinity.CechLimit
