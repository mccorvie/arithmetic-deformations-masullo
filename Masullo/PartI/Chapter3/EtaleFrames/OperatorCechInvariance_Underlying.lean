module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Rows

/-!
# Underlying complexes after restriction of parameters

Paper: Complete I.3.5.3.1, pp. 102–103. The arity-one comparison applies
to the whole family after changing indexing universes. In particular it keeps
every transition between the parameters.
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

local notation "E" => ChainAlgebra.evaluation R
local notation "U" => TotalLoc.underlying R

theorem restrict_family :
    family A ≫ (pre (raiseNerve W)).app (D₀).obj ≫ (ihom (nerve C)).map (U) =
      curry ((raiseNerve W ▷ nerve (ULift.{1} J) ≫ pair S J ≫ nerveMap A) ≫ (Al) ≫ (U)) := by
  rw [family, ← Category.assoc, curry_pre_app, ← curry_natural_right]
  simp only [Category.assoc]

theorem after_forget :
    Alike (families (lifted W (A ⋙ (E))) (toSingleton R))
      (family A ≫ (pre (raiseNerve W)).app (D₀).obj ≫ (ihom (nerve C)).map (U)) := by
  have := TotalLoc.quasicategory_singleton R
  rw [restrict_family, families, paired]
  have h := (alike_iff_exists.mpr (OperatorSingleton.singleton R)).pre
    (raiseNerve W ▷ nerve (ULift.{1} J) ≫ pair S J ≫ nerveMap A)
  apply Alike.curried
  simp only [Category.assoc] at h ⊢
  exact h

end Masullo.Complete.EInfinity.CechLimit
