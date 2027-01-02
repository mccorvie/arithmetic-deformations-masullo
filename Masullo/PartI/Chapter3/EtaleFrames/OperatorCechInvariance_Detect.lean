module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Total

/-!
# Detection before injective replacement

Paper: Complete I.3.5.3.1, pp. 102–103. One may verify the quasi-isomorphism
on the explicit complex of strings without any choice of injective models.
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

variable {F G : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem strict_iff (t : F ⟶ G) :
    QuasiIso ((totalFunctor R J).map t) ↔
      QuasiIso (System.limMap (System.homOfNatTrans t)) := by
  have := System.quasiIso_limMap_toReplacement F
  have := System.quasiIso_limMap_toReplacement G
  change QuasiIso (System.limMap (System.replacedArrow t)) ↔ _
  rw [← quasiIso_iff_comp_left (System.limMap (System.toReplacement F)),
    ← System.limMap_toReplacement_natural, quasiIso_iff_comp_right]

theorem pointwise (t : F ⟶ G) (h : ∀ j, QuasiIso (t.app j)) :
    QuasiIso ((totalFunctor R J).map t) :=
  (strict_iff t).mpr (System.quasiIso_limMap _ h)

/-- The strict singleton cochain diagram with the index curried. -/
@[expose] def cochains : S ⥤ J ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  CategoryTheory.Functor.curry.obj (A ⋙ ChainAlgebra.evaluation R)

end Masullo.Complete.EInfinity.CechLimit
