module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Transport

/-!
# Restriction formula for the underlying totalization

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying functor on any
diagram of parameters with small homs is equivalent to the explicit functorial
complex of strings applied to the underlying cochain complexes.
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
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)
local notation "E" => ChainAlgebra.evaluation R

/-- Totalization by the functorial complex of strings. -/
@[expose] def totals : S ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  CategoryTheory.Functor.curry.obj (A ⋙ (E)) ⋙ totalFunctor R J

variable {A} (T : Total A)

theorem Total.alike_strings :
    Alike (nerveMap (W ⋙ totals A) ≫ toSingleton R)
      (raiseNerve W ≫ T.functor ≫ TotalLoc.underlying R) := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨u, hu, a, ha⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R (TotalLoc.endpoint R).2)
  have hη : Alike (replaced R ≫ u) (toSingleton R) := alike_iff_exists.mpr ⟨a, ha⟩
  let c := Indexed.projectionCone (pull W (A ⋙ (E))) ≫ (ihom (nerve C)).map u
  have hl (s : C) : IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) One) := by
    dsimp only [c]
    erw [Category.assoc, CAlgEndpoint.evalAt_natural (K := nerve C) (nerveEquiv.symm s) u,
      ← Category.assoc]
    exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hu _).2
      (Indexed.projectionCone_isLimit _ s)
  have hb : Alike (join.inr _ _ ≫ c) (join.inr _ _ ≫ T.forgetOver W) := by
    dsimp only [c, forgetOver]
    rw [← Category.assoc, strings_over, families_comp, ← Category.assoc, T.along]
    exact (hη.families _).trans (after_forget W A)
  have hp : Alike (apexFunctor c) (nerveMap (W ⋙ totals A) ≫ toSingleton R) := by
    dsimp only [c]
    rw [apexFunctor_map]
    refine ((strings_point W (A ⋙ (E))).post u).trans ?_
    rw [Category.assoc]
    exact hη.pre _
  rw [← T.forgetOver_point W]
  exact hp.symm.trans (alike_at_apex hl (T.forgetOver_limit W) hb)

end Masullo.Complete.EInfinity.CechLimit
