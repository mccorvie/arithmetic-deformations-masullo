module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInitialCover
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalAlgebra

/-!
# The two period equivalences on all smooth algebras

Paper: Complete I.3.5.3.1, pp. 102–103. The universal perfectoid covering
calculation supplies the analytic premise of the coherent triangle.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Masullo.Complete.EInfinity
open Masullo.ADII.Higher SSet AlgebraRoof.Family CechLimit OperatorDescent
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "readM" => Marked.readModules c
local notation "mark" h:max => AtlasOpens.targetMarking c h

local notation "P" => Atlas.projection
local notation "L" => ULiftHom.down

open OperatorSingleton Strings SSet.HomotopyCategory

local notation "H₀" => Marked.coverCriterion c

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The two module comparisons
and their composite lift together to equivalences of derived commutative
algebras on smooth rings. The restrictions along the atlas projection are
the given envelope and Witt evaluations. -/
theorem integral_period_algebra_comparisons :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
      (e : Arrow.mk (strictComparison c) ≅
        Arrow.mk (Functor.whiskerLeft P (smoothComparison c t)))
      (o : commonTotal c ≅ P ⋙ read U ⋙ (readM))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (readM))
      (y : L ⋙ taylorOverPeriod c ≅ read t.descent.source ⋙ (readM))
      (z : read t.descent.target ⋙ (readM) ≅ L ⋙ F₀),
      Rows.Joint t i j ∧ i.IsEquivalence ∧ t.descent.arrow.IsEquivalence ∧ j.IsEquivalence ∧
      homMk i ≫ homMk t.descent.arrow = homMk j ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c i) =
        (envelopeInclusion c).hom ≫ e.hom.left ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c j) = wittEvaluation c ≫ e.hom.right ∧
      Functor.whiskerLeft P x.hom = (habiroMarking c).hom ≫ o.hom ∧
      Functor.whiskerLeft P y.hom = (taylorMarking c).hom ≫ e.hom.left ∧
      Functor.whiskerLeft P z.hom = e.inv.right ≫ (mark H₀).hom ∧
      x.hom ≫ periodModules c i = Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom ∧
      y.hom ≫ smoothComparison c t ≫ z.hom = Functor.whiskerLeft L (secondPeriod c H₀).hom ∧
      x.hom ≫ periodModules c j ≫ z.hom = Functor.whiskerLeft L (habiroPeriod c H₀).hom :=
  period_algebra_comparisons c (Marked.coverCriterion c)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
