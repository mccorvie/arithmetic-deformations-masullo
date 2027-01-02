module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriodTriangle

/-!
# The completed comparison with formal AΩ

Paper: Complete I.3.5.3.1, pp. 102–103. Read the module maps of the
coherent triangle and the pullback square on each smooth algebra.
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

open Masullo.Complete.Globalisation GlobalComparison PullbackClosure

/-- Paper: Complete I.3.5.3.1, p. 102. The second arrow from the completed
Taylor complex to the derived formal sections of AΩ. -/
@[expose] def taylorToAOmega : taylorOverPeriod c ≅ IntegralLift.formalFunctor c :=
  secondPeriod c (Marked.coverCriterion c)

/-- Paper: Complete I.3.5.3.1, p. 102. The composite with the first equivalence. -/
@[expose] def habiroToAOmega : habiroOverPeriod c ≅ IntegralLift.formalFunctor c :=
  firstComparison c ≪≫ taylorToAOmega c

/-- Paper: Complete I.3.5.3.1, p. 102. Evaluation on a smooth integral algebra. -/
@[expose] def taylorToAOmegaObj (A : smoothZ.FullSubcategory) :
    (taylorOverPeriod c).obj A ≅ formalSections c (smoothModel c A) :=
  (taylorToAOmega c).app A

/-- The actual presentation on marked covers. -/
theorem taylorToAOmega_atlas :
    Functor.whiskerLeft Atlas.underlying (taylorToAOmega c).hom =
      Functor.whiskerLeft Atlas.underlying (taylorQ c).hom ≫
        (qMarking c).hom ≫ strictComparison c ≫
          (AtlasOpens.targetMarking c (Marked.coverCriterion c)).hom :=
  secondPeriod_atlas c (Marked.coverCriterion c)

/-- Paper: Complete I.3.5.3.1, p. 102. The second equivalence is natural
for every morphism of smooth integral algebras, with geometric pullback
on formal sections. -/
theorem taylorToAOmega_natural {A B : smoothZ.FullSubcategory} (f : A ⟶ B) :
    (taylorOverPeriod c).map f ≫ (taylorToAOmegaObj c B).hom =
      (taylorToAOmegaObj c A).hom ≫ formalSections_pullback c
        (smoothModel c B) (smoothModel c A) (smoothModelMap c f) (smoothModelMap_over c f) :=
  secondPeriod_natural c (Marked.coverCriterion c) f

/-- Paper: Complete I.3.5.3.1, p. 102. Naturality of the full comparison. -/
theorem habiroToAOmega_natural {A B : smoothZ.FullSubcategory} (f : A ⟶ B) :
    (habiroOverPeriod c).map f ≫ (habiroToAOmega c).hom.app B =
      (habiroToAOmega c).hom.app A ≫ formalSections_pullback c
        (smoothModel c B) (smoothModel c A) (smoothModelMap c f) (smoothModelMap_over c f) :=
  habiroPeriod_natural c (Marked.coverCriterion c) f

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
