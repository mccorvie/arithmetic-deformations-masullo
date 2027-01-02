module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Tensor
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Augment
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Collapse

/-!
# Strict period algebra maps before completion

Paper: Complete I.3.5.3.1, p. 102. Form the tensor products over
the printed coefficient map. Both the Čech augmentation and the
specialization of the period factors are maps of chain algebras.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "R₀" => restrictAlgebras B

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "K" => tensorNerve B
local notation "U" => Factor.allFrames
local notation "Ind" => Atlas × SimplexCategory

variable {I : Type 1} [SmallCategory I] (P : Frames I)

/-- The Taylor algebra obtained by extending every coefficient to A_inf. -/
@[expose] def ordinary : Sm ⥤ ChainAlgebra RW :=
  Affine.commonFunctor ⋙ K ⋙ Rel

@[expose] def samples : I ⥤ ChainAlgebra RW :=
  stages P ⋙ K ⋙ Rel

@[expose] def insertion : samples c P ⟶ P.rings ⋙ ordinary c :=
  Functor.whiskerRight (toCommon P) (K ⋙ Rel)

/-- Simultaneous evaluation at all the uncollapsed period envelopes. -/
@[expose] def specialize : stages P ⋙ K ⟶ P.nerves c where
  app i := liftNerve B ((units c P).app i)
  naturality _ _ f := liftNerve_square B ((units c P).naturality f)

theorem specialize_unit (i : I) :
    Functor.whiskerLeft ((stages P).obj i) (tensorUnit B) ≫
      Functor.whiskerRight ((specialize c P).app i) R₀ = (units c P).app i :=
  liftNerve_unit B _

@[expose] def coefficientMap : samples c P ⟶ P.algebra c :=
  Functor.whiskerRight (specialize c P) (Rel)

@[expose] def ordinaryAugmentation :
    (CategoryTheory.Prod.fst Atlas SimplexCategory ⋙ Atlas.underlying) ⋙ ordinary c ⟶
      terms (Factor.rings ⋙ ordinary c) :=
  augment (ordinary c)

/-- The backwards leg over A_inf. -/
@[expose] def insertRows : terms (samples c U) ⟶ terms (Factor.rings ⋙ ordinary c) :=
  Tuple.transform (insertion c U)

/-- The forwards leg over A_inf. -/
@[expose] def specializeRows : terms (samples c U) ⟶ rows c :=
  Tuple.transform (coefficientMap c U)

/-- On each intersection the composite is exactly the coefficient map
followed by the prescribed collapse of that intersection. -/
theorem specialize_project (D : Ind) (x : Label D) :
    (specializeRows c ≫ toRows c).app D ≫ Tuple.project
      (Factor.charts c ⋙ Marked.Boundary.source c) D x =
    Tuple.project (samples c U) D x ≫
      (coefficientMap c U).app ⟨D,x⟩ ≫ atNode c U ⟨D,x⟩ := by
  exact Category.assoc _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
