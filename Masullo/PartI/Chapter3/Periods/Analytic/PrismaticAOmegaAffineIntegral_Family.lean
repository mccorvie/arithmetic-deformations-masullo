module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Envelopes

/-!
# The integral comparison in families of very small algebras

Paper: Complete I.3.5.3.1–2, pp. 102–104. Construct a natural transformation of ordinary derived diagrams on every category of very small algebras. This makes no assertion about the derived category of diagrams.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

open CategoryTheory Masullo.Complete.EInfinity.BEPeriods
open TauCeti EnlargedKummer IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
local notation "B" => QBase.period c

open DirectComparison GlobalComparison PullbackClosure FormalLeg.PushComposition
attribute [local instance] IntegralQPeriod.modelNonunit
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

open InvertMu
attribute [local instance] frameModelNonunit
local notation "loc" => invertMu (periodMu c)


/-- Formal sections with the unconditional composition and identity proofs. -/
@[expose] def formalFunctor :
    smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)) where
  obj E := formalSections c (smoothModel c E)
  map {E E'} f := formalSections_pullback c (smoothModel c E') (smoothModel c E)
    (smoothModelMap c f) (smoothModelMap_over c f)
  map_id := FormalLeg.smooth_pullback_id_unconditional c
  map_comp := FormalLeg.smooth_pullback_comp_unconditional c

variable {J : Type*} [Category* J] (V : J ⥤ smoothZ.FullSubcategory)

/-- On any family of very small algebras, arbitrary frames give a natural map. -/
@[expose] def family (H : ∀ j, VerySmallFrame (V.obj j).obj) :
    V ⋙ qSections (.period c) ⟶ V ⋙ formalFunctor c where
  app j := chartMap c (H j)
  naturality i j a := chartMap_natural c (V.map a) (H i) (H j)

theorem family_app (H : ∀ j, VerySmallFrame (V.obj j).obj) (i : J)
    (K : VerySmallFrame (V.obj i).obj) :
    (family c V H).app i = chartMap c K :=
  chartMap_independent c (H i) K

theorem family_independent (H K : ∀ j, VerySmallFrame (V.obj j).obj) :
    family c V H = family c V K :=
  NatTrans.ext (funext fun j => family_app c V H j (K j))

theorem family_reindex {I : Type*} [Category* I] (U : I ⥤ J)
    (H : ∀ j, VerySmallFrame (V.obj j).obj)
    (K : ∀ i, VerySmallFrame ((U ⋙ V).obj i).obj) :
    CategoryTheory.Functor.whiskerLeft U (family c V H) = family c (U ⋙ V) K :=
  NatTrans.ext (funext fun i => family_app c V H (U.obj i) (K i))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
