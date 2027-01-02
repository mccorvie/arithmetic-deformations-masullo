module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Adjoint
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Model
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Pinned
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Precision
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Read
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Recognition
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Third

/-!
# Algebra sources of the integral period triangle

Paper: Complete I.3.5.3.1, pp. 102–103, I.3.5.1.1, p. 98 and
I.1.6.4.3, p. 46.

The coefficient maps give the source edges `expansionEdge`, `absoluteEdge`
and `habiroEdge` before passing to the period category. The two units
there are obtained by the Čech fraction on the atlas. The model records
the presentation of both derived completions on arity one and their
equivalences to the original joint triangle. The unit square is
checked at each pair of finite precisions. For an independent model
of scalar extension, apply `Compares.triangle` to the comparison field.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open Principal Principal.Tuple Masullo.ADII.Scholze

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

open ToricNerve.BlockEvaluation
attribute [local instance] blockEvalNonunit blockEvalComplete

local notation "b" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The simultaneous geometric
model, the completion units at both source vertices and the original
joint simplex. The ordinary scalar extension input for the comparison
with an independent pair of completed functors is isolated in `ScalarMaps`.
The divided Witt algebra and all the atlas marking equations are retained. -/
theorem period_sources :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
      (a : Edge pt(ordinarySmooth c) pt(t.descent.source))
      (u : Edge pt(ordinarySmooth c) pt(U))
      (e : Arrow.mk (strictComparison c) ≅
        Arrow.mk (Functor.whiskerLeft P (smoothComparison c t)))
      (o : commonTotal c ≅ P ⋙ read U ⋙ (readM))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (readM))
      (y : L ⋙ taylorOverPeriod c ≅ read t.descent.source ⋙ (readM))
      (z : read t.descent.target ⋙ (readM) ≅ L ⋙ F₀),
      Geometric c t a ∧ Completes b a ∧ OnUnit c y a ∧
      OnHabiro c x u ∧ (∀ A, Presents b ((habiroMate c u).app A)) ∧
      Nonempty (u.CompStruct i a) ∧ CommonModel c t x y i a u ∧ Compares c x y i a ∧
      Specializes c x i u a ∧ Precisions c i u a ∧
      Augmented c t ∧ Rows.Joint t i j ∧ i.IsEquivalence ∧ t.descent.arrow.IsEquivalence ∧
      j.IsEquivalence ∧ homMk i ≫ homMk t.descent.arrow = homMk j ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c i) =
        (envelopeInclusion c).hom ≫ e.hom.left ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c j) = Tuple.wittEvaluation c ≫ e.hom.right ∧
      Functor.whiskerLeft P x.hom = (habiroMarking c).hom ≫ o.hom ∧
      Functor.whiskerLeft P y.hom = (taylorMarking c).hom ≫ e.hom.left ∧
      Functor.whiskerLeft P z.hom = e.inv.right ≫ (mark H₀).hom ∧
      x.hom ≫ periodModules c i = Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom ∧
      y.hom ≫ smoothComparison c t ≫ z.hom = Functor.whiskerLeft L (taylorToAOmega c).hom ∧
      x.hom ≫ periodModules c j ≫ z.hom = Functor.whiskerLeft L (habiroToAOmega c).hom := by
  obtain ⟨t, U, i, j, a, e, o, x, y, z, ha, hc, hy, ht, w, hi, hd, hj, hs,
    he, ho, hx₀, hy₀, hz, hx, hv, hw⟩ := pinned_triangle c
  obtain ⟨u, h, hu, hp⟩ := habiro_structure c x y i hi a hy hx
  exact ⟨t, U, i, j, a, u, e, o, x, y, z, ha, hc, hy, hu, hp, h,
    geometric_model c t x y i hi a u ha hy hx h, comparison c x y i a hi hc hy hx,
    specializes_triangle c x i u a hu h, precisions c i u a h hc hp,
    ht, w, hi, hd, hj, hs, he, ho, hx₀, hy₀, hz, hx, hv, hw⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
