module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Category
public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Small codes for finite covers with integral markings

Paper: Complete I.3.5.3.1, pp. 102–103. A chart is recorded by its ring over the base together with the values of its marked units. The choices of local equations and étale presentations are not needed to compare covers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical

/-- The data about a cover visible to refinement morphisms, in the bottom universe. -/
structure Code where
  base : FGAlgCatSkeleton ℤ
  n : ℕ
  chart : Fin n → FGAlgCatSkeleton ℤ
  leg : ∀ i, base.eval.obj →+* (chart i).eval.obj
  marks : ∀ i, Set (chart i).eval.obj

/-- Identification of a cover with the rings and markings in a code. -/
structure Record (X : Atlas) (t : Code) where
  root : t.base.eval.obj ≃+* X.base.obj
  label : Fin t.n ≃ X.cover.ι
  atChart : ∀ i, (t.chart i).eval.obj ≃+* (X.cover.piece (label i)).ring.obj
  over_base : ∀ i z, atChart i (t.leg i z) = (X.cover.piece (label i)).base.hom.hom (root z)
  marked : ∀ i (u : (X.cover.piece (label i)).ring.objˣ),
    u ∈ (X.cover.piece (label i)).frame.units ↔ (atChart i).symm (u : (X.cover.piece (label i)).ring.obj) ∈ t.marks i

theorem small_hom (X Y : Atlas) : Small.{0} (X ⟶ Y) := by
  apply small_of_injective.{0} (f := fun f : X ⟶ Y => (f.ring, f.pick))
  intro f g h
  exact Change.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
