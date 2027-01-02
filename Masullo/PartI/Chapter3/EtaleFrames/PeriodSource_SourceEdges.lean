module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Original
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Semilinear
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Fill

/-!
# Coherent edges on the source side of scalar extension

Paper: Complete I.1.6.4.3, p. 46, I.3.5.1.1, p. 98 and I.3.5.3.1,
p. 102. Realize the maps of discrete algebras before passing to the
period category. The two legs of the Habiro unit compose by a simplex
of the algebra functor category over the Habiro ring.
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

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory

local notation "SB" => Affine.commonFunctor
local notation "res(" f ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras f)
local notation "D(" R ")" => TotalLoc.derivedAlgebras (CommRingCat.of R)
open SSet SSet.HomotopyCategory AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Down" => ULiftHom.down

/-- The projection on all strings of smooth rings. -/
@[expose] def smoothDown : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ nerve Sm where
  app _ := ↾fun x => x ⋙ Down
  naturality _ _ _ := rfl

section

variable {R : Type} [CommRing R]
variable {F G K : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} R}

@[expose] def realization (F : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) :
    nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D(R)).obj :=
  smoothDown ≫ nerveMap F ≫ OperatorOrdinal.realize R

@[expose] def realizeEdge (u : F ⟶ G) : Edge pt(realization F) pt(realization G) :=
  leg (Functor.whiskerRight (Functor.whiskerLeft Down u) (RelativeAlgebra.functor R))

theorem realize_comp (u : F ⟶ G) (v : G ⟶ K) :
    Nonempty ((realizeEdge u).CompStruct (realizeEdge v) (realizeEdge (u ≫ v))) := by
  have := (D(R)).property
  apply filler
  unfold realizeEdge
  rw [Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
  exact (leg_comp _ _).symm

end

theorem ordinary_realization : ordinarySmooth c = realization (periodNerves c) := by rfl

/-- The strict Taylor expansion read as an edge over the Habiro ring. -/
@[expose] def expansionEdge :
    Edge pt(smoothDown ≫ habiro) pt(realization (SB ⋙ res(taylor))) :=
  realizeEdge expand

/-- The tensor unit read as an edge over the Taylor ring. -/
@[expose] def absoluteEdge :
    Edge pt(smoothDown ≫ absolute) pt(realization (periodNerves c ⋙ res(B))) :=
  realizeEdge (absoluteUnit c)

/-- The tensor unit after algebra restriction to Habiro coefficients. -/
@[expose] def restrictedEdge :
    Edge pt(realization (SB ⋙ res(taylor))) pt(realization (periodNerves c ⋙ res((B).comp taylor))) :=
  realizeEdge (Functor.whiskerRight (absoluteUnit c) (res(taylor)))

@[expose] def habiroEdge :
    Edge pt(smoothDown ≫ habiro) pt(realization (periodNerves c ⋙ res((B).comp taylor))) :=
  realizeEdge (habiroUnit c)

theorem source_triangle :
    Nonempty (expansionEdge.CompStruct (restrictedEdge c) (habiroEdge c)) :=
  realize_comp expand (Functor.whiskerRight (absoluteUnit c) (res(taylor)))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
