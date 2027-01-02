module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodHabiroScalar
import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_MarkedRelative

/-!
# Functorial algebra equivalences over the period ring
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

open AlgebraScalar.CellScalar AlgebraScalar.CellScalar.Period

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Both indicated equivalences
are equivalences of commutative algebras, functorially in the smooth ring.
The source of the first completion map is the derived extension of the
Habiro algebra. The two completion units, their compatibility with Taylor
expansion, the joint simplex and the three prescribed module comparisons
are retained on the same objects. -/
theorem period_algebra_equivalences :
    ∃ (m : habiroRaw c ≅ read (extendedHabiro c) ⋙ AlgebraRoof.forget RW)
      (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
      (a : Edge pt(ordinarySmooth c) pt(t.descent.source))
      (u : Edge pt(ordinarySmooth c) pt(U))
      (d : Edge pt(extendedHabiro c) pt(ordinarySmooth c))
      (l : Edge pt(extendedHabiro c) pt(U))
      (r : Edge pt(extendedHabiro c) pt(t.descent.source))
      (e : Arrow.mk (strictComparison c) ≅
        Arrow.mk (Functor.whiskerLeft P (smoothComparison c t)))
      (o : commonTotal c ≅ P ⋙ read U ⋙ (readM))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (readM))
      (y : L ⋙ taylorOverPeriod c ≅ read t.descent.source ⋙ (readM))
      (z : read t.descent.target ⋙ (readM) ≅ L ⋙ F₀),
      ScalarMaps c habiroMark m ∧
      m.hom ≫ Rows.readOver d = expanded c ≫ (flatSmall c).hom ∧
      Nonempty (d.CompStruct u l) ∧ Nonempty (d.CompStruct a r) ∧
      Nonempty (l.CompStruct i r) ∧ Completes b l ∧ OverHabiroUnit c m x l ∧
      Geometric c t a ∧ Completes b a ∧ OnUnit c y a ∧
      OnHabiro c x u ∧ (∀ A, Presents b ((habiroMate c u).app A)) ∧
      Nonempty (u.CompStruct i a) ∧ CommonModel c t x y i a u ∧
      Compares c x y i a ∧ Precisions c i u a ∧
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
  obtain ⟨m, hm⟩ := habiro_scalars c (marked_relative _ _)
  obtain ⟨t, U, i, j, a, u, e, o, x, y, z, hg, hc, hy, hu, hp, h, hd, hcomp, hs,
    he, ht, w, hi, hv, hj, hw, ho, hj₀, hx₀, hy₀, hz, hx, ha, hb⟩ := period_sources c
  obtain ⟨d, l, r, hd₁, hd₂, hd₃, hl, hc₁, hu₁⟩ := hs m hm
  exact ⟨m, t, U, i, j, a, u, d, l, r, e, o, x, y, z, hm, hd₁, hd₂, hd₃, hl, hc₁, hu₁,
    hg, hc, hy, hu, hp, h, hd, hcomp, he, ht, w, hi, hv, hj, hw, ho, hj₀, hx₀, hy₀, hz, hx, ha, hb⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
