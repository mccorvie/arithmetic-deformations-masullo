module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Small

/-!
# Localization of simultaneous presentations

Realize both normalizations in the derived category of diagrams.
The comparison with the resolution is given after evaluation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard

section Realize

variable {I : Type} [SmallCategory I] (R : Type) [CommRing R]

/-- Extend by zero and change module universes before collecting the diagram. -/
@[expose] def qLiftChains :
    CochainComplex (ModuleCat.{0} R) ℕ ⥤ CochainComplex (ModuleCat.{1} R) ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    (ModuleCat.uliftFunctor.{1,0} R).mapHomologicalComplex (.up ℤ)

/-- Compatibility with the functor used to compute the small nerve total. -/
def qLiftChainsIso : qLiftChains R ⋙ Q ≅ liftComplex R :=
  Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor _)
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategoryFactors.symm

/-- Realization of a strict diagram of nonnegative complexes. -/
@[expose] def qRealize :
    (I ⥤ CochainComplex (ModuleCat.{0} R) ℕ) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} R) :=
  (Functor.whiskeringRight _ _ _).obj (qLiftChains R) ⋙ collectQ ⋙ Q

/-- Defining formula of `qLiftChainsIso` (additive, task 2464). -/
theorem qLiftChainsIso_hom_app (K : CochainComplex (ModuleCat.{0} R) ℕ) :
    (qLiftChainsIso R).hom.app K =
      (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategoryFactors.inv.app
        (K.extend ComplexShape.embeddingUpNat) := by rfl

end Realize

namespace PeriodLabels.System
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I : Type} [PartialOrder I] (P : System I)

local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat W : Type 2)

/-- The coherent realization of the normalized labelled period envelopes. -/
@[expose] def periodRealization : DerivedCategory (I ⥤ M) :=
  (qRealize W).obj (P.normalized c)

/-- The coherent realization of the normalized small envelope nerve. -/
@[expose] def smallRealization : DerivedCategory (I ⥤ M) :=
  (qRealize W).obj (P.smallNerves c ⋙ (Functor.whiskeringRight _ _ _).obj (modules W) ⋙
    Hab.PeriodNormalization.moduleNormalization W)

/-- The strict comparison survives localization in the category of diagrams. -/
def realizationIso : P.periodRealization c ≅ P.smallRealization c :=
  (qRealize W).mapIso (P.normalizedIso c)

/-- After evaluation this comparison to the q-site is the one through
the normalized block comparison and small envelope restriction. -/
def realizationAt (i : I) :
    ((evaluation I M).obj i).mapDerivedCategory.obj (P.periodRealization c) ≅
      (qSections (.period c)).obj (P.rings.obj i) :=
  collectQEval (P.normalized c ⋙ qLiftChains W) i ≪≫
    (qLiftChainsIso W).app ((P.normalized c).obj i) ≪≫
      (P.normalizedTotal c).app i ≪≫ (P.restriction c).symm.app i

/-- All substitutions agree with q-site restriction on the evaluated complexes. -/
theorem realizationAt_natural {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I M).map f)).app (P.periodRealization c) ≫
        (P.realizationAt c j).hom =
      (P.realizationAt c i).hom ≫ (qSections (.period c)).map (P.rings.map f) := by
  let e := Functor.isoWhiskerLeft (P.normalized c) (qLiftChainsIso W) ≪≫
    P.normalizedTotal c ≪≫ (P.restriction c).symm
  let F := P.normalized c ⋙ qLiftChains W
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.hom.app j) (collectQEval_natural F f)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((collectQEval F i).hom ≫ ·)
        (e.hom.naturality f)).trans (Category.assoc _ _ _).symm)))

/-- Defining formula of `realizationIso` (additive, task 2464). -/
theorem realizationIso_hom :
    (P.realizationIso c).hom = (qRealize W).map (P.normalizedIso c).hom := by rfl

/-- Defining formula of `realizationAt`: the four steps (additive, task 2464). -/
theorem realizationAt_hom (i : I) :
    (P.realizationAt c i).hom = (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
      (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫ (P.normalizedTotal c).hom.app i ≫
        (P.restriction c).inv.app i := by rfl

end PeriodLabels.System

/-- Application of the resolution and localization preserves the
simultaneous retraction, including when the cover is empty. -/
theorem qDiagram_retract {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
    (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj) :
    ∃ P : PeriodLabels.System U.intersections, Nonempty (Retract (qDiagram b Y U)
      (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)))) := by
  obtain ⟨P, ⟨r⟩⟩ := PeriodLabels.cover Y U
  exact ⟨P, ⟨r.map ((Functor.whiskeringRight _ _ _).obj (qLowerComplex b) ⋙ collectQ ⋙ Q)⟩⟩

/-- A cover by arbitrary smooth affines gives a coherent retract of
the small derived limit on a simultaneously labelled diagram. -/
theorem qDiagram_smallLimit_retract {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj) :
    ∃ P : PeriodLabels.System U.intersections,
      Nonempty (Retract (qDiagram (.period c) Y U) (P.smallLimit c)) := by
  obtain ⟨P, ⟨r⟩⟩ := qDiagram_retract (.period c) Y U
  exact ⟨P, ⟨r.trans (Retract.ofIso (P.smallLimitIso c))⟩⟩

end Masullo.Foundations.PrismaticSite
