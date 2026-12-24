module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Flat
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Complete
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# The coherent period diagram of a finite affine cover

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. The completed change of
coefficients `periodChange` is applied valuewise to the coherent diagram of
the simultaneous resolution on all intersections of a finite affine cover:
derived extension of scalars along the Taylor period map, derived
`(p, ξ)`-completion and the change of module universe, each computed on
the values of the diagram.

Derived evaluation of the result is the period diagram `periodDiagram`
of `GlobalPeriodComparison`, including every arrow between intersections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze.ToricNerve
open CategoryTheory.Limits DerivedCategory Opposite AlgebraicGeometry TauCeti
open Masullo.ADII.Scholze Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization
  Hab.TaylorBaseChange Masullo.Complete.Crystals Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite PairedSite TaylorGlobal Masullo.Complete.BettiLattices
open FiniteAffines CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange

attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- The residue characteristic is not a unit in the valuation ring. -/
local instance coherentChangeNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

/-- The valuation ring is `p`-adically complete. -/
local instance coherentChangeComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "MP" => (ModuleCat (QBase.ring (QBase.period c)) : Type 2)
local notation "MH" => (ModuleCat Habiro : Type 1)

section Diagram

variable (I : Type) [SmallCategory I]

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. The completed change of coefficients
applied valuewise to coherent diagrams of Habiro modules: derived extension of scalars along
the Taylor period map, derived `(p, ξ)`-completion and the change of module universe. -/
def periodChangeDiagram : DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ MP) :=
  (extendDiagram I ((PB).comp taylor) ⋙ completeDiagram I W PJ ⋙
    valuewise (ModuleCat.uliftFunctor.{1,0} W) :
      DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} W))

/-- Derived evaluation of the valuewise coefficient change is the coefficient change of the
derived evaluation, for all indices and arrows at once. -/
def periodChangeDiagramEval :
    periodChangeDiagram c I ⋙ derivedEval I MP ≅
      derivedEval I MH ⋙ (Functor.whiskeringRight I _ _).obj (periodChange c) :=
  (Functor.isoWhiskerLeft (extendDiagram I ((PB).comp taylor) ⋙ completeDiagram I W PJ)
      (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
    Functor.isoWhiskerLeft (extendDiagram I ((PB).comp taylor))
      (Functor.isoWhiskerRight (completeDiagramEval I W PJ)
        ((Functor.whiskeringRight I _ _).obj
          (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory)) ≪≫
    (Functor.isoWhiskerRight (extendDiagramEval I ((PB).comp taylor))
      ((Functor.whiskeringRight I _ _).obj (derivedCompletionFunctor W PJ) ⋙
        (Functor.whiskeringRight I _ _).obj
          (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory) : _) :
    (extendDiagram I ((PB).comp taylor) ⋙ completeDiagram I W PJ ⋙
      valuewise (ModuleCat.uliftFunctor.{1,0} W)) ⋙ derivedEval I (ModuleCat.{1} W) ≅
      derivedEval I MH ⋙ (Functor.whiskeringRight I _ _).obj
        ((totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor ⋙
          derivedCompletionFunctor W PJ ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory))

/-- The defining formula of `periodChangeDiagram`. -/
theorem periodChangeDiagram_def :
    periodChangeDiagram c I = (extendDiagram I ((PB).comp taylor) ⋙ completeDiagram I W PJ ⋙
      valuewise (ModuleCat.uliftFunctor.{1,0} W) :
        DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} W)) := by
  rfl

end Diagram

section Schemes

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. The coherent period diagram of a
finite affine cover: the valuewise completed change of coefficients of the simultaneous
resolution on all intersections, as a single object of the derived category of diagrams. -/
def periodDiagramCoherent : DerivedCategory (U.intersections ⥤ MP) :=
  (periodChangeDiagram c U.intersections).obj
    (DerivedCategory.Q.obj (collectQ.obj (resolved coverModel Y U)))

/-- Derived evaluation of the coherent period diagram is the period diagram of
`GlobalPeriodComparison`, including all the arrows between intersections. -/
def periodDiagramCoherentEval :
    (derivedEval U.intersections MP).obj (periodDiagramCoherent c Y U) ≅ periodDiagram c Y U :=
  (periodChangeDiagramEval c U.intersections).app _ ≪≫
    (((Functor.whiskeringRight _ _ _).obj (periodChange c)).mapIso
      ((derivedEvalQ U.intersections MH).app (collectQ.obj (resolved coverModel Y U))) : _)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. Derived evaluation of the coherent
period diagram at an intersection is the completed change of coefficients of the resolved
complex on that intersection. -/
def periodDiagramCoherentAt (i : U.intersections) :
    ((evaluation U.intersections MP).obj i).mapDerivedCategory.obj (periodDiagramCoherent c Y U) ≅
      (periodDiagram c Y U).obj i :=
  ((derivedEvalApp MP i).app (periodDiagramCoherent c Y U)).symm ≪≫
    (periodDiagramCoherentEval c Y U).app i

/-- The identifications at the intersections carry the derived evaluation transformations to
the arrows of the period diagram. -/
theorem periodDiagramCoherentAt_natural {i j : U.intersections} (v : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation U.intersections MP).map v)).app
        (periodDiagramCoherent c Y U) ≫ (periodDiagramCoherentAt c Y U j).hom =
      (periodDiagramCoherentAt c Y U i).hom ≫ (periodDiagram c Y U).map v := by
  have h := congrArg (fun τ => τ.app (periodDiagramCoherent c Y U))
    (derivedEvalApp_natural MP v)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, evaluation_map_app] at h
  rw [← cancel_epi ((derivedEvalApp MP i).hom.app (periodDiagramCoherent c Y U))]
  simp only [periodDiagramCoherentAt, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom]
  rw [← reassoc_of% h, Iso.hom_inv_id_app_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  exact (periodDiagramCoherentEval c Y U).hom.naturality v

/-- The defining formula of `periodDiagramCoherent`. -/
theorem periodDiagramCoherent_def :
    periodDiagramCoherent c Y U = (periodChangeDiagram c U.intersections).obj
      (DerivedCategory.Q.obj (collectQ.obj (resolved coverModel Y U))) := by
  rfl

end Schemes

section Accessors

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

/-- Defining formula of `periodChangeDiagram`. -/
theorem periodChangeDiagram_eq (I : Type) [SmallCategory I] :
    periodChangeDiagram c I =
      (extendDiagram I ((PB).comp taylor) ⋙ completeDiagram I W PJ ⋙
        valuewise (ModuleCat.uliftFunctor.{1,0} W) :
          DerivedCategory (I ⥤ MH) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} W)) := by
  rfl

/-- Defining formula of `periodDiagramCoherent`. -/
theorem periodDiagramCoherent_eq (Y : SmSch) (U : FiniteAffines Y.obj) :
    periodDiagramCoherent c Y U =
      (periodChangeDiagram c U.intersections).obj
        (DerivedCategory.Q.obj (collectQ.obj (resolved coverModel Y U))) := by
  rfl

end Accessors

end Masullo.Foundations.PrismaticSite
