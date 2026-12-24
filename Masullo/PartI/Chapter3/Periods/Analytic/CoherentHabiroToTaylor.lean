module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels

/-!
# Coherent Habiro-to-Taylor diagram isomorphism on finite affine covers

Paper: Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16.
For any finite affine cover `U` of a smooth scheme `Y` over `ℤ`, we construct
canonical isomorphisms in `DerivedCategory (U.intersections ⥤ ModuleCat (QBase.ring (.period c)))`
between:

* the valuewise completed period change of the raw Habiro diagram `coherentRawDiagram Y U`,
* the coherent period diagram `periodDiagramCoherent c Y U` of the simultaneous resolution, and
* the coherent common Taylor diagram `coherentCommonTaylorDiagram c Y U` (definitionally equal to
  `taylorDiagram c (FiniteAffines.rings Y U)` from `CoherentTaylorToPeriodLabels`).

Composing the two zig-zag legs yields `coherentHabiroToTaylorIso`, linking the coherent
period diagram of `GlobalPeriodComparison` directly to `taylorDiagram` for downstream
composition with the period-labels comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze Hab
open Masullo.Complete.BettiLattices FiniteAffines
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "MH" => (ModuleCat Habiro : Type 1)

section CoverComparison

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance coherentHabiroToTaylorNonunit :
    Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentHabiroToTaylorComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "MP" => (ModuleCat (QBase.ring (QBase.period c)) : Type 2)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The collected raw uncompleted
Habiro diagram on the intersection poset of a finite affine cover `U` of a smooth scheme `Y`. -/
@[expose] def coherentRawDiagram (Y : SmSch) (U : FiniteAffines Y.obj) :
    DerivedCategory (U.intersections ⥤ MH) :=
  rawHabiroDiagram (FiniteAffines.rings Y U)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The coherent common Taylor
diagram on the intersection poset of a finite affine cover `U` of a smooth scheme `Y`. -/
@[expose] def coherentCommonTaylorDiagram (Y : SmSch) (U : FiniteAffines Y.obj) :
    DerivedCategory (U.intersections ⥤ MP) :=
  taylorDiagram c (FiniteAffines.rings Y U)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The coherent common Taylor
diagram of a finite affine cover coincides definitionally with `taylorDiagram` applied to
the diagram of affine rings of intersections. -/
theorem coherentCommonTaylorDiagram_eq_taylorDiagram (Y : SmSch) (U : FiniteAffines Y.obj) :
    coherentCommonTaylorDiagram c Y U = taylorDiagram c (FiniteAffines.rings Y U) :=
  rfl

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The strict double-completion
and simultaneous-resolution unit identify the valuewise completed period change of the raw
Habiro diagram with `periodDiagramCoherent c Y U`. -/
def coherentRawToResolvedIso (Y : SmSch) (U : FiniteAffines Y.obj) :
    (periodChangeDiagram c U.intersections).obj (coherentRawDiagram Y U) ≅
      periodDiagramCoherent c Y U :=
  let hunit : IsIso (Q.map (collectQ.map (CoverDiagram.unit coverModel Y U))) :=
    (collectQ_isIso_iff _).2 fun i => CoverDiagram.unit_quasiIso coverModel i
  @asIso _ _ _ _
      ((periodChangeDiagram c U.intersections).map (rawToCompletedHabiroMap (FiniteAffines.rings Y U)))
      (isIso_periodChangeDiagram_rawToCompletedHabiro c (FiniteAffines.rings Y U)) ≪≫
    (periodChangeDiagram c U.intersections).mapIso
      (@asIso _ _ _ _ (Q.map (collectQ.map (CoverDiagram.unit coverModel Y U))) hunit) ≪≫
    eqToIso (periodDiagramCoherent_eq c Y U).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The valuewise completed
period change of the raw Habiro diagram of a finite affine cover is canonically isomorphic
to its coherent common Taylor diagram. -/
def coherentRawToTaylorIso (Y : SmSch) (U : FiniteAffines Y.obj) :
    (periodChangeDiagram c U.intersections).obj (coherentRawDiagram Y U) ≅
      coherentCommonTaylorDiagram c Y U :=
  diagramRawToTaylorIso c (FiniteAffines.rings Y U)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16. The coherent
period diagram of the simultaneous resolution on a finite affine cover is canonically
isomorphic in `DerivedCategory (U.intersections ⥤ ModuleCat (QBase.ring (.period c)))`
to the coherent common Taylor diagram. -/
def coherentHabiroToTaylorIso (Y : SmSch) (U : FiniteAffines Y.obj) :
    periodDiagramCoherent c Y U ≅ coherentCommonTaylorDiagram c Y U :=
  (coherentRawToResolvedIso c Y U).symm ≪≫ coherentRawToTaylorIso c Y U

/-- Convenience bridge composing `coherentHabiroToTaylorIso` directly with
`coherentCommonTaylorDiagram_eq_taylorDiagram` for downstream assembly with
`CoherentTaylorToPeriodLabels`. -/
def coherentHabiroToTaylorIso_taylorDiagram (Y : SmSch) (U : FiniteAffines Y.obj) :
    periodDiagramCoherent c Y U ≅ taylorDiagram c (FiniteAffines.rings Y U) :=
  coherentHabiroToTaylorIso c Y U ≪≫
    eqToIso (coherentCommonTaylorDiagram_eq_taylorDiagram c Y U)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. The coherent Habiro-to-Taylor
isomorphism commutes with all restriction maps between intersections after derived evaluation. -/
theorem coherentHabiroToTaylorIso_natural (Y : SmSch) (U : FiniteAffines Y.obj)
    {i j : U.intersections} (v : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation U.intersections MP).map v)).app
          (periodDiagramCoherent c Y U) ≫
        ((evaluation U.intersections MP).obj j).mapDerivedCategory.map
          (coherentHabiroToTaylorIso c Y U).hom =
      ((evaluation U.intersections MP).obj i).mapDerivedCategory.map
          (coherentHabiroToTaylorIso c Y U).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation U.intersections MP).map v)).app
          (coherentCommonTaylorDiagram c Y U) :=
  ((NatTrans.mapDerivedCategory ((evaluation U.intersections MP).map v)).naturality _).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. Evaluating
`coherentHabiroToTaylorIso` at an intersection identifies the value of `periodDiagram`
there with `taylorOverPeriod`. -/
def coherentHabiroToTaylorIsoAt (Y : SmSch) (U : FiniteAffines Y.obj) (i : U.intersections) :
    (periodDiagram c Y U).obj i ≅ (taylorOverPeriod c).obj ((FiniteAffines.rings Y U).obj i) :=
  (periodDiagramCoherentAt c Y U i).symm ≪≫
    ((evaluation U.intersections MP).obj i).mapDerivedCategory.mapIso
      (coherentHabiroToTaylorIso c Y U) ≪≫
    taylorDiagramAt c (FiniteAffines.rings Y U) i

/-- Defining formula for the forward morphism of `coherentRawToResolvedIso`. -/
theorem coherentRawToResolvedIso_hom_def (Y : SmSch) (U : FiniteAffines Y.obj) :
    (coherentRawToResolvedIso c Y U).hom =
      (periodChangeDiagram c U.intersections).map
          (rawToCompletedHabiroMap (FiniteAffines.rings Y U)) ≫
        (periodChangeDiagram c U.intersections).map
          (Q.map (collectQ.map (CoverDiagram.unit coverModel Y U))) ≫
        eqToHom (periodDiagramCoherent_eq c Y U).symm := by
  rfl

/-- Defining formula of `coherentRawToTaylorIso`. -/
theorem coherentRawToTaylorIso_def (Y : SmSch) (U : FiniteAffines Y.obj) :
    coherentRawToTaylorIso c Y U = diagramRawToTaylorIso c (FiniteAffines.rings Y U) := by
  rfl

/-- Defining formula of `coherentHabiroToTaylorIso`. -/
theorem coherentHabiroToTaylorIso_def (Y : SmSch) (U : FiniteAffines Y.obj) :
    coherentHabiroToTaylorIso c Y U =
      (coherentRawToResolvedIso c Y U).symm ≪≫ coherentRawToTaylorIso c Y U := by
  rfl

/-- Defining formula of `coherentHabiroToTaylorIso_taylorDiagram`. -/
theorem coherentHabiroToTaylorIso_taylorDiagram_def (Y : SmSch) (U : FiniteAffines Y.obj) :
    coherentHabiroToTaylorIso_taylorDiagram c Y U =
      coherentHabiroToTaylorIso c Y U ≪≫
        eqToIso (coherentCommonTaylorDiagram_eq_taylorDiagram c Y U) := by
  rfl

end CoverComparison

end Masullo.Foundations.PrismaticSite
