module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Commute
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit

/-!
# Finite descent with period coefficients as a derived limit of the coherent period diagram

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.

The completed change of coefficients `periodChange c` is derived extension of scalars along the
Taylor period map, derived `(p, ξ)`-completion and the change of module universe. Each of the
three steps commutes with the finite-width normalized Roos derived limit over the intersection
poset of a finite affine cover (`CoherentPeriodChangeRoosLimit_Commute`,
`CoherentPeriodChangeRoosLimit_Complete`), the bounded-below homotopy limit of Habiro diagrams is
the Roos derived limit (`homotopyLimitRoosIso`), and the Roos derived limit of large modules is
the unbounded derived limit `coverDerivedLimit` (`RoosLimit.coverDerivedLimitRoosIso`).

Composing, finite descent `periodCover c Y U` with period coefficients is the unbounded derived
limit of the coherent period diagram `periodDiagramCoherent c Y U`
(`periodCover_iso_rlim_periodDiagramCoherent`), objectwise in `(Y, U)`. Naturality in
refinements of covers is not asserted here.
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
open RoosLimit

attribute [local instance] HasDerivedCategory.standard

section HabiroBridge

variable (J : Type) [PartialOrder J] [Finite J]

/-- Paper: Complete I.3.5.3.2, p. 103. Over a finite poset the bounded-below homotopy limit of
a coherent diagram of Habiro modules is the finite-width normalized Roos derived limit of the
underlying complex of diagrams. -/
def homotopyLimitRoosIso (K : CochainComplex.Plus (J ⥤ ModuleCat.{0} Habiro)) :
    CoverDiagram.homotopyLimit (DerivedCategory.Plus.Q.obj K) ≅
      (roosDerivedLimit.{0} (A := Habiro) J).obj (DerivedCategory.Q.obj K.obj) :=
  (roosDerivedLimit_plus_iso.{0} (A := Habiro) J).app (DerivedCategory.Plus.Q.obj K) ≪≫
    (roosDerivedLimit.{0} (A := Habiro) J).mapIso
      ((DerivedCategory.Plus.QCompιIso (J ⥤ ModuleCat.{0} Habiro)).app K)

/-- The defining formula of `homotopyLimitRoosIso`. -/
theorem homotopyLimitRoosIso_hom (K : CochainComplex.Plus (J ⥤ ModuleCat.{0} Habiro)) :
    (homotopyLimitRoosIso J K).hom =
      (roosDerivedLimit_plus_iso.{0} (A := Habiro) J).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (roosDerivedLimit.{0} (A := Habiro) J).map
          ((DerivedCategory.Plus.QCompιIso (J ⥤ ModuleCat.{0} Habiro)).hom.app K) := by
  rfl

end HabiroBridge

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- The residue characteristic is not a unit in the valuation ring. -/
local instance roosObjectwiseNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

/-- The valuation ring is `p`-adically complete. -/
local instance roosObjectwiseComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Schemes

variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- The coherent period diagram is the valuewise completed change of coefficients of the
resolution of the intersection diagram that computes `periodCover`. -/
theorem periodDiagramCoherent_eq_resolution :
    periodDiagramCoherent c Y U =
      (valuewise (I := U.intersections) (ModuleCat.uliftFunctor.{1,0} W)).obj
        ((completeDiagram U.intersections W PJ).obj
          ((extendDiagram U.intersections ((PB).comp taylor)).obj
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) := by
  rw [periodDiagramCoherent_def, periodChangeDiagram_def]
  rfl

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104. Finite descent with period coefficients
is the finite-width normalized Roos derived limit of the coherent period diagram: the completed
change of coefficients commutes, step by step, with the derived limit over the intersections. -/
def periodCover_iso_roos_periodDiagramCoherent :
    periodCover c Y U ≅
      (roosDerivedLimit.{1} (A := W) U.intersections).obj (periodDiagramCoherent c Y U) :=
  (periodChange c).mapIso
      (homotopyLimitRoosIso U.intersections (resolution (zariskiOmega coverModel Y) U)) ≪≫
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.mapIso
      ((derivedCompletionFunctor W PJ).mapIso
          ((extendDiagram_rlim_iso ((PB).comp taylor) U.intersections).app
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≪≫
        (completeDiagram_rlim_iso W U.intersections PJ).app
          ((extendDiagram U.intersections ((PB).comp taylor)).obj
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≪≫
    (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) U.intersections).app
      ((completeDiagram U.intersections W PJ).obj
        ((extendDiagram U.intersections ((PB).comp taylor)).obj
          (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≪≫
    eqToIso (congrArg (roosDerivedLimit.{1} (A := W) U.intersections).obj
      (periodDiagramCoherent_eq_resolution c Y U).symm)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104. Finite descent with period coefficients
of a smooth scheme with a finite affine cover is the unbounded derived limit over the
intersection poset of the coherent period diagram. -/
def periodCover_iso_rlim_periodDiagramCoherent :
    periodCover c Y U ≅
      (coverDerivedLimit U.intersections (Ainf c)).obj (periodDiagramCoherent c Y U) :=
  periodCover_iso_roos_periodDiagramCoherent c Y U ≪≫
    (coverDerivedLimitRoosIso U.intersections (Ainf c)).symm.app (periodDiagramCoherent c Y U)

/-- The defining formula of `periodCover_iso_rlim_periodDiagramCoherent`, step by step. -/
theorem periodCover_iso_rlim_periodDiagramCoherent_hom :
    (periodCover_iso_rlim_periodDiagramCoherent c Y U).hom =
      ((periodChange c).map
          (homotopyLimitRoosIso U.intersections (resolution (zariskiOmega coverModel Y) U)).hom ≫
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
          ((derivedCompletionFunctor W PJ).map
              ((extendDiagram_rlim_iso ((PB).comp taylor) U.intersections).hom.app
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
            (completeDiagram_rlim_iso W U.intersections PJ).hom.app
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
        (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) U.intersections).hom.app
          ((completeDiagram U.intersections W PJ).obj
            ((extendDiagram U.intersections ((PB).comp taylor)).obj
              (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
        eqToHom (congrArg (roosDerivedLimit.{1} (A := W) U.intersections).obj
          (periodDiagramCoherent_eq_resolution c Y U).symm)) ≫
        (coverDerivedLimitRoosIso U.intersections (Ainf c)).inv.app (periodDiagramCoherent c Y U) := by
  rfl

end Schemes

end Masullo.Foundations.PrismaticSite
