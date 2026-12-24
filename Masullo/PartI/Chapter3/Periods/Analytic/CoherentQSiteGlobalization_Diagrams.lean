module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Resolution
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Strict q-crystalline complexes on affine diagrams and schemes

The construction uses a resolution on the unpointed category. In particular
each arrow of the intersection poset acts on complexes before localization.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section StrictDiagrams

variable {J : Type*} [Category* J] {V : Type*} [Category* V] [Abelian V]
  [HasDerivedCategory V] [HasDerivedCategory (J ⥤ V)]

/-- Collect the complexes into a single complex in the functor category. -/
@[expose] def collectQ :
    (J ⥤ CochainComplex V ℤ) ⥤ CochainComplex (J ⥤ V) ℤ where
  obj F :=
    { X n := F ⋙ HomologicalComplex.eval _ _ n
      d n m := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ n m)
      shape n m h := NatTrans.ext (funext fun j => (F.obj j).shape n m h)
      d_comp_d' n m k _ _ := NatTrans.ext (funext fun j => (F.obj j).d_comp_d n m k) }
  map f :=
    { f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
      comm' n m _ := NatTrans.ext (funext fun j => (f.app j).comm n m) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Derived evaluation of a strict diagram is represented by its original value. -/
@[expose] def collectQEval (F : J ⥤ CochainComplex V ℤ) (i : J) :
    ((evaluation J V).obj i).mapDerivedCategory.obj (Q.obj (collectQ.obj F)) ≅
      Q.obj (F.obj i) :=
  ((evaluation J V).obj i).mapDerivedCategoryFactors.app (collectQ.obj F)

/-- This identification carries the derived evaluation transformation to
the chain map of the strict diagram. -/
theorem collectQEval_natural (F : J ⥤ CochainComplex V ℤ) {i j : J} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation J V).map f)).app (Q.obj (collectQ.obj F)) ≫
        (collectQEval F j).hom =
      (collectQEval F i).hom ≫ Q.map (F.map f) := by
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  unfold collectQEval
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Testing a strict map after localization in the functor category is
equivalent to testing every component for quasi-isomorphism. -/
theorem collectQ_isIso_iff {F G : J ⥤ CochainComplex V ℤ} (a : F ⟶ G) :
    IsIso (Q.map (collectQ.map a)) ↔ ∀ i, QuasiIso (a.app i) :=
  (isIso_Q_map_iff_quasiIso _ _).trans (HomologicalComplex.quasiIso_iff_evaluation _)

end StrictDiagrams

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)

/-- The functor of scheme points on the actual residues of q-PD tests. -/
@[expose] def qSchemePoints : SmSch ⥤ QTest b ⥤ Type :=
  Descent.smoothSchemes.ι ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    (QTest.residues b ⋙ forget₂ (CommAlgCat.{0} b.V) CommRingCat.{0} ⋙ Scheme.Spec.rightOp)

/-- Paper: BS Definition 16.12, p. 111. A strict cochain functor on smooth
integral algebras, computed using only the unpointed resolution. -/
@[expose] def qComplex : SmoothZ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} b.ring)) ℤ :=
  (qPoints b).rightOp ⋙ PointResolution.sections (QTest.forget b ⋙ testModules b.P) ⋙
    CochainComplex.Plus.ι _

/-- The corresponding strict cochain functor on schemes, using all maps
from spectra of test residues. -/
@[expose] def qSchemeComplex : SmSchᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} b.ring)) ℤ :=
  (qSchemePoints b).op ⋙ PointResolution.sections (QTest.forget b ⋙ testModules b.P) ⋙
    CochainComplex.Plus.ι _

/-- Global sections obtained by varying the target in the category of
pointed tests. This definition does not require a cover. -/
@[expose] def qGlobalSections : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} b.ring) :=
  (qSchemePoints b).op ⋙ pointedSections (QTest.forget b ⋙ testModules b.P) ⋙ lowerSections b.ring

/-- Return to the original ring while retaining large modules. -/
@[expose] def qLower : ModuleCat.{1} (ULift.{1} b.ring) ⥤ ModuleCat.{1} b.ring :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := b.ring)).symm.toRingHom

instance qLowerAdditive : (qLower b).Additive := by unfold qLower; infer_instance
instance qLowerLimits : PreservesFiniteLimits (qLower b) := by unfold qLower; infer_instance
instance qLowerColimits : PreservesFiniteColimits (qLower b) := by unfold qLower; infer_instance

/-- The single-resolution comparison including the restriction maps of
the original pointed-test site. -/
def qComplexIso : qComplex b ⋙ Q ⋙ (qLower b).mapDerivedCategory ≅ qSections b :=
  Functor.isoWhiskerLeft (qPoints b).rightOp
    (Functor.isoWhiskerRight
      ((Functor.isoWhiskerLeft (PointResolution.sections (QTest.forget b ⋙ testModules b.P))
        (Plus.QCompιIso _).symm) ≪≫
        Functor.isoWhiskerRight (PointResolution.sectionsIso (QTest.forget b ⋙ testModules b.P))
          Plus.ι) (qLower b).mapDerivedCategory)

/-- Comparison of the scheme complex with derived sections over scheme points. -/
def qSchemeComplexIso :
    qSchemeComplex b ⋙ Q ⋙ (qLower b).mapDerivedCategory ≅ qGlobalSections b :=
  Functor.isoWhiskerLeft (qSchemePoints b).op
    (Functor.isoWhiskerRight
      ((Functor.isoWhiskerLeft (PointResolution.sections (QTest.forget b ⋙ testModules b.P))
        (Plus.QCompιIso _).symm) ≪≫
        Functor.isoWhiskerRight (PointResolution.sectionsIso (QTest.forget b ⋙ testModules b.P))
          Plus.ι) (qLower b).mapDerivedCategory)

/-- Lower the coefficient ring at chain level, for diagramwise localization. -/
@[expose] def qLowerComplex : SmoothZ ⥤ CochainComplex (ModuleCat.{1} b.ring) ℤ :=
  qComplex b ⋙ (qLower b).mapHomologicalComplex (.up ℤ)

/-- The comparison after lowering at chain level. -/
def qLowerComplexIso : qLowerComplex b ⋙ Q ≅ qSections b :=
  Functor.isoWhiskerLeft (qComplex b) (qLower b).mapDerivedCategoryFactors.symm ≪≫
    qComplexIso b

/-- Components of `qComplexIso` (additive, task 2464). -/
theorem qComplexIso_hom_app (R : SmoothZ) :
    (qComplexIso b).hom.app R = (qLower b).mapDerivedCategory.map
      ((Plus.QCompιIso _).inv.app ((PointResolution.sections (QTest.forget b ⋙ testModules b.P)).obj
          ((qPoints b).rightOp.obj R)) ≫
        Plus.ι.map ((PointResolution.sectionsIso (QTest.forget b ⋙ testModules b.P)).hom.app
          ((qPoints b).rightOp.obj R))) := by rfl

/-- Components of `qLowerComplexIso` (additive, task 2464). -/
theorem qLowerComplexIso_hom_app (R : SmoothZ) :
    (qLowerComplexIso b).hom.app R =
      (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj R) ≫
        (qComplexIso b).hom.app R := by rfl

section Cover

variable (Y : SmSch) (U : FiniteAffines Y.obj)

local notation "M" => (ModuleCat b.ring : Type 2)

/-- Paper: Complete I.3.5.3.2, p. 103. Localize the simultaneous complex
of all the q-crystalline restrictions on a finite affine cover. -/
@[expose] def qDiagram : DerivedCategory (U.intersections ⥤ M) :=
  Q.obj (collectQ.obj (rings Y U ⋙ qLowerComplex b))

/-- The actual value of the coherent diagram at an intersection. -/
def qDiagramAt (i : U.intersections) :
    ((evaluation U.intersections M).obj i).mapDerivedCategory.obj (qDiagram b Y U) ≅
      (qSections b).obj ((rings Y U).obj i) :=
  collectQEval (rings Y U ⋙ qLowerComplex b) i ≪≫
    (qLowerComplexIso b).app ((rings Y U).obj i)

/-- The evaluation comparison intertwines all restrictions. -/
theorem qDiagramAt_natural {i j : U.intersections} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation U.intersections M).map f)).app (qDiagram b Y U) ≫
      (qDiagramAt b Y U j).hom =
    (qDiagramAt b Y U i).hom ≫ (qSections b).map ((rings Y U).map f) := by
  unfold qDiagramAt qDiagram
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, collectQEval_natural, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((qLowerComplexIso b).hom.naturality ((rings Y U).map f))


/-- Defining formula of `qDiagramAt`. -/
theorem qDiagramAt_hom (i : U.intersections) :
    (qDiagramAt b Y U i).hom =
      (collectQEval (rings Y U ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app ((rings Y U).obj i) := by
  rfl

end Cover
end Masullo.Foundations.PrismaticSite
