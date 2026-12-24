module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_TaylorAffine
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Nerves

/-!
# Evaluation of the q-diagram against the resolved period model

Refinements act on the single q-resolution by strict cochain maps.
The resulting comparison with the period model is stated after
evaluation, so it includes all arrows between the given intersections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Refinements

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
  {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
  (r : Refinement V U f.hom)

local notation "M" => (ModuleCat b.ring : Type 2)

/-- A refinement acts by substitution in the original single resolution. -/
@[expose] def qCoverMap :
    r.reindex ⋙ rings Y U ⋙ qLowerComplex b ⟶ rings X V ⋙ qLowerComplex b :=
  Functor.whiskerRight (r.ringMap f) (qLowerComplex b)

/-- This is the induced morphism of coherent diagrams on the source cover. -/
@[expose] def qDiagramPull :
    Q.obj (collectQ.obj (r.reindex ⋙ rings Y U ⋙ qLowerComplex b)) ⟶ qDiagram b X V :=
  Q.map (collectQ.map (qCoverMap b f r))

/-- On each component the map is the original derived restriction. -/
theorem qCoverMap_restrict (i : V.intersections) :
    Q.map ((qCoverMap b f r).app i) ≫ (qLowerComplexIso b).hom.app ((rings X V).obj i) =
      (qLowerComplexIso b).hom.app ((rings Y U).obj (r.reindex.obj i)) ≫
        (qSections b).map ((r.ringMap f).app i) :=
  (qLowerComplexIso b).hom.naturality ((r.ringMap f).app i)

/-- The two geometric inclusions agree over the given map of schemes. -/
theorem qChartCone_refinement (i : V.intersections) :
    f.op ≫ (qChartCone X V).π.app i =
      (qChartCone Y U).π.app (r.reindex.obj i) ≫
        smoothSpec.rightOp.map ((r.ringMap f).app i) := by
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  exact (r.square f i).symm

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {u : A ⥤ B} (G : B ⥤ C) {F : A ⥤ C} (L : C ⥤ D) (a : u ⋙ G ≅ F)

private theorem transport_square {S T : B} {i j : A} (h : S ⟶ T) (v : i ⟶ j)
    (x : S ⟶ u.obj i) (y : T ⟶ u.obj j) (e : h ≫ y = x ≫ u.map v) :
    L.map (G.map h) ≫ L.map (G.map y ≫ a.hom.app j) =
      L.map (G.map x ≫ a.hom.app i) ≫ L.map (F.map v) := by
  rw [← L.map_comp, ← L.map_comp, ← Category.assoc, ← G.map_comp, e, G.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg L.map (congrArg (_ ≫ ·) (a.hom.naturality v))

end

/-- The augmentation cone is natural already on the level of complexes. -/
theorem qCoverCone_refinement (hp : IsLeftRegular (p.val : b.V)) (i : V.intersections) :
    (qLowerSchemeComplex b).map f.op ≫ (qCoverCone b X V hp).π.app i =
      (qCoverCone b Y U hp).π.app (r.reindex.obj i) ≫ (qCoverMap b f r).app i :=
  transport_square (qSchemeComplex b) ((qLower b).mapHomologicalComplex (.up ℤ))
    (qSchemeComplexAffine b hp) f.op ((r.ringMap f).app i)
    ((qChartCone Y U).π.app (r.reindex.obj i)) ((qChartCone X V).π.app i)
    (qChartCone_refinement f r i)

end Refinements

section Evaluation

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "b" => QBase.period c
local notation "M" => (ModuleCat (QBase.ring b) : Type 2)

variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- The value of the coherent q-diagram is the resolved Habiro model
after derived extension of scalars and completion. -/
def qDiagramPeriodAt (i : U.intersections) :
    ((evaluation U.intersections M).obj i).mapDerivedCategory.obj (qDiagram b Y U) ≅
      (periodDiagram c Y U).obj i :=
  qDiagramAt b Y U i ≪≫ (qOnCover c Y U).app i

/-- All the specialization arrows are identified under the comparison. -/
theorem qDiagramPeriodAt_natural {i j : U.intersections} (v : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation U.intersections M).map v)).app (qDiagram b Y U) ≫
        (qDiagramPeriodAt c Y U j).hom =
      (qDiagramPeriodAt c Y U i).hom ≫ (periodDiagram c Y U).map v := by
  unfold qDiagramPeriodAt
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, qDiagramAt_natural, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((qOnCover c Y U).hom.naturality v)

/-- The Taylor comparison evaluates to the specified first arrow on
the same resolution, including on nonstandard smooth intersections. -/
theorem qDiagramPeriodAt_taylor (i : U.intersections) :
    (taylorQ c).hom.app ((rings Y U).obj i) ≫ (qDiagramAt b Y U i).inv ≫
      (qDiagramPeriodAt c Y U i).hom = (taylorOnCover c Y U).hom.app i := by
  unfold qDiagramPeriodAt
  erw [Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact NatTrans.congr_app (congrArg Iso.hom (taylorQ_cover c Y U)) i

variable {Y U} {X : SmSch} {V : FiniteAffines X.obj}
  (f : X ⟶ Y) (r : Refinement V U f.hom)

/-- Compatibility with the actual pullback of the resolved cover model. -/
theorem qCoverMap_period (i : V.intersections) :
    Q.map ((qCoverMap b f r).app i) ≫
        (qLowerComplexIso b).hom.app ((rings X V).obj i) ≫ (qOnCover c X V).hom.app i =
      (qLowerComplexIso b).hom.app ((rings Y U).obj (r.reindex.obj i)) ≫
        (qOnCover c Y U).hom.app (r.reindex.obj i) ≫
          (periodChange c).map (Q.map ((resolvedPull coverModel f r).app i)) := by
  erw [← Category.assoc, qCoverMap_restrict, Category.assoc, qOnCover_natural c f r]
  rfl

end Evaluation

end Masullo.Foundations.PrismaticSite
