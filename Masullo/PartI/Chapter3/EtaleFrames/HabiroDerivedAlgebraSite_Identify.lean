module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_EvaluatedResolution
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Projection

/-!
# Identify the projections of a comparison cone

Paper: Complete I.2.1.2.1, pp. 55–56. The derived evaluation on a chart is
recovered by testing after a resolution and an isomorphism of charts.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "U" => universal
local notation "forgetA" => algebraToDerived HH
local notation "valA" X:max => HomotopyCategory.mk (algebraOf U X)
local notation "res" f:max => homMk (algebraMapOf U f)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "Qₐ" => (AC ⋙ Q)

private theorem cancelStages {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {X Y W V T K : C} {S : D} (r : X ⟶ Y) (p : X ⟶ T) (g : W ⟶ V) (a : V ⟶ T) (v : T ⟶ K)
    (m : L.obj Y ⟶ L.obj W) (t : L.obj Y ⟶ S) (e : S ⟶ L.obj W) (e' : S ⟶ L.obj V)
    (hr : IsIso (L.map r)) (hg : IsIso (L.map g)) (hv : IsIso (L.map (a ≫ v)))
    (hp : L.map r ≫ m ≫ L.map (g ≫ a) = L.map p)
    (hq : L.map (p ≫ v) = L.map r ≫ t ≫ e' ≫ L.map (a ≫ v))
    (he : e ≫ L.map g = e') :
    m = t ≫ e := by
  apply (cancel_epi (L.map r)).mp
  apply (cancel_mono (L.map g ≫ L.map (a ≫ v))).mp
  rw [Category.assoc, Category.assoc (L.map r), Category.assoc t, ← Category.assoc e, he, ← hq,
    L.map_comp p v, ← hp, L.map_comp g a, L.map_comp a v]
  simp only [Category.assoc]

theorem identify_projection {X Y W V T K : Nerve} {S : DerivedCategory (ModuleCat.{0} Habiro)}
    (r : X ⟶ Y) (p : X ⟶ T) (g : W ⟶ V) (a : V ⟶ T) (v : T ⟶ K)
    (m : valA Y ⟶ valA W) (t : Q.obj (A Y) ⟶ S)
    (e : S ⟶ Q.obj (A W)) (e' : S ⟶ Q.obj (A V))
    (hr : IsIso (Q.map (Amap r))) (hg : IsIso g) (hv : IsIso (Q.map (Amap (a ≫ v))))
    (hp : res r ≫ m ≫ res (g ≫ a) = res p)
    (hq : Q.map (Amap (p ≫ v)) = Q.map (Amap r) ≫ t ≫ e' ≫ Q.map (Amap (a ≫ v)))
    (he : e ≫ Q.map (Amap g) = e') :
    (forgetA).map m ≫ (barIso W).inv = ((barIso Y).inv ≫ t) ≫ e := by
  have h : underlyingArrow m = t ≫ e :=
    cancelStages Qₐ r p g a v (underlyingArrow m) t e e' hr ((Qₐ).map_isIso g) hv
      (underlyingArrow_square r m (g ≫ a) p hp) hq he
  apply (cancel_epi (barIso Y).hom).mp
  rw [Category.assoc (barIso Y).inv, Iso.hom_inv_id_assoc]
  exact h

end Masullo.Complete.EInfinity.HabiroFamily
