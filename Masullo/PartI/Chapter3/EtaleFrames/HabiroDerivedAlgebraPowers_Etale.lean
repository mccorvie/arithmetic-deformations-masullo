module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Tower

/-!
# The actual inverse system on étale hypercohomology

Paper: Complete I.3.2.1.4, p. 85. In each degree use the canonical
map from the affine model to the prescribed étale hypermodel. Every
precision is compared at once by a single isomorphism of towers.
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


open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "DH" => TotalLoc.derivedAlgebras HH
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

local notation "Taylor" => taylorCompletionFunctor
local notation "ιD" => DerivedCategory.Plus.ι
open TaylorGlobal
local notation "cmp" => SiteMultiplication.charts

open CochainComplex.DerivedTensor
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "pT" => Hab.quotientTower (h ^ ·) h_pow_dvd_succ
local notation "power" s:max => algebraMap (Polynomial ℤ) Habiro (h ^ s)

section
variable {K L : DerivedCategory (ModuleCat.{0} Habiro)}

theorem taylorTower_unit (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    IsIso (taylorTower.map (taylorCompletionUnit.app K)) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  rw [taylorCompletionUnit_app]
  exact (isTaylorCompletion_obj K).unit_reduction n.unop

theorem taylorTower_iso (f : K ⟶ L) (hf : IsIso ((Taylor).map f)) :
    IsIso (taylorTower.map f) := by
  have := taylorTower_unit K
  have := taylorTower_unit L
  apply (isIso_comp_right_iff _ (taylorTower.map (taylorCompletionUnit.app L))).mp
  rw [← taylorTower.map_comp, show f ≫ taylorCompletionUnit.app L =
    taylorCompletionUnit.app K ≫ (Taylor).map f from taylorCompletionUnit.naturality f,
    taylorTower.map_comp]
  infer_instance

end

variable (M : HabiroModel) (X : SmSch) (B : HyperModel ⊥ (chartRule X))
  (d : B.val ⟶ (M.model X).val)

/-- The map from all affine cochains to étale sections, before any
reduction or passage to the inverse limit. -/
def chartToEtale : Q.obj (A (chartNerve X)) ⟶ M.sections X :=
  (chartRealize X B).hom ≫ Q.map (limMap d)

theorem chartToEtale_iso (hd : B.unit ≫ d = (M.model X).unit) : IsIso ((Taylor).map (chartToEtale M X B d)) := by
  unfold chartToEtale
  erw [Functor.map_comp]
  exact IsIso.comp_isIso' ((Taylor).map_isIso (chartRealize X B).hom)
    (to_etale_after_completion M X B d hd)

theorem completedChartIdentification_map (hd : B.unit ≫ d = (M.model X).unit) :
    (completedChartIdentification M X B d hd).hom =
      (taylorIdentification (chartNerve_regular X)).hom ≫ (Taylor).map (chartToEtale M X B d) := by
  unfold chartToEtale
  erw [Functor.map_comp, ← Category.assoc, completedChartIdentification_hom, taylorChart_hom]
  rfl

/-- The derived tensor tower on the prescribed étale complex agrees
with the underlying complexes of the strict algebra tower. -/
def etalePowers (hd : B.unit ≫ d = (M.model X).unit) : taylorTower.obj (M.sections X) ≅ powerDiagram (chartNerve X) :=
  (@asIso _ _ _ _ _ (taylorTower_iso _ (chartToEtale_iso M X B d hd))).symm ≪≫
    powerDiagramIso (chartNerve_regular X)

theorem etalePowers_map (hd : B.unit ≫ d = (M.model X).unit) :
    taylorTower.map (chartToEtale M X B d) ≫ (etalePowers M X B d hd).hom =
      (powerDiagramIso (chartNerve_regular X)).hom := by
  have := taylorTower_iso _ (chartToEtale_iso M X B d hd)
  unfold etalePowers
  exact IsIso.hom_inv_id_assoc _ _

theorem etalePowers_unit (hd : B.unit ≫ d = (M.model X).unit) (n : ℕᵒᵖ) :
    ((τ).obj (Q.obj (A (chartNerve X)))).map
        ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (taylorTower.map (chartToEtale M X B d)).app n ≫
        (etalePowers M X B d hd).hom.app n =
      (derivedTensorProductRightUnitorIso (Q.obj (A (chartNerve X)))).hom ≫
        Q.map (Amap ((reductions H (chartNerve X)).π.app n)) := by
  erw [← NatTrans.comp_app, etalePowers_map, powerDiagramIso_unit]

end Masullo.Complete.EInfinity.HabiroFamily
