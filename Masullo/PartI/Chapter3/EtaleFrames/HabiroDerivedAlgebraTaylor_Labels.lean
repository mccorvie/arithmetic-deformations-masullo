module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Residue
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Paired

/-!
# The comparison to étale hypercohomology on labelled diagrams

Paper: Complete I.3.2.1.4, p. 85. For the site comparison used by the
algebra construction, identify the map before completion. The computation
takes place on the derived limit of the diagram of labelled presentations.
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

variable (M : HabiroModel) (X : SmSch) (B : HyperModel ⊥ (chartRule X))
local notation "p" => forgetGenerators X
local notation "L" => ChartSite.derivedLimit Habiro (Label (etaleRings X))

/-- The map to étale sections agrees on the entire derived limit with the
geometric site map followed by the resolution lift. -/
theorem residue_to_etale (d : B.val ⟶ (M.model X).val)
    (hd : B.unit ≫ d = (M.model X).unit) :
    (SiteMultiplication.e X B).hom ≫ Q.map (limMap d) =
      siteToEtale SiteMultiplication.charts M X := by
  obtain ⟨hb, he⟩ := comparison_sections X B
  let G := (p) ⋙ B.val
  let a := labelToRule (etaleRings X) ≫ Functor.whiskerLeft (p) B.unit
  let k : labelComplex X ⟶ diagramPlus G hb := ObjectProperty.homMk (toDiagramComplex a)
  let s := SiteMultiplication.e X B
  let t := Q.map (limit.pre B.val (p)) ≫ limitToDerivedLimit G hb
  have st : s.hom ≫ t =
      (ιD).map (SiteMultiplication.charts.iso (diagram X)
        (chartAlgebras_surjectivePrecision (etaleRings X))).hom ≫
          (ιD).map ((L).map (DerivedCategory.Plus.Q.map k)) := he
  let v : diagramPlus G hb ⟶ diagramPlus (M.onLabels X) (M.onLabels_bounded X) :=
    ObjectProperty.homMk (toDiagramComplex (Functor.whiskerLeft (p) d))
  have kv : k ≫ v = M.labelMap X := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext c
    exact congrArg (fun f => (f.app c).f n)
      ((Category.assoc _ _ _).trans (congrArg (labelToRule (etaleRings X) ≫ ·)
        ((Functor.whiskerLeft_comp (p) B.unit d).symm.trans
          (congrArg (Functor.whiskerLeft (p)) hd))))
  have pre : limMap d ≫ limit.pre (M.model X).val (p) =
      limit.pre B.val (p) ≫ limMap (Functor.whiskerLeft (p) d) := by
    apply limit.hom_ext
    intro c
    erw [Category.assoc, limit.pre_π, limMap_π, Category.assoc, limMap_π, limit.pre_π_assoc]
    rfl
  have := M.sectionsToLabels_isIso X
  apply (cancel_mono (M.sectionsToLabels X)).mp
  erw [siteToEtale, Category.assoc (SiteMultiplication.e X B).hom, Category.assoc _ (inv (M.sectionsToLabels X)),
    IsIso.inv_hom_id, Category.comp_id,
    HabiroModel.sectionsToLabels, ← Category.assoc ((Q).map (limMap d)),
    ← (Q).map_comp, pre, (Q).map_comp, Category.assoc _ ((Q).map (limMap _)),
    QOmegaAlgebra.Paired.limit_natural _ hb _, ← Category.assoc ((Q).map (limit.pre _ _))]
  change s.hom ≫ t ≫ (ιD).map ((L).map (DerivedCategory.Plus.Q.map v)) = _
  erw [← Category.assoc s.hom, st, ← (ιD).map_comp, ← (ιD).map_comp, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, kv]

end Masullo.Complete.EInfinity.HabiroFamily
