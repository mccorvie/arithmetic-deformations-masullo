module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraSite_Projection

/-!
# The whole affine and the completion unit

Paper: Complete I.2.1.2.1, pp. 55–56. On a whole affine the geometric projection
is invertible. In the coordinates supplied by the affine family it recovers
the canonical unit to the completed cohomology.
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


local notation "X(" R ")" => smoothSpec.obj (op R)
variable (R : SmoothZ)

/-- The coordinates coming from totalization and those of the affine family differ
precisely by the canonical unit. -/
theorem barIso_completion :
    (barIso (commonFamily.obj R)).hom ≫ affineUnderlying.hom.app R =
      habiroCohomologyUnit.app R := by
  have h : affineUnderlying.hom.app R =
      ((U).comparison HabiroFamily.normalization).hom.app (commonFamily.obj R) ≫
        commonCohomologyIso.hom.app R :=
    congrArg Iso.hom ((affineUnderlying_app R).trans
      (commonUnderlying_formula U HabiroFamily.normalization R))
  erw [barIso_hom, h, Category.assoc, Iso.inv_hom_id_app_assoc]
  exact commonCohomologyIso_unit R

/-- The projection to the whole affine, after passage through the geometric comparison. -/
theorem whole_affine :
    ∃ f : Edge (siteValue X(R)) (algebraOf U (commonFamily.obj R)),
      f.IsEquivalence ∧
      (forgetA).map (homMk f) ≫ (barIso (commonFamily.obj R)).inv =
        (siteIdentification X(R)).hom ≫ (affineIso R).hom := by
  have := (TotalLoc.derivedAlgebras HH).property
  obtain ⟨g, hg⟩ := chart_projection X(R) (SiteProduct.model X(R))
    (op (ChartSite.AffineEtale.whole R.obj))
  obtain ⟨f, hf⟩ := homMk_surjective (homMk (residue X(R)) ≫ homMk g)
  have he : (forgetA).map (homMk f) ≫ (barIso (commonFamily.obj R)).inv =
      (siteIdentification X(R)).hom ≫ (affineIso R).hom := by
    erw [hf, Functor.map_comp, Category.assoc, hg, ← Category.assoc, residue_sections,
      Category.assoc, affineIso_hom]
    rfl
  refine ⟨f, ?_, he⟩
  apply (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk f).mpr
  have hm : IsIso ((forgetA).map (homMk f)) := by
    apply (isIso_comp_right_iff _ (barIso (commonFamily.obj R)).inv).mp
    erw [he]
    exact IsIso.comp_isIso' (siteIdentification X(R)).isIso_hom (affineIso R).isIso_hom
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (homMk f) (algebraToDerived HH)
    hm (algebraToDerived_reflectsIsomorphisms HH)

/-- Paper: Complete I.2.1.2.1, pp. 55–56, second line. The algebra equivalence
on a whole affine gives the canonical map to the completed complex, via the
fixed underlying isomorphism of the affine family. -/
theorem affine_comparison :
    ∃ f : Edge (siteValue X(R)) (algebraOf U (commonFamily.obj R)),
      f.IsEquivalence ∧
      ∀ e : habiroCohomology ≅ habiroCohomologyComplex ⋙ Q,
        habiroCohomologyUnit ≫ e.hom =
          Functor.whiskerRight habiroCohomologyComplexUnit Q →
        (siteIdentification X(R)).inv ≫ (forgetA).map (homMk f) ≫
            affineUnderlying.hom.app R ≫ e.hom.app R = (rawChartAffineIso R).hom := by
  obtain ⟨f, hf, he⟩ := whole_affine R
  refine ⟨f, hf, fun e h => ?_⟩
  have hc := NatTrans.congr_app h R
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app] at hc
  erw [← affineIso_nerveUnit, ← hc, ← barIso_completion, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ e.hom.app R) ?_
  refine congrArg (· ≫ affineUnderlying.hom.app R) ?_
  apply (cancel_mono (barIso (commonFamily.obj R)).inv).mp
  erw [Category.assoc, he, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
/-- One completion comparison works for all smooth affines. The equivalences
have the fixed underlying geometric maps of the raw chart comparison. -/
theorem simultaneous_affines :
    ∃ e : habiroCohomology ≅ habiroCohomologyComplex ⋙ Q,
      habiroCohomologyUnit ≫ e.hom = Functor.whiskerRight habiroCohomologyComplexUnit Q ∧
      ∀ B : SmoothZ, ∃ f : Edge (siteValue X(B)) (algebraOf U (commonFamily.obj B)),
        f.IsEquivalence ∧
        (siteIdentification X(B)).inv ≫ (forgetA).map (homMk f) ≫
            affineUnderlying.hom.app B ≫ e.hom.app B = (rawChartAffineIso B).hom := by
  obtain ⟨e, he, _⟩ := habiroCohomologyComplex_comparison
  refine ⟨e, he, fun B => ?_⟩
  obtain ⟨f, hf, h⟩ := affine_comparison B
  exact ⟨f, hf, h e he⟩

end Masullo.Complete.EInfinity.HabiroFamily
