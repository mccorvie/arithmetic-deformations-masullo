module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCone
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRestriction_Opens
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarProduct
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexCoordinates

/-!
# The chart edge of restriction to all chart-simplex pairs
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct

open CategoryTheory Limits HomologicalComplex DerivedCategory Masullo.Roos
open Masullo.Foundations.PrismaticSite.SectionModels CobarRestriction Fibre.Transpose
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite SimplexEdges
attribute [local instance] HasDerivedCategory.standard diagram_injectives openLimits
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
  AffineCris.cochainSigns

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  {D : I × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D)

local notation "Z₀" => complexFunctor.obj D
local notation "s" => evaluationCone D ≫ lift J

private theorem edge_lift :
    StrictCone.lift (coneEdge (I := I) (Z := Z₀) (s)) =
      (limCobarIso D).inv ≫ (mc lim).map (lift J) ≫ strict J.cocomplex := by
  ext n : 1
  apply limit.hom_ext
  intro i
  erw [StrictCone.lift_π, comp_f, comp_f, Category.assoc, Category.assoc, strict_π,
    ← Category.assoc _ (limit.π _ _), limMap_π, Category.assoc, ← Category.assoc,
    ← Category.assoc]
  rfl

private theorem edge_into :
    StrictCone.into (coneEdge (I := I) (Z := Z₀) (s)) =
      ((strings D).hom ≫ (mz lim).map (extendMap (lift J) emb)) ≫ strictInt J.cocomplex := by
  rw [StrictCone.into, extendAfter, extend_exchange, edge_lift, strictInt]
  change _ = ((extendMap (limCobarIso D).inv emb ≫
      (mapHomologicalComplexExtendIso lim (cobar D) emb).hom) ≫ _) ≫ _
  erw [Category.assoc, Category.assoc,
    ← Category.assoc ((mz lim).map _), mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc, extendMap_comp, extendMap_comp,
    Category.assoc, Category.assoc]

private theorem edge_raised :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    let W := (Functor.whiskeringRight I _ _).obj U
    StrictCone.into (Z := (mc U).obj Z₀) ((mc W).map (coneEdge (I := I) (Z := Z₀) (s))) ≫
        (mz lim).map (mapHomologicalComplexExtendIso W (L.obj J.cocomplex) emb).hom =
      (mapHomologicalComplexExtendIso U Z₀ emb).hom ≫
        (mz U).map ((strings D).hom ≫ (mz lim).map (extendMap (lift J) emb)) ≫
        raisedStrict J.cocomplex := by
  intro U W
  erw [StrictCone.into_raised, edge_into, Functor.map_comp _ (_ ≫ _), Category.assoc]
  rfl

/-- Compute the inverse product comparison after applying the coefficient
edge into the chosen injective resolution. -/
theorem coface_edge :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    let W := (Functor.whiskeringRight I _ _).obj U
    (cofaceRoosIso J).inv ≫ chartLimitMap (largeMap (resolutionJ J)) =
      Q.map (StrictCone.into (Z := (mc U).obj Z₀)
        ((mc W).map (coneEdge (I := I) (Z := Z₀) (s))) ≫
        (mz lim).map (mapHomologicalComplexExtendIso W (L.obj J.cocomplex) emb).hom) ≫
        chartUnit (largeDiagram (L.obj J.cocomplex)) := by
  intro U W
  have hp := projectionIso_product J (simplexResolution_edges J)
  have hs := sourceProduct_hom J (sourceProductIso_inv J)
  have hr := roos_singleLimit J (Fibre.roosIso_inv D)
  let g := (strings D).hom ≫ (mz lim).map (extendMap (lift J) emb)
  have hg : realize J = Q.map g := (realize_eq J).trans (Q.map_comp _ _).symm
  have hu := U.mapDerivedCategoryFactors.hom.naturality g
  dsimp only [Functor.comp_map] at hu
  rw [edge_raised, cofaceRoosIso, Iso.trans_inv, Iso.symm_inv, hs, raisedRoosIso]
  dsimp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    productChartIso, Iso.trans_hom]
  simp only [Category.assoc]
  erw [hp, ← Functor.map_comp_assoc, hr, hg, reassoc_of% hu, Iso.inv_hom_id_app_assoc,
    ← Q.map_comp_assoc, ← Q.map_comp_assoc, Category.assoc]
  rfl

end
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct
