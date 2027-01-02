module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeModels
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Rows

/-!
# From Roos cochains on pairs to the iterated chart limit

Paper: Complete, Theorem II.3.8.2.1, pp. 208–209. Compare the two models on the
whole product of the chart category with the simplex category. Keep the comparison
in nonnegative degrees so it can also act on the coefficient direction of a total complex.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite Fibre.Transpose
attribute [local instance] HasDerivedCategory.standard diagram_injectives openLimits
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

local notation "emb" => ComplexShape.embeddingUpNat
local notation "lc" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

section Small
variable {D : I ⥤ ModuleCat.{u} R} (J : InjectiveResolution D)

/-- The chosen lift of the augmentation before extending by zero. -/
@[expose] def lift : cobar D ⟶ J.cocomplex :=
  (CochainComplex.exists_desc_of_quasiIso (cobarι D) J.ι).choose

theorem lift_fac : cobarι D ≫ lift J = J.ι :=
  (CochainComplex.exists_desc_of_quasiIso (cobarι D) J.ι).choose_spec

theorem lift_quasiIso : QuasiIso (lift J) :=
  (quasiIso_iff_comp_left (cobarι D) _).mp (by rw [lift_fac]; infer_instance)

theorem extend_lift : extendMap (lift J) emb = Fibre.Transpose.comparison J := rfl

theorem extend_lift_fac : Fibre.Transpose.augmentation D ≫ extendMap (lift J) emb = J.ι' :=
  Fibre.Transpose.comparison_fac J

theorem realize_eq :
    realize J = Q.map (strings D).hom ≫ Q.map ((lc).map (extendMap (lift J) emb)) := rfl

/-- On every original degree, the strict map is the inverse limit-cone
identification transported along extension by zero. -/
theorem strings_f (D : I ⥤ ModuleCat.{u} R) (n : ℕ) (i : ℤ) (h : (emb).f n = i) :
    (strings D).hom.f i = ((complexFunctor.obj D).extendXIso emb h).hom ≫
      (limCobarIso D).inv.f n ≫ lim.map ((cobar D).extendXIso emb h).inv :=
  extendMap_mapHomologicalComplexExtendIso_f lim _ (limCobarIso D).inv emb h

/-- The injective model of the small derived limit, oriented from derived
sections to the localized limit complex. Its inverse uses the derived unit. -/
@[expose] def singleLimit : derivedRow D ≅ Q.obj ((lc).obj J.cochainComplex) :=
  let L : CochainComplex (InjectiveObject (I ⥤ ModuleCat.{u} R)) ℤ :=
    liftObjectProperty _ J.cochainComplex (fun _ => inferInstance)
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (J.cochainComplex.IsStrictlyGE 0)
  let Z := (InjectiveObject.ι _).mapCochainComplexPlus.obj ⟨L, 0, hL⟩
  let F := lim (J := I) (C := ModuleCat.{u} R)
  have h : IsIso (Q.map J.ι') := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  let e : (Plus.singleFunctor _ 0).obj D ≅ Plus.Q.obj Z :=
    Plus.ι.preimageIso (((Plus.singleFunctorιIso _ 0) ≪≫ singleFunctorIsoCompQ _ 0).app D ≪≫
      @asIso _ _ _ _ (Q.map J.ι') h)
  Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso e ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app Z)).symm)

theorem singleLimit_inv : (singleLimit J).inv = rowUnit J.ι' := rfl

/-- Compare the two inverse model maps using the same strict augmentation. -/
theorem roos_singleLimit
    (hD : letI := augmentation_quasi D
      (Fibre.roosIso D).inv = Q.map (strings D).hom ≫ rowUnit (Fibre.Transpose.augmentation D)) :
    (Fibre.roosIso D).inv ≫ (singleLimit J).hom = realize J := by
  apply (cancel_mono (singleLimit J).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, singleLimit_inv]
  exact hD.trans (realize_unit J).symm

/-- The small comparison in terms of the actual nonnegative lift. -/
theorem roos_singleLimit_eq
    (hD : letI := augmentation_quasi D
      (Fibre.roosIso D).inv = Q.map (strings D).hom ≫ rowUnit (Fibre.Transpose.augmentation D)) :
    (Fibre.roosIso D).inv ≫ (singleLimit J).hom =
      Q.map (strings D).hom ≫ Q.map ((lc).map (extendMap (lift J) emb)) :=
  (roos_singleLimit J hD).trans (realize_eq J)

end Small

section Product
variable {D : I × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D)

local notation "A" => Functor.mapHomologicalComplex
  (Functor.ran (CategoryTheory.Prod.fst I SimplexCategory) (H := ModuleCat R)) (ComplexShape.up ℕ)
local notation:max "L" K:arg => largeDiagram (Functor.obj A (InjectiveResolution.cocomplex K))
local notation:max "roosZ" V:arg => HomologicalComplex.extend (Functor.obj complexFunctor V) emb
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The strict map from the raised Roos complex into the iterated limit. -/
@[expose] def coneMap :
    (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (roosZ D) ⟶ (lc).obj (L J).obj :=
  (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map
    ((strings D).hom ≫ (lc).map (extendMap (lift J) emb)) ≫ (projectionLimit J.cocomplex).hom

/-- Equivalently project the cobar resolution first, then apply the chosen
lift on the chart diagram. This is an equality before localization. -/
theorem coneMap_eq :
    coneMap J = (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map (strings D).hom ≫
      (projectionLimit (cobar D)).hom ≫ (lc).map (largeMap ((A).map (lift J))).hom := by
  rw [coneMap, Functor.map_comp, Category.assoc, projectionLimit_natural]

/-- On the injective model, change universe and compute the iterated limit
before passing from strict sections to derived sections. -/
theorem realize_projection :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    U.mapDerivedCategoryFactors.inv.app (roosZ D) ≫ U.mapDerivedCategory.map (realize J) ≫
      (projectionIso J).hom = Q.map (coneMap J) ≫ chartUnit (L J) := by
  intro U
  let f := (strings D).hom ≫ (lc).map (extendMap (lift J) emb)
  have hf : realize J = Q.map f := (realize_eq J).trans (Q.map_comp _ _).symm
  have h := U.mapDerivedCategoryFactors.hom.naturality f
  dsimp only [Functor.comp_map] at h
  change U.mapDerivedCategoryFactors.inv.app (roosZ D) ≫ U.mapDerivedCategory.map (realize J) ≫
      U.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (projectionLimit J.cocomplex).hom ≫
      chartUnit (L J) = Q.map ((mc U).map f ≫ (projectionLimit J.cocomplex).hom) ≫ _
  erw [hf, reassoc_of% h, Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc]

/-- Identify the small isomorphism used inside the raised product model
from its inverse formula. -/
theorem sourceProduct_hom
    (hJ : (sourceProductIso J).inv = (productChartIso J).inv ≫
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (rowUnit J.ι')) :
    (sourceProductIso J).hom =
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (singleLimit J).hom ≫
        (productChartIso J).hom := by
  apply (cancel_epi (sourceProductIso J).inv).mp
  rw [Iso.inv_hom_id, hJ, ← singleLimit_inv, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- After removing the simplex comparison the actual product isomorphism
gives the strict cone followed by the chart unit. -/
theorem roos_product
    (hD : letI := augmentation_quasi D
      (Fibre.roosIso D).inv = Q.map (strings D).hom ≫ rowUnit (Fibre.Transpose.augmentation D))
    (hJ : (sourceProductIso J).inv = (productChartIso J).inv ≫
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (rowUnit J.ι')) :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    U.mapDerivedCategoryFactors.inv.app (roosZ D) ≫ U.mapDerivedCategory.map (Fibre.roosIso D).inv ≫
      (sourceProductIso J).hom ≫ (chartSimplexIso J).inv =
        Q.map (coneMap J) ≫ chartUnit (L J) := by
  intro U
  have p : (productChartIso J).hom ≫ (chartSimplexIso J).inv = (projectionIso J).hom := by
    rw [productChartIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [sourceProduct_hom J hJ, Category.assoc, p, ← Functor.map_comp_assoc, roos_singleLimit J hD]
  exact realize_projection J

end Product
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct
