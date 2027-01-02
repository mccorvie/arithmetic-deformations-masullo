module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_MarkedSections
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProjectionIso
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Resolved

/-!
# The raised product limit and alternating cofaces

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Compute the diagram on pairs by
the two edge maps into the total complex of a resolution. Keep the action on maps
throughout, so that the comparison applies to changes of marked family.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem pasteSource {B : Type*} [Category* B] {a b c d e f : B}
    {u : a ⟶ b} {v : c ⟶ d} {w : e ⟶ f} {l : a ⟶ c} {r : b ⟶ d} {s : c ⟶ e} {t : d ⟶ f}
    (h : u ≫ r = l ≫ v) (k : v ≫ t = s ≫ w) : u ≫ r ≫ t = (l ≫ s) ≫ w := by
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] {X Y : C} (J : InjectiveResolution X) (K : InjectiveResolution Y)

private def boundedResolution : CochainComplex.Plus C :=
  ⟨J.cochainComplex, 0, inferInstanceAs (J.cochainComplex.IsStrictlyGE 0)⟩

private def resolveSingle : (Plus.singleFunctor C 0).obj X ≅ Plus.Q.obj (boundedResolution J) :=
  have hz : IsIso (Q.map J.ι') := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  Plus.ι.preimageIso (((Plus.singleFunctorιIso C 0) ≪≫ singleFunctorIsoCompQ C 0).app X ≪≫
    @asIso _ _ _ _ (Q.map J.ι') hz)

private theorem resolveSingle_natural {f : X ⟶ Y} (x : InjectiveResolution.Hom J K f) :
    (Plus.singleFunctor C 0).map f ≫ (resolveSingle K).hom =
      (resolveSingle J).hom ≫ Plus.Q.map
        (ObjectProperty.homMk x.hom' : boundedResolution J ⟶ boundedResolution K) := by
  apply Plus.ι.map_injective
  simp only [resolveSingle, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom]
  have h := ((Plus.singleFunctorιIso C 0) ≪≫ singleFunctorIsoCompQ C 0).hom.naturality f
  have t := congrArg Q.map x.ι'_comp_hom'
  rw [Functor.map_comp, Functor.map_comp] at t
  exact pasteSource h t.symm

private theorem unit_iso : IsIso (F.rightDerivedFunctorPlusUnit.app (boundedResolution J)) := by
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ J.cochainComplex (fun _ => inferInstance)
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (J.cochainComplex.IsStrictlyGE 0)
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj ⟨L, 0, hL⟩)))

private def singleLimit :
    (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.ι).obj X ≅
      Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) :=
  have := unit_iso F J
  Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso (resolveSingle J) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app (boundedResolution J))).symm)

private theorem singleLimit_natural {f : X ⟶ Y} (x : InjectiveResolution.Hom J K f) :
    (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.ι).map f ≫ (singleLimit F K).hom =
      (singleLimit F J).hom ≫ Q.map ((F.mapHomologicalComplex (.up ℤ)).map x.hom') := by
  have := unit_iso F J
  have := unit_iso F K
  let g : boundedResolution J ⟶ boundedResolution K := ObjectProperty.homMk x.hom'
  let U := F.rightDerivedFunctorPlusUnit
  let T := F.rightDerivedFunctorPlus
  suffices T.map ((Plus.singleFunctor C 0).map f) ≫ T.map (resolveSingle K).hom ≫
      inv (U.app (boundedResolution K)) =
      (T.map (resolveSingle J).hom ≫ inv (U.app (boundedResolution J))) ≫
        Plus.Q.map (F.mapCochainComplexPlus.map g) by
    exact (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map this).trans (Plus.ι.map_comp _ _))
  rw [← Category.assoc, ← Functor.map_comp, resolveSingle_natural J K x, Functor.map_comp,
    Category.assoc, Category.assoc]
  congr 1
  rw [← cancel_mono (U.app (boundedResolution K)), Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, Category.assoc]
  erw [U.naturality g, IsIso.inv_hom_id_assoc]
  rfl

end

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

/-- The functor used in the definition of `derivedRowIso`, including its map on
arbitrary diagram morphisms. -/
@[expose] def sourceRow (I : Type u) [SmallCategory I] (R : Type u) [CommRing R] :
    (I ⥤ ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Plus.singleFunctor _ 0 ⋙ (lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙ Plus.ι

local notation "P" => I × SimplexCategory

variable {D E : I × SimplexCategory ⥤ ModuleCat.{u} R}

/-- The derived limit on pairs computed using a specified resolution and the
two alternating cochain edge maps. -/
def sourceProductIso (J : InjectiveResolution D) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj (derivedRow D) ≅
      chartLimit (largeDiagram (simplexComplex.obj D)) :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.mapIso
    (singleLimit (lim (J := P) (C := ModuleCat.{u} R)) J) ≪≫ productChartIso J

/-- Change the diagram and the resolution simultaneously. -/
theorem sourceProductIso_natural (J : InjectiveResolution D) (K : InjectiveResolution E)
    (f : D ⟶ E) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map ((sourceRow _ R).map f) ≫
        (sourceProductIso K).hom =
      (sourceProductIso J).hom ≫ chartLimitMap (largeMap (simplexComplex.map f)) := by
  let x := CrystallineTower.Coherent.extension f J K
  have h := congrArg (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map
    (singleLimit_natural (lim (J := P) (C := ModuleCat.{u} R)) J K x)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact pasteSource h (productChartIso_natural J K x)

/-- The inverse product comparison uses the derived unit on the given
resolution followed by the inverse localized resolution map. -/
theorem sourceProductIso_inv (J : InjectiveResolution D) :
    let Z : CochainComplex.Plus (P ⥤ ModuleCat.{u} R) := ⟨J.cochainComplex, 0, inferInstance⟩
    let F := lim (J := P) (C := ModuleCat.{u} R)
    letI : IsIso (Q.map J.ι') := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    let e : (Plus.singleFunctor _ 0).obj D ≅ Plus.Q.obj Z :=
      Plus.ι.preimageIso (((Plus.singleFunctorιIso _ 0) ≪≫ singleFunctorIsoCompQ _ 0).app D ≪≫
        asIso (Q.map J.ι'))
    (sourceProductIso J).inv = (productChartIso J).inv ≫
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map
        (Plus.ι.map (F.rightDerivedFunctorPlusUnit.app Z ≫ F.rightDerivedFunctorPlus.map e.inv)) := by
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent
