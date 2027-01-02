module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarAlgebra_Strict
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTranspose
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The class map on derived totals

Paper: Complete Theorem II.3.8.2.1, p. 208. Use the regularity of the
Roos terms to compute the derived tensor. We keep the class map itself
through extension by zero, universe change and localization.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra

open CategoryTheory DerivedCategory HomologicalComplex
open CochainComplex.DerivedExtensionScalars
open Masullo.ADIV.SmallModel Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.StringCobar (UniversalMap universalMap_zero)
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineCoefficientAlgebras MarkedDescent
attribute [local instance] HasDerivedCategory.standard Fibre.Transpose.extensionAdditive

universe u
variable {B : Type u} [CommRing B] (H : Ideal B)

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mz" A:arg => CategoryTheory.Functor.mapHomologicalComplex A (ComplexShape.up ℤ)
local notation:max "mn" A:arg => CategoryTheory.Functor.mapHomologicalComplex A (ComplexShape.up ℕ)

variable {I : Type u} [SmallCategory I] (D : I ⥤ CommAlgCat.{u} B)
local notation "F" => cartierFibre H
local notation "K" => Functor.obj (cochains B) (strings D)
local notation "L" => Functor.obj (cochains S) (strings (D ⋙ F))

/-- The map of alternating complexes induced by the strict class map. -/
@[expose] def classCochains : K ⟶ (mn (ModuleCat.restrictScalars.{u} q)).obj L :=
  (cochains B).map (classMap H D) ≫
    (Masullo.ADIV.StringCobar.cofaceIso (ModuleCat.restrictScalars.{u} q) (strings (D ⋙ F) ⋙ forgetMod S)).hom

private theorem classUniversal (h : Fibre.Regular H (D ⋙ forgetMod B)) (n : ℕ) :
    UniversalMap (ModuleCat.restrictScalars.{u} q) ((classCochains H D).f n) := by
  let X := (strings D).obj (SimplexCategory.mk n)
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor X H).toLinearEquiv.toModuleIso
  let a := (forgetMod S).mapIso (levelIso H D h (SimplexCategory.mk n))
  have hu := UniversalMap.unit (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q) ((forgetMod B).obj X)
  have he : ((classCochains H D).f n) ≫ (ModuleCat.restrictScalars.{u} q).map (a.symm ≪≫ e).hom =
      (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).unit.app ((forgetMod B).obj X) := by
    have hf : ((classCochains H D).f n) =
        (forgetMod B).map (quotientMap H X) ≫ (ModuleCat.restrictScalars.{u} q).map a.hom := by
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    erw [hf, Category.assoc, ← Functor.map_comp, Iso.trans_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hh := hu.comp_iso (a.symm ≪≫ e).symm
  erw [← he, Category.assoc, ← Functor.map_comp, Iso.symm_hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id] at hh
  exact hh

local notation "U" => ModuleCat.restrictScalars q

/-- The projection used on Roos complexes by the marked transpose calculation
is induced by the map of cosimplicial algebras, also in integral degrees. -/
theorem classCochains_roos :
    extendMap (classCochains H D) emb ≫ (mapHomologicalComplexExtendIso (U) (L) emb).hom =
      Fibre.Transpose.cochainMap q (Fibre.Transpose.classMap H D) := by
  have e : classCochains H D =
      Fibre.Transpose.onStrings q (Fibre.Transpose.classMap H D) := by
    apply HomologicalComplex.hom_ext
    exact fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [e]
  rfl

local notation "c" => Fibre.Transpose.cochainMap q (Fibre.Transpose.classMap H D)

private theorem integralUniversal (h : Fibre.Regular H (D ⋙ forgetMod B)) (i : ℤ) :
    UniversalMap (ModuleCat.restrictScalars.{u} q) ((c).f i) := by
  rw [← classCochains_roos]
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, rfl⟩ := hi
    rw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl]
    exact ((classUniversal H D h n).comp_iso ((L).extendXIso emb rfl).symm).iso_comp
      ((K).extendXIso emb rfl)
  exact universalMap_zero ((K).isZero_extend_X emb i fun n h => hi ⟨n, h⟩)
    ((L).isZero_extend_X emb i fun n h => hi ⟨n, h⟩) _

/-- The chain map out of the ordinary tensor, defined by the strict projection. -/
@[expose] def ordinary :
    (mz (ModuleCat.extendScalars.{u,u,u} q)).obj ((K).extend emb) ⟶ (L).extend emb :=
  (((ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm
    (c)

/-- The transpose formula in each degree of the complex. -/
theorem ordinary_unit (i : ℤ) :
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).homEquiv
      (((K).extend emb).X i) (((L).extend emb).X i) ((ordinary H D).f i) = (c).f i :=
  HomologicalComplex.congr_hom
    ((((ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).mapHomologicalComplex (.up ℤ)).homEquiv
      _ _).apply_symm_apply (c)) i

/-- Universality in each degree makes the transpose an isomorphism of complexes. -/
theorem ordinary_isIso (h : Fibre.Regular H (D ⋙ forgetMod B)) : IsIso (ordinary H D) := by
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} q
  have hi (i : ℤ) : IsIso ((ordinary H D).f i) := by
    obtain ⟨e, he⟩ := (UniversalMap.unit a (((K).extend emb).X i)).iso (integralUniversal H D h i)
    have hy : (ordinary H D).f i = e.hom :=
      (a.homEquiv _ _).injective ((ordinary_unit H D i).trans
        (he.symm.trans (a.homEquiv_unit _ _ e.hom).symm))
    rw [hy]
    exact e.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Apply localization, then raise the universe and commute restriction past it. -/
@[expose] def totalProjection :
    (raise B).obj ((smallTotal B).obj (strings D)) ⟶
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj
        ((raise S).obj ((smallTotal S).obj (strings (D ⋙ F)))) :=
  (raise B).map (Q.map (c) ≫ (U).mapDerivedCategoryFactors.inv.app ((L).extend emb)) ≫
    (Fibre.Transpose.exchange q).hom.app _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived tensor on the
regular model is computed by the total of the actual quotient algebras. -/
@[expose] def totalIso (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{u,u,u+1} q).functor.obj
        ((raise B).obj ((smallTotal B).obj (strings D))) ≅
      (raise S).obj ((smallTotal S).obj (strings (D ⋙ F))) := by
  let P := ModuleCat.uliftFunctor.{u+1,u} B
  let T := ModuleCat.uliftFunctor.{u+1,u} S
  let A := totalDerivedExtensionScalars.{u,u,u+1} q
  let X := (K).extend emb
  have hi := Fibre.comparison_regular.{u,u+1} H ((mz P).obj X) (h.imp_right (by
    rintro ⟨d, hd, he, hr⟩
    refine ⟨d, hd, he, fun i => ?_⟩
    exact (ULift.moduleEquiv (R := B) (M := X.X i)).isSMulRegular_congr d |>.mpr
      (Fibre.cochains_regular (D ⋙ forgetMod B) d hr i)))
  have ho := ordinary_isIso H D h
  exact A.functor.mapIso (P.mapDerivedCategoryFactors.app X) ≪≫
    asIso (A.comparison.app ((mz P).obj X)) ≪≫ Q.mapIso (Fibre.Transpose.tensorIso q X) ≪≫
    (T.mapDerivedCategoryFactors.app ((mz (ModuleCat.extendScalars.{u,u,u} q)).obj X)).symm ≪≫
    T.mapDerivedCategory.mapIso (Q.mapIso (asIso (ordinary H D)))

/-- The adjoint is precisely the localized, raised class map. -/
theorem totalIso_adjoint (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{u,u,u+1} q).adjunction.homEquiv _ _ (totalIso H D h).hom =
      totalProjection H D :=
  Fibre.Transpose.raised_transpose q ((K).extend emb) ((L).extend emb)
    (ordinary H D) (c) (ordinary_unit H D)

section Naturality
variable {D} {E : I ⥤ CommAlgCat.{u} B} (g : D ⟶ E)

local notation "gB" => CategoryTheory.Functor.map (smallReplacement I B) g
local notation "gS" => CategoryTheory.Functor.map (smallReplacement I S) (Functor.whiskerRight g (F))

/-- Naturality after localization, including restriction of the target scalars. -/
theorem totalProjection_natural :
    (raise B).map ((smallTotal B).map gB) ≫ totalProjection H E =
      totalProjection H D ≫ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map
        ((raise S).map ((smallTotal S).map gS)) := by
  let r := ModuleCat.restrictScalars.{u} q
  let j := (cochains S).map gS
  have a : CommSq ((cochains B).map gB) (classCochains H D) (classCochains H E)
      ((mn r).map j) := by
    constructor
    apply HomologicalComplex.hom_ext
    exact fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have b := ((emb).extendFunctor _).map_commSq a
  have t := CommSq.vert_inv
    (g := (mapHomologicalComplexExtendIso r _ emb).symm)
    (h := (mapHomologicalComplexExtendIso r _ emb).symm)
    (CommSq.mk (mapHomologicalComplexExtendIso_inv_naturality r _ j emb))
  have d := Q.map_commSq (b.vert_comp t)
  have v := CommSq.mk (r.mapDerivedCategoryFactors.inv.naturality (extendMap j emb))
  have e := CommSq.mk ((Fibre.Transpose.exchange q).hom.naturality (Q.map (extendMap j emb)))
  unfold totalProjection
  rw [← classCochains_roos, ← classCochains_roos]
  exact (((raise B).map_commSq (d.vert_comp v)).vert_comp e).w

/-- The derived tensor comparison is natural for all maps between regular diagrams. -/
theorem totalIso_natural (h : Fibre.Regular H (D ⋙ forgetMod B))
    (k : Fibre.Regular H (E ⋙ forgetMod B)) :
    (totalDerivedExtensionScalars.{u,u,u+1} q).functor.map
      ((raise B).map ((smallTotal B).map gB)) ≫ (totalIso H E k).hom =
    (totalIso H D h).hom ≫ (raise S).map ((smallTotal S).map gS) := by
  let a := (totalDerivedExtensionScalars.{u,u,u+1} q).adjunction
  apply (a.homEquiv _ _).injective
  erw [a.homEquiv_naturality_left _ (totalIso H E k).hom,
    a.homEquiv_naturality_right (totalIso H D h).hom, totalIso_adjoint H E k,
    totalIso_adjoint H D h]
  exact totalProjection_natural H g

end Naturality

open CrystallineTower.Marked

/-- The same projection on any two resolutions of the entire diagrams.
The right side uses the semilinear section map for the quotient ring homomorphism. -/
theorem totalIso_resolved (h : Fibre.Regular H (D ⋙ forgetMod B))
    (J : InjectiveResolution (D ⋙ forgetMod B))
    (Z : InjectiveResolution (D ⋙ cartierFibre H ⋙ forgetMod S)) :
    (totalDerivedExtensionScalars.{u,u,u+1} q).adjunction.homEquiv _ (largeSections Z)
      ((totalIso H D h).hom ≫ (raise S).map (Fibre.Transpose.realize Z)) =
    (raise B).map (Fibre.Transpose.realize J) ≫
      (raise B).map (CrystallineTower.sectionMap q (Fibre.Transpose.classMap H D) J Z) ≫
      (Fibre.Transpose.exchange q).hom.app (diagramSections Z) :=
  Fibre.transpose_on_sections q (Fibre.Transpose.classMap H D) J Z
    (ordinary H D) (ordinary_unit H D)

end Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra
