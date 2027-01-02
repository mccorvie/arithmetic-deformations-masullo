module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedStringMaps
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeModels

/-!
# The semilinear projection on the resolved large sections
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory DerivedCategory HomologicalComplex Masullo.Roos
open Masullo.Foundations.PrismaticSite.SectionModels
open CrystallineTower CrystallineTower.Marked CrystallineTower.Finite.SimplexEdges
open Fibre.Transpose
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "df" F:arg => Functor.mapDerivedCategory F
variable {I : Type u} [SmallCategory I] {R S : Type u} [CommRing R] [CommRing S]
  {D : I ⥤ ModuleCat.{u} R} {E : I ⥤ ModuleCat.{u} S}
  (q : R →+* S) (a : D ⟶ E ⋙ ModuleCat.restrictScalars q)
  (J : InjectiveResolution D) (K : InjectiveResolution E)

private theorem resolved : (Fibre.roosIso D).inv ≫ (Fibre.resolution J).hom = realize J := by
  erw [← Iso.eq_comp_inv]
  erw [Fibre.resolution_inv, Fibre.roosIso_inv]
  exact (realize_unit J).symm

theorem model_realize :
    (model J).hom = lifted D ≫ (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (realize J) := by
  rw [model_hom, lifted_eq, raisedRoosIso]
  dsimp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv]
  simp only [Category.assoc]
  erw [← Functor.map_comp, resolved]
  exact (Category.assoc _ _ _).symm

private theorem small_projection :
    let H := ModuleCat.restrictScalars.{u} q
    realize J ≫ sectionMap q a J K = act H (onStrings q a) ≫ (df H).map (realize K) := by
  intro H
  erw [realize_sectionMap, act, extendAfter, extend_exchange, Category.assoc]
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. The semilinear projection between
independent resolutions acts on the final coefficient of every string. -/
theorem model_projection :
    (model J).hom ≫ largeProjection q a J K =
      transport q a ≫ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map (model K).hom := by
  let U := ModuleCat.uliftFunctor.{u+1,u} R
  let H := ModuleCat.restrictScalars.{u} q
  let L := ModuleCat.restrictScalars.{u+1} q
  have h := (liftRestrictIso q).hom.naturality (realize K)
  dsimp only [Functor.comp_map] at h
  rw [model_realize, model_realize, largeProjection]
  erw [Category.assoc (lifted D), ← Functor.map_comp_assoc, small_projection, Functor.map_comp,
    Category.assoc (U.mapDerivedCategory.map _), h, L.mapDerivedCategory.map_comp,
    ← Category.assoc _ ((liftRestrictIso q).hom.app _), ← Category.assoc (lifted D),
    lifted_transport, Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
