module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Strings
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeRoos
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdgesMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CechCriterion

/-!
# Semilinear arrows on lifted Roos complexes
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory DerivedCategory HomologicalComplex Masullo.Roos
open Masullo.Foundations.PrismaticSite SectionModels
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower CrystallineTower.Marked CrystallineTower.Finite.SimplexEdges
open Fibre.Transpose
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "df" F:arg => Functor.mapDerivedCategory F

variable {I : Type u} [SmallCategory I] {R S : Type u} [CommRing R] [CommRing S]

/-- The nonnegative Roos complex lifted as a whole in each degree. -/
@[expose] def cochains (D : I ⥤ ModuleCat.{u} R) :=
  (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj D)

section
variable {D : I ⥤ ModuleCat.{u} R} {E : I ⥤ ModuleCat.{u} S}
  (q : R →+* S) (a : D ⟶ E ⋙ ModuleCat.restrictScalars q)

/-- Apply the coefficient map on the final vertex of each string. -/
@[expose] def values : cochains D ⟶
    (mc (ModuleCat.restrictScalars.{u+1} q)).obj (cochains E) :=
  (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map (onStrings q a)

theorem values_apply (n : ℕ) (x : Cochains D n) (s : Fin (n+1) ⥤ I) :
    (((values q a).f n).hom (ULift.up x)).down s =
      (a.app (s.obj (Fin.last n))).hom (x s) := onStrings_apply q a n x s

/-- The induced semilinear map in the derived category. -/
@[expose] def transport :
    Q.obj ((cochains D).extend emb) ⟶ (df (ModuleCat.restrictScalars.{u+1} q)).obj
      (Q.obj ((cochains E).extend emb)) :=
  act (ModuleCat.restrictScalars.{u+1} q) (values q a)

/-- Lift a small complex before passage to the derived category. -/
@[expose] def lifted (D : I ⥤ ModuleCat.{u} R) :
    Q.obj ((cochains D).extend emb) ⟶ (df (ModuleCat.uliftFunctor.{u+1,u} R)).obj
      (Q.obj ((complexFunctor.obj D).extend emb)) :=
  act (ModuleCat.uliftFunctor.{u+1,u} R) (𝟙 (cochains D))

theorem lifted_eq (D : I ⥤ ModuleCat.{u} R) :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    lifted D = Q.map (mapHomologicalComplexExtendIso U (complexFunctor.obj D) emb).hom ≫
      U.mapDerivedCategoryFactors.inv.app _ := by
  intro U
  erw [lifted, act, extendAfter, extendMap_id, Category.id_comp, extend_exchange]
  rfl

/-- The two orders of acting on strings and changing the module universe
agree via the named derived scalar comparison. -/
theorem lifted_transport :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    let H := ModuleCat.restrictScalars.{u} q
    let L := ModuleCat.restrictScalars.{u+1} q
    lifted D ≫ (df U).map (act H (onStrings q a)) ≫
      (liftRestrictIso q).hom.app (Q.obj ((complexFunctor.obj E).extend emb)) =
    transport q a ≫ (df L).map (lifted E) := by
  intro U H L
  let T := ModuleCat.uliftFunctor.{u+1,u} S
  let Y := Q.obj ((complexFunctor.obj E).extend emb)
  have h₁ := act_comp H U (𝟙 (cochains D)) (onStrings q a)
  have h₂ := act_comp T L (values q a) (𝟙 (cochains E))
  erw [Category.id_comp] at h₁
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h₂
  erw [← cancel_mono ((Functor.mapDerivedCategoryCompIso T L).hom.app Y),
    liftRestrictIso_def, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id, h₁, h₂]
  rfl

/-- Change from lifted cochains to the given model of large sections. -/
@[expose] def model (J : InjectiveResolution D) :
    Q.obj ((cochains D).extend emb) ≅ largeSections J :=
  (raisedRoosIso D).symm ≪≫ (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.mapIso
    (Fibre.resolution J)

theorem model_hom (J : InjectiveResolution D) :
    (model J).hom = (raisedRoosIso D).inv ≫
      (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (Fibre.resolution J).hom := rfl

end

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}
  {D : I ⥤ CommAlgCat.{u} P.obj.carrier}
  (V : I ⥤ (Site P Y)ᵒᵖ) (e : V ⋙ deltaRings P Y ≅ D)

/-- Restriction to small tests before localization. -/
@[expose] def read : sectionObjC P Y ⟶ cochains (D ⋙ forgetMod P.obj.carrier) :=
  MarkedDescent.restrictStrings (deltaRings P Y ⋙ forgetMod P.obj.carrier) V
    (Functor.whiskerRight e.hom (forgetMod P.obj.carrier))

/-- Restriction to small tests in the given derived model. -/
@[expose] def restrict : RGammaDelta P Y ⟶ Q.obj ((cochains (D ⋙ forgetMod P.obj.carrier)).extend emb) :=
  (roosToDelta P Y).inv ≫ Q.map (extendMap (read V e) emb)

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
