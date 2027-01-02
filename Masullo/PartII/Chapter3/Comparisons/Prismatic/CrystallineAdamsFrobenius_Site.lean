module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineAdamsFrobenius_Roos

/-!
# Frobenius on the section complex

Paper: Complete Theorem II.3.8.2.1, p. 208. Lowering the scalar universe
commutes with the action induced by the δ-rings of the pointed tests.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TauCeti
open Masullo.Roos HomologicalComplex SectionModels

attribute [local instance] HasDerivedCategory.standard

universe u
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)
local notation "A" => P.obj.carrier
local notation "σ" => DeltaRing.frobenius l A
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F

/-- Frobenius applied to the last ring of each string of pointed tests. -/
@[expose] def sectionFrobC :
    sectionObjC P X ⟶ (mc (ModuleCat.restrictScalars.{u+1} σ)).obj (sectionObjC P X) :=
  (mc (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom)).map
    (roosSemilinear (σ).ulift (deltaPre P X) (deltaPreFrob P X))

/-- Frobenius on the Roos realization is intertwined with the intrinsic Frobenius
by the composite of scalar lowering, the derived limit comparison and sheafification. -/
theorem sectionFrobC_deltaFrob :
    let L := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom
    let c := act L (L := complexFunctor.obj (deltaPre P X)) (𝟙 _) ≫
      (testLowerSections A).map (roosLim (deltaPre P X)) ≫ (testSheafification P).app (op X)
    c ≫ deltaFrob P X =
      act (ModuleCat.restrictScalars.{u+1} σ) (sectionFrobC P X) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map c := by
  intro L c
  let F := ModuleCat.restrictScalars.{u+1} (σ).ulift.{u+1,u+1}
  let R := ModuleCat.restrictScalars.{u+1} σ
  let M := complexFunctor.obj (deltaPre P X)
  let φ := roosSemilinear (σ).ulift.{u+1,u+1} (deltaPre P X) (deltaPreFrob P X)
  let g := roosSheafMap (flatTopology P X) (deltaPre P X)
  have hc : c = act L (L := M) (𝟙 _) ≫ (df L).map g := by
    unfold g roosSheafMap
    erw [Plus.ι.map_comp, (df L).map_comp (Plus.ι.map _)]
    rfl
  have h : act L (L := M) (𝟙 _) ≫ (df L).map (act F φ) ≫
        (F.mapDerivedCategoryCompIso L).hom.app (Q.obj (M.extend emb)) =
      act R (sectionFrobC P X) ≫ (df R).map (act L (L := M) (𝟙 _)) ≫
        (L.mapDerivedCategoryCompIso R).hom.app (Q.obj (M.extend emb)) := by
    erw [act_comp, act_comp L R (sectionFrobC P X) (L := sectionObjC P X) (M := M) (𝟙 _),
      Category.id_comp]
    rfl
  have hx := (F.mapDerivedCategoryCompIso L).hom.naturality g
  have hy := (L.mapDerivedCategoryCompIso R).inv.naturality g
  dsimp only [Functor.comp_map] at hx hy
  have hg := roosSheafMap_semilinear (flatTopology P X) (σ).ulift.{u+1,u+1}
    (deltaPre P X) (deltaPreFrob P X) (deltaOFrob P X)
    (toSheafify_sheafifyLift _ _ ((sheafCompose (flatTopology P X) F).obj (deltaO P X)).property)
  rw [hc, deltaFrob_def]
  unfold twistLiftIso
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc (act L _),
    ← Functor.map_comp_assoc, hg, (df L).map_comp,
    Category.assoc ((df L).map _), ← Category.assoc ((df L).map ((df F).map _)), hx,
    Category.assoc ((F.mapDerivedCategoryCompIso L).hom.app _), hy]
  erw [← Category.assoc _ ((F.mapDerivedCategoryCompIso L).hom.app _),
    ← Category.assoc (act L _), h, Category.assoc (act R _), Category.assoc ((df R).map _),
    Iso.hom_inv_id_app_assoc, (df R).map_comp (act L _)]
  rfl

end Masullo.Foundations.PrismaticSite
