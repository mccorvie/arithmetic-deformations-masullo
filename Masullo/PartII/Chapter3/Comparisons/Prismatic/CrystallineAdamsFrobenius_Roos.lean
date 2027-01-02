module

public import Masullo.Foundations.PrismaticSite.SectionDiagram
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ScalarUnit
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Semilinear maps on the Roos model for derived sections

Paper: Complete Theorem II.3.8.2.1, p. 208. The coefficient map can lie over
any endomorphism of the base. The proof compares two constructions of the
derived scalar comparison by their units, then applies it to the cobar resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Roos HomologicalComplex SectionModels
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

-- The unit comparison of SectionDiagram_Models, now with a semilinear
-- morphism into the restricted object in place of an isomorphism.
section BaseUnits
open Stacks.Cohomology.BoundedBelowComplexes
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation:max "rf" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation:max "mp" F:arg => CategoryTheory.Functor.mapCochainComplexPlus F
local notation:max "ru" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation:max "un" F:arg => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation:max "loc" F:arg => Plus.quotientCompQhIso F
local notation:max "qh" K:arg => CategoryTheory.Functor.obj (HomotopyCategory.Plus.quotient _) K
local notation:max "hfac" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "pdf" F:arg => CategoryTheory.Functor.mapDerivedCategoryPlus F
section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

private theorem factorPlus [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus A) :
    (loc B).inv.app ((mp F).obj K) ≫ (hfac F).inv.app (qh K) =
      (plusFactors F).inv.app K ≫ (pdf F).map ((loc A).inv.app K) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have h := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom F K.obj
  have eh : (F.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫
          (quotientCompQhIso B).app ((mz F).obj K.obj)) =
      F.mapDerivedCategory.mapIso ((quotientCompQhIso A).app K.obj) ≪≫ F.mapDerivedCategoryFactors.app K.obj :=
    Iso.ext h
  exact congrArg Iso.inv eh

private theorem unitPlus [EnoughInjectives A] (K : CochainComplex.Plus A) :
    (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫ (un F).app (qh K) ≫
      (rf F).map ((loc A).hom.app K) := by
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app K = 𝟙 _ := rfl
  have aux : (ru F).app K = (loc B).inv.app ((mp F).obj K) ≫
      Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
      (un F).app (qh K) ≫ (rf F).map ((loc A).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  rw [aux]
  erw [h, Plus.Qh.map_id, Category.id_comp]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem factorPlusHom (K : CochainComplex.Plus A) :
    (loc A').hom.app ((mp α).obj K) ≫ (plusFactors α).inv.app K =
      (hfac α).inv.app (qh K) ≫ (pdf α).map ((loc A).hom.app K) := by
  apply (cancel_epi ((loc A').inv.app ((mp α).obj K))).mp
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc, factorPlus, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, (pdf α).map_id, Category.comp_id]

private theorem unit_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : CochainComplex.Plus A) :
    (ru G).app ((mp α).obj K) ≫ (rf G).map ((plusFactors α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Q.obj K) =
      Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
        (plusFactors β).inv.app ((mp F).obj K) ≫ (pdf β).map ((ru F).app K) := by
  let d := derivedBaseChangePlusIso α β F G e ha
  have hd := d.hom.naturality ((loc A).hom.app K)
  dsimp only [Functor.comp_map] at hd
  have he := (loc B').inv.naturality (e.hom.mapCochainComplexPlus.app K)
  dsimp only [Functor.comp_map] at he
  have h := scalar_unit α β F G e ha (qh K)
  erw [unitPlus G, unitPlus F, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    factorPlusHom, Functor.map_comp, Category.assoc ((rf G).map _), hd,
    ← Category.assoc _ (d.hom.app _), ← Category.assoc ((un G).app _), h]
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((loc B').inv.app _), factorPlus β ((mp F).obj K),
    Category.assoc, (pdf β).map_comp ((loc B).inv.app _), (pdf β).map_comp ((un F).app _)]
end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

private theorem post_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) :
    Functor.whiskerLeft Plus.Q (postDerived F β) ≫
      Functor.whiskerLeft Plus.Q (derivedBaseChangePlusIso α β F G e ha).inv ≫
      Functor.whiskerRight (plusFactors α).hom (rf G) =
    transfer (F ⋙ β) G α e.inv := by
  apply transfer_ext
  intro K
  let b := derivedBaseChangePlusIso α β F G e ha
  have h := unit_exchange α β F G e ha K
  have hc : e.inv.mapCochainComplexPlus.app K ≫ e.hom.mapCochainComplexPlus.app K = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (e.inv.mapHomologicalComplex (.up ℤ)).app K.obj ≫
      (e.hom.mapHomologicalComplex (.up ℤ)).app K.obj = 𝟙 _
    rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, e.inv_hom_id,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  rw [transfer_unit, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, ← Category.assoc, postDerived_unit,
    ← Category.assoc]
  apply (cancel_mono ((rf G).map ((plusFactors α).inv.app K))).mp
  apply (cancel_mono (b.hom.app (Plus.Q.obj K))).mp
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc _ ((plusFactors α).hom.app K), Iso.hom_inv_id_app,
    (rf G).map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id, h,
    ← Plus.Q.map_comp_assoc, hc, Plus.Q.map_id, Category.id_comp]

end

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [EnoughInjectives B]
  (α : A ⥤ A) [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B) [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive]

private theorem singleTwist_comp {M : A} (v : M ⟶ α.obj M) :
    singleTwist α v ≫ (plusFactors α).hom.app (inDegreeZero M) ≫
      Plus.Q.map (singleMap α (M := M) (𝟙 _)) =
    Plus.Q.map (singleMap (𝟭 A) v) := by
  apply Plus.ι.map_injective
  change (Q.map (_ ≫ _) ≫ α.mapDerivedCategoryFactors.inv.app _) ≫
    α.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (singleMap α (M := M) (𝟙 _)).hom =
    Q.map (singleMap (𝟭 A) v).hom
  erw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp]
  apply congrArg Q.map
  dsimp only [singleMap, ObjectProperty.homMk_hom]
  erw [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_id, Category.comp_id,
    singleMapHomologicalComplex_id_hom_app, Category.id_comp]

private theorem transferTwist (e : α ⋙ F ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → F.rightAcyclic (α.obj I))
    {M : A} (v : M ⟶ α.obj M)
    (his : IsIso (transferZero (F ⋙ β) F α e.inv (M := M) (𝟙 _))) :
    (rf F).map (singleTwist α v) ≫
      (derivedBaseChangePlusIso α β F F e ha).hom.app (Plus.Q.obj (inDegreeZero M)) =
    transferZero F F (𝟭 A) (𝟙 F) v ≫
      inv (transferZero (F ⋙ β) F α e.inv (M := M) (𝟙 _)) ≫
      (postDerived F β).app (Plus.Q.obj (inDegreeZero M)) := by
  have hi : transfer F F (𝟭 A) (𝟙 F) = 𝟙 (Plus.Q ⋙ F.rightDerivedFunctorPlus) := by
    apply transfer_ext
    intro K
    rw [transfer_unit]
    change Plus.Q.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  have h := NatTrans.congr_app (post_exchange α β F F e ha) (inDegreeZero M)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  apply (cancel_mono ((derivedBaseChangePlusIso α β F F e ha).inv.app
    (Plus.Q.obj (inDegreeZero M)))).mp
  apply (cancel_mono ((rf F).map ((plusFactors α).hom.app (inDegreeZero M)))).mp
  have : IsIso (singleMap α (M := M) (𝟙 _)) := by
    let i : α.mapCochainComplexPlus.obj (inDegreeZero M) ≅ inDegreeZero (α.obj M) :=
      ObjectProperty.isoMk _ ((singleMapHomologicalComplex α (.up ℤ) 0).app M)
    have hi : singleMap α (M := M) (𝟙 _) = i.hom := by
      apply ObjectProperty.hom_ext
      dsimp only [singleMap]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [hi]
    infer_instance
  apply (cancel_mono ((rf F).map (Plus.Q.map (singleMap α (M := M) (𝟙 _))))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [← Category.assoc ((derivedBaseChangePlusIso α β F F e ha).inv.app _),
    ← Category.assoc ((postDerived F β).app _), h, IsIso.inv_hom_id, Category.comp_id,
    transferZero, hi, NatTrans.id_app, Category.id_comp, ← Functor.map_comp,
    ← Functor.map_comp, singleTwist_comp]
end
end BaseUnits

-- Use the cobar restriction and coefficient transfer of SectionDiagram
-- with a general semilinear map of coefficients.
section CobarPull
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
  {M : J ⥤ ModuleCat.{u+1} B} {N : J' ⥤ ModuleCat.{u+1} B}
  (F : J' ⥤ J) (e : F ⋙ M ⟶ N)

private theorem cbRes_limit (n : ℕ) :
    (limCobarXIso M n).inv ≫ limit.pre (cbObj M n) F ≫ lim.map (cbRes F e n) =
      ModuleCat.ofHom (X := (complexFunctor.obj M).X n) (Y := (complexFunctor.obj N).X n)
        (roosPullₗ F e n) ≫ (limCobarXIso N n).inv := by
  refine limit.hom_ext fun k => ?_
  have h (T : J ⥤ ModuleCat.{u+1} B) (l : J) :
      (limCobarXIso T n).inv ≫ limit.π (cbObj T n) l = (limCone T n).π.app l :=
    limit.isoLimitCone_inv_π _ _
  have h' : (limCobarXIso N n).inv ≫ limit.π (cbObj N n) k = (limCone N n).π.app k :=
    limit.isoLimitCone_inv_π _ _
  erw [Category.assoc, Category.assoc (limit.pre _ _), lim_map, limMap_π, limit.pre_π_assoc,
    ← Category.assoc, h, Category.assoc, h']
  refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext N fun σ g => ?_)
  rfl

end CobarPull

section CobarNatural
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
  {M : J ⥤ ModuleCat.{u+1} B} {N : J' ⥤ ModuleCat.{u+1} B}
  (F : J' ⥤ J) (e : F ⋙ M ⟶ N)

private theorem roosLim_natural :
    roosLim M ≫ transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F)
        (testConeRestriction B F) (M := M) e =
      Plus.Q.map (posMap (roosPullComplex F e)) ≫ roosLim N := by
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} B)).obj F
  have hw := posBefore_aug L (cobarι M) (cobarι N) e (cbPull F e) (cbRes_aug F e)
  have h := realMap_transfer lim lim L (testConeRestriction B F) _ _ e _ hw
  have ht := posAfter_transfer lim lim L (testConeRestriction B F) (cbPull F e)
    (limCobarIso M).inv (limCobarIso N).inv (roosPullComplex F e) (cbRes_limit F e)
  unfold roosLim
  erw [Category.assoc, h, ← Category.assoc, ← Plus.Q.map_comp, ht, Plus.Q.map_comp,
    Category.assoc]
  rfl

end CobarNatural

section GeneralChange
attribute [local instance] scalarRight
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J J' : Type (u+1)}
  [SmallCategory J] [SmallCategory J'] (T : GrothendieckTopology J) (σ : B →+* D)
  (N : Jᵒᵖ ⥤ ModuleCat.{u+1} D) (M : J' ⥤ ModuleCat.{u+1} B) (F : Jᵒᵖ ⥤ J')
  [PreservesFiniteLimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]
  [PreservesFiniteColimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]

/-- Naturality of the derived Roos comparison under a change of index category
and a semilinear change of coefficients, followed by sheafification.
The transformations on derived limits are the transfers defined by the ordinary cones. -/
theorem roosLim_semilinear_reindex (e : F ⋙ M ⟶ N ⋙ ModuleCat.restrictScalars.{u+1} σ)
    (v : (presheafToSheaf T _).obj (F ⋙ M) ⟶
      (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj ((presheafToSheaf T _).obj N))
    (hv : toSheafify T (F ⋙ M) ≫ v.hom =
      e ≫ Functor.whiskerRight (toSheafify T N) (ModuleCat.restrictScalars.{u+1} σ)) :
    roosLim M ≫ testDiagramRestriction M F ≫ testSheafComparison T B (F ⋙ M) ≫
        transferZero (globalSections B T) (globalSections B T) (𝟭 _) (𝟙 _) v ≫
        resSections T B D σ ((presheafToSheaf T _).obj N) =
      Plus.Q.map (posAfter (ModuleCat.restrictScalars.{u+1} σ)
        (roosPullComplex F e ≫ roosSc σ N)) ≫
      (plusFactors (ModuleCat.restrictScalars.{u+1} σ)).inv.app (pos (complexFunctor.obj N)) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map
        (roosLim N ≫ testSheafComparison T D N) := by
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} B)).obj F
  let S := presheafToSheaf T (ModuleCat.{u+1} B)
  let U := ModuleCat.restrictScalars.{u+1} σ
  have h := transfer_coeff lim lim (globalSections B T) L S (testConeRestriction B F)
    (testSheafCone T B) (M := M) e ((scSheaf T σ).app N)
  have he := transfer_end lim (globalSections B T) S (testSheafCone T B)
    (M := F ⋙ M) v
  have hp : posAfter U (roosPullComplex F e ≫ roosSc σ N) =
      posMap (roosPullComplex F e) ≫ posAfter U (roosSc σ N) := by
    apply ObjectProperty.hom_ext
    exact (congrArg (· ≫ (mapExtendIso U (complexFunctor.obj N) emb).inv)
      (extendMap_comp _ _ emb)).trans (Category.assoc _ _ _)
  erw [scCoeff T σ N e v hv] at h
  erw [← Category.assoc (testSheafComparison T B _), he,
    ← Category.assoc (testDiagramRestriction M F), h, Category.assoc (transferZero _ _ L _ _),
    ← Category.assoc (roosLim M), roosLim_natural, Category.assoc, scalarFormula T σ N, hp,
    Plus.Q.map_comp, Category.assoc (Plus.Q.map (posMap _))]

end GeneralChange

section Twisted
variable {B : Type (u+1)} [CommRing B] {J : Type (u+1)} [SmallCategory J]
  (T : GrothendieckTopology J) (σ : B →+* B) (M : Jᵒᵖ ⥤ ModuleCat.{u+1} B)
attribute [local instance] scalarRight

private theorem twist_eq (H : Sheaf T (ModuleCat.{u+1} B))
    (v : H ⟶ (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj H) :
    twistedAction T B σ H v = Plus.ι.map
      (transferZero (globalSections B T) (globalSections B T) (𝟭 _) (𝟙 _) v ≫
        resSections T B B σ H) := by
  let U := ModuleCat.restrictScalars.{u+1} σ
  have hi : IsIso (transferZero (globalSections B T ⋙ U) (globalSections B T)
      (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)) (restrictLimit T B B σ).hom (M := H) (𝟙 _)) :=
    instIsoResTransfer T B B σ H
  exact congrArg Plus.ι.map (transferTwist (sheafCompose T U) U (globalSections B T)
    (restrictLimit T B B σ).symm (twistAcyclic T B σ) v hi)

/-- Realization of the Roos resolution followed by the sheafification unit. -/
@[expose] def roosSheafMap :
    Q.obj ((complexFunctor.obj M).extend emb) ⟶
      Plus.ι.obj ((derivedGlobalSections B T).obj (Plus.Q.obj (inDegreeZero ((presheafToSheaf T _).obj M)))) :=
  Plus.ι.map (roosLim M ≫ testSheafComparison T B M)

/-- The action of a semilinear coefficient map on the Roos complex. -/
@[expose] def roosSemilinear (e : M ⟶ M ⋙ (ModuleCat.restrictScalars.{u+1} σ)) :
    complexFunctor.obj M ⟶ ((ModuleCat.restrictScalars.{u+1} σ).mapHomologicalComplex (.up ℕ)).obj
      (complexFunctor.obj M) :=
  roosPullComplex (𝟭 _) (G := M) e ≫ roosSc σ M

/-- Naturality of the derived diagram comparison for a semilinear endomorphism
and its extension to the associated sheaf. No flatness condition is needed. -/
theorem roosSheafMap_semilinear (e : M ⟶ M ⋙ (ModuleCat.restrictScalars.{u+1} σ))
    (v : (presheafToSheaf T _).obj M ⟶
      (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj ((presheafToSheaf T _).obj M))
    (hv : toSheafify T M ≫ v.hom = e ≫ Functor.whiskerRight (toSheafify T M) (ModuleCat.restrictScalars.{u+1} σ)) :
    roosSheafMap T M ≫ twistedAction T B σ ((presheafToSheaf T _).obj M) v =
      act (ModuleCat.restrictScalars.{u+1} σ) (roosSemilinear σ M e) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (roosSheafMap T M) := by
  let W := (Functor.whiskeringRight Jᵒᵖ _ _).obj (ModuleCat.restrictScalars.{u+1} σ)
  have : (ModuleCat.restrictScalars.{u+1} σ).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u+1} σ).isLeftAdjoint
  have : PreservesFiniteLimits W := ⟨fun _ _ _ =>
    whiskeringRight_preservesLimitsOfShape (ModuleCat.restrictScalars.{u+1} σ)⟩
  have : PreservesFiniteColimits W := ⟨fun _ _ _ =>
    whiskeringRight_preservesColimitsOfShape (ModuleCat.restrictScalars.{u+1} σ)⟩
  have h := roosLim_semilinear_reindex T σ M M (𝟭 _) e v hv
  erw [testDiagramRestriction_id, Category.id_comp] at h
  rw [twist_eq]
  unfold roosSheafMap
  erw [← Plus.ι.map_comp, Category.assoc, h, Plus.ι.map_comp, Plus.ι.map_comp,
    act, Category.assoc (Q.map (extendAfter _ _))]
  rfl

end Twisted

end Masullo.Foundations.PrismaticSite
