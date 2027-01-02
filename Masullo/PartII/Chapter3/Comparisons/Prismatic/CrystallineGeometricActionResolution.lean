module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochains
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricAcyclic
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge

/-!
# Geometric Frobenius on a single big resolution

Complete, Theorem II.3.8.2.1, pp. 208–209. We use a comparison from the
Frobenius pullback to the same big resolution, and a second comparison
from its restriction to a small resolution. The latter is also the map
used to evaluate on affine thickenings.

* `actionComparison L I` gives the comparison and both augmentation equations.
* `exists_compatibleRestriction I Z` gives one map usable with
  `evaluate_compatibleRestriction` and `sectionComparison_square`.
* `resolutionBaseIso` spells out the defining formula for `baseIso`, whose
  body is unavailable outside the defining module.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.CechSite.FinalCover Stacks.DerivedCategoryComparisons
open Stacks.SheafOfModules (uliftUnit)
open Evaluation SiteTower

universe u

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.Plus.quotient
local notation "qc" => quotientCompQhIso

section Resolution

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X)
  (Z : InjectiveResolution (P.obj X))

private theorem comparison_of_homotopy (t : (mc P).obj I.cochainComplex ⟶ Z.cochainComplex)
    (ht : Nonempty (Homotopy (((P.mapCochainComplexSingleFunctor 0).inv.app X ≫
      (mc P).map I.ι') ≫ t) Z.ι')) :
    P.mapHomotopyCategoryPlus.map (resolutionHom I) ≫
      (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map t) :
        P.mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj Z.plusObj) =
      (P.mapHomotopyCategoryPlusObjSingleIso 0 X).hom ≫ resolutionHom Z := by
  rw [← Iso.inv_comp_eq]
  apply ObjectProperty.hom_ext
  have e : (P.mapHomotopyCategoryPlusObjSingleIso 0 X).inv.hom =
      (HomotopyCategory.quotient B (.up ℤ)).map
        ((P.mapCochainComplexSingleFunctor 0).inv.app X) :=
    (HomotopyCategory.Plus.ι B).map_preimage _
  have h := HomotopyCategory.eq_of_homotopy _ _ ht.some
  rw [Category.assoc, Functor.map_comp, Functor.map_comp] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, e]
  exact h

variable [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

omit [EnoughInjectives A] in
-- The two bounded-below single-functor comparisons differ only by
-- identity factors after forgetting the boundedness proof.
private theorem single_eq :
    (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app X =
      (Plus.singleFunctorIsoCompQh A 0).hom.app X := by
  apply Plus.ι.map_injective
  have h : Plus.ι.map ((Plus.singleFunctorIsoCompQh A 0).hom.app X) =
      (Plus.singleFunctorιIso A 0 ≪≫ DerivedCategory.singleFunctorIsoCompQh A 0 ≪≫
        Functor.isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso A 0).symm
          DerivedCategory.Qh ≪≫
        Functor.isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor A 0)
          (Plus.QhCompιIsoιCompQh A).symm).hom.app X :=
    Plus.ι.map_preimage _
  rw [h]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom]
  change _ = 𝟙 _ ≫ _ ≫ Qh.map (𝟙 _) ≫ 𝟙 _
  erw [Qh.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  exact Plus.ι.map_preimage _

private theorem resolution_inv :
    (P.rightDerivedFunctorPlusInjectiveResolutionIso X I.toCochainComplexResolution).inv =
      (qc B).inv.app ((mc P).obj I.cochainComplex) ≫
        Plus.ι.map (P.rightDerivedFunctorPlusObjSingleIsoOfResolution (resolutionHom I)
          (isIso_Qh_map_resolutionHom I)
          (fun n => Functor.rightAcyclic_of_injective P (I.cochainComplex.X n))).inv := by
  have e : (Functor.singleFunctorPlusObjIsoQhOfIsIso (resolutionHom I)
      (isIso_Qh_map_resolutionHom I)) =
        CochainComplex.InjectiveResolution.qhIso X I.toCochainComplexResolution := by
    apply Iso.ext
    dsimp only [Functor.singleFunctorPlusObjIsoQhOfIsIso, Iso.trans_hom, Iso.app_hom, asIso_hom]
    rw [single_eq]
    rfl
  rw [Functor.rightDerivedFunctorPlusInjectiveResolutionIso_inv]
  dsimp only [Functor.rightDerivedFunctorPlusObjSingleIsoOfResolution, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, Functor.mapIso_inv, Functor.mapHomologicalComplexDerivedUnit,
    Functor.mapHomologicalComplexQhIso, Iso.app_inv]
  rw [e, Functor.map_comp, Category.assoc, Category.assoc]
  have h : (P.mapHomotopyCategoryFactors (.up ℤ)).inv.app I.cochainComplex = 𝟙 _ := rfl
  erw [h, Qh.map_id, Category.id_comp]
  rfl

end Resolution

section ChangeResolution

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (P : A ⥤ B) [P.Additive] (X : A)
  (R Z : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj X))

-- Naturality of the derived unit identifies the two resolution models.
private theorem resolution_change :
    (compareIso P R Z).hom ≫ (P.rightDerivedFunctorPlusInjectiveResolutionIso X Z).inv =
      (P.rightDerivedFunctorPlusInjectiveResolutionIso X R).inv := by
  have e : CochainComplex.InjectiveResolution.qhHom X R ≫
      Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk R.boundedBelow Z.boundedBelow
        (compareMap R Z)) = CochainComplex.InjectiveResolution.qhHom X Z := by
    rw [CochainComplex.InjectiveResolution.qhHom_eq_qhHomMk, Plus.qhHomMk_comp,
      CochainComplex.InjectiveResolution.qhHom_eq_qhHomMk]
    unfold Plus.qhHomMk
    congr 2
    apply ObjectProperty.hom_ext
    exact HomotopyCategory.eq_of_homotopy _ _ (compareMap_spec R Z).some
  have e₂ : Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk R.boundedBelow Z.boundedBelow
      (compareMap R Z)) ≫ (CochainComplex.InjectiveResolution.qhIso X Z).inv =
      (CochainComplex.InjectiveResolution.qhIso X R).inv := by
    rw [Iso.comp_inv_eq, Iso.eq_inv_comp]
    exact e
  rw [Functor.rightDerivedFunctorPlusInjectiveResolutionIso_inv,
    Functor.rightDerivedFunctorPlusInjectiveResolutionIso_inv]
  dsimp only [compareIso]
  rw [← Category.assoc, P.mapHomologicalComplexDerivedUnit_naturality R.boundedBelow Z.boundedBelow,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e₂]

end ChangeResolution

section Models

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {X Y : Plus A} (e : Y ≅ X) {E : Type*} [Category* E] [Abelian E]
  (G : E ⥤ A) [G.Additive] (I : CochainComplex.Plus E)
  (r : Y ≅ Plus.Qh.obj (G.mapHomotopyCategoryPlus.obj ((q _).obj I)))

local notation "J" => Functor.obj (Functor.mapHomotopyCategoryPlus G) (Functor.obj (q E) I)

private def readModel : Plus.ι.obj X ≅ Q.obj ((mc G).obj I.obj) :=
  Plus.ι.mapIso (e.symm ≪≫ r) ≪≫ (qc A).app ((mc G).obj I.obj)

private theorem readModel_inv {D : Type*} [Category* D] [Abelian D]
    (H : D ⥤ A) [H.Additive] (Z : CochainComplex.Plus D)
    (s : X ≅ Plus.Qh.obj (H.mapHomotopyCategoryPlus.obj ((q _).obj Z)))
    (t : (mc G).obj I.obj ⟶ (mc H).obj Z.obj)
    (ht : r.inv ≫ e.hom =
      Plus.Qh.map (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map t) :
        J ⟶ H.mapHomotopyCategoryPlus.obj ((q _).obj Z)) ≫ s.inv) :
    (readModel e G I r).inv = Q.map t ≫ (qc A).inv.app ((mc H).obj Z.obj) ≫ Plus.ι.map s.inv := by
  dsimp only [readModel, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv]
  rw [ht, Plus.ι.map_comp]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ Plus.ι.map s.inv) ((qc A).inv.naturality t).symm

private theorem readModel_square (U : A ⥤ A) [U.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (a : X ⟶ U.mapDerivedCategoryPlus.obj X) (k : ((mc G).obj I.obj) ⟶ (mc U).obj ((mc G).obj I.obj))
    (b : Y ⟶ U.mapDerivedCategoryPlus.obj Y)
    (ha : a = e.inv ≫ b ≫ U.mapDerivedCategoryPlus.map e.hom)
    (hb : b = r.hom ≫ Plus.Qh.map (ObjectProperty.homMk
        ((HomotopyCategory.quotient _ _).map k) :
          J ⟶ U.mapHomotopyCategoryPlus.obj (J)) ≫
      U.mapDerivedCategoryPlusFactorsh.inv.app (J) ≫ U.mapDerivedCategoryPlus.map r.inv) :
    Plus.ι.map a ≫ U.mapDerivedCategory.map (readModel e G I r).hom ≫
      U.mapDerivedCategoryFactors.hom.app ((mc G).obj I.obj) = (readModel e G I r).hom ≫ Q.map k := by
  have h : a ≫ U.mapDerivedCategoryPlus.map (e.inv ≫ r.hom) =
      (e.inv ≫ r.hom) ≫ Plus.Qh.map (ObjectProperty.homMk
        ((HomotopyCategory.quotient _ _).map k) :
          J ⟶ U.mapHomotopyCategoryPlus.obj (J)) ≫
      U.mapDerivedCategoryPlusFactorsh.inv.app (J) := by
    rw [ha, hb]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  dsimp only [readModel, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  erw [Functor.map_comp U.mapDerivedCategory, Category.assoc, Category.assoc,
    ← Category.assoc (Plus.ι.map a),
    ← mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom]
  have h₁ := congrArg Plus.ι.map h
  rw [Plus.ι.map_comp, Plus.ι.map_comp, Plus.ι.map_comp _ (U.mapDerivedCategoryPlusFactorsh.inv.app _)] at h₁
  erw [h₁, Category.assoc]
  apply congrArg (Plus.ι.map (e.inv ≫ r.hom) ≫ ·)
  change (Qh.map ((HomotopyCategory.quotient _ _).map k) ≫
    U.mapDerivedCategoryFactorsh.inv.app
      ((HomotopyCategory.quotient _ _).obj ((mc G).obj I.obj))) ≫ _ = _
  erw [Category.assoc, Iso.inv_hom_id_app_assoc, quotientCompQhIso_hom_naturality]

end Models

section OriginalBase

variable {E A D : Type*} [Category* E] [Category* A] [Category* D]
  [Abelian E] [Abelian A] [Abelian D] [HasDerivedCategory E] [HasDerivedCategory A]
  [HasDerivedCategory D] [EnoughInjectives E]
  (H : E ⥤ A) [H.Additive] (U : A ⥤ D) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private theorem restrict_model (X : E)
    (Z R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor E 0).obj X))
    (K : CochainComplex A ℤ) (t : K ⟶ (mc H).obj Z.cocomplex)
    (c : Plus.ι.obj (H.rightDerivedFunctorPlus.obj ((Plus.singleFunctor E 0).obj X)) ≅ Q.obj K)
    (hc : c.inv = Q.map t ≫ (H.rightDerivedFunctorPlusInjectiveResolutionIso X Z).inv) :
    Q.map ((mc U).map t) ≫ (compareIso (H ⋙ U) Z R).hom ≫
      (U.mapDerivedCategory.mapIso (H.rightDerivedFunctorPlusInjectiveResolutionIso X R) ≪≫
        U.mapDerivedCategoryFactors.app ((mc H).obj R.cocomplex)).inv =
      (U.mapDerivedCategory.mapIso c ≪≫ U.mapDerivedCategoryFactors.app K).inv := by
  have h := U.mapDerivedCategoryFactors.inv.naturality ((mc H).map (compareMap Z R))
  have h₁ := U.mapDerivedCategoryFactors.inv.naturality t
  dsimp only [Functor.comp_map] at h h₁
  dsimp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv]
  have he : (compareIso (H ⋙ U) Z R).hom ≫
      U.mapDerivedCategoryFactors.inv.app ((mc H).obj R.cocomplex) =
      U.mapDerivedCategoryFactors.inv.app ((mc H).obj Z.cocomplex) ≫
        U.mapDerivedCategory.map (compareIso H Z R).hom := h
  rw [← Category.assoc (compareIso _ _ _).hom, he, Category.assoc, ← Functor.map_comp,
    resolution_change, ← Category.assoc, h₁, Category.assoc, ← Functor.map_comp, ← hc]

end OriginalBase

section Inverse

variable {A : Type*} [Category* A] (U : A ⥤ A)
  {X Y Z : A} (c : X ≅ Y) (s : U.obj Y ≅ Z) (a : X ⟶ U.obj X) (k : Y ⟶ Z)

private theorem inverse_square (h : a ≫ U.map c.hom ≫ s.hom = c.hom ≫ k) :
    c.inv ≫ a = k ≫ s.inv ≫ U.map c.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc c.hom, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← U.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Inverse

attribute [local instance] HasDerivedCategory.standard

section Scalars

local notation:max "res" a:arg => ModuleCat.restrictScalars a

-- Compute the composite scalar restriction on the class of a complex.
private theorem scalar_factor {D R A : Type u} [CommRing D] [CommRing R] [CommRing A]
    (f : D →+* R) (a : R →+* A) (b : D →+* A) (h : b = a.comp f)
    (K : CochainComplex (ModuleCat.{u+1} A) ℤ) :
    (scalarRestrictionIso f a b h).hom.app (Q.obj K) ≫
      (res f).mapDerivedCategory.map ((res a).mapDerivedCategoryFactors.hom.app K) ≫
      (res f).mapDerivedCategoryFactors.hom.app ((mc (res a)).obj K) =
    (res b).mapDerivedCategoryFactors.hom.app K ≫
      Q.map (((ModuleCat.restrictScalarsComp' f a b h).hom.mapHomologicalComplex (.up ℤ)).app K) := by
  have hi : (Functor.mapHomologicalComplexCompIso
      (Iso.refl ((res a) ⋙ (res f))) (.up ℤ)).hom.app K = 𝟙 _ := by
    ext n : 1
    rfl
  dsimp only [scalarRestrictionIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  rw [mapDerivedCategoryIsoOfNatIso_hom_app_Q]
  have hcomp := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (res a) (res f) K
  erw [hi, Q.map_id, Category.id_comp] at hcomp
  have e := (Functor.mapDerivedCategoryCompIso (res a) (res f)).inv_hom_id_app (Q.obj K)
  rw [hcomp] at e
  rw [← cancel_mono (((res a) ⋙ (res f)).mapDerivedCategoryFactors.inv.app K)]
  simp only [Category.assoc]
  erw [e, Category.comp_id]
  rfl

variable {D A : Type u} [CommRing D] [CommRing A] (ρ : D →+* A) (φ : A →+* A)
  (σ : D →+* D)

private theorem scalar_exchange (h : φ.comp ρ = ρ.comp σ)
    (K : CochainComplex (ModuleCat.{u+1} A) ℤ) :
    (scalarRestrictionIso ρ φ (φ.comp ρ) rfl).inv.app (Q.obj K) ≫
      (scalarRestrictionIso σ ρ (φ.comp ρ) h).hom.app (Q.obj K) ≫
      (res σ).mapDerivedCategory.map ((res ρ).mapDerivedCategoryFactors.hom.app K) ≫
      (res σ).mapDerivedCategoryFactors.hom.app ((mc (res ρ)).obj K) =
    (res ρ).mapDerivedCategory.map ((res φ).mapDerivedCategoryFactors.hom.app K) ≫
      (res ρ).mapDerivedCategoryFactors.hom.app ((mc (res φ)).obj K) ≫
      Q.map ((((ModuleCat.restrictScalarsComp ρ φ).inv ≫
        (ModuleCat.restrictScalarsComp' σ ρ (φ.comp ρ) h).hom).mapHomologicalComplex (.up ℤ)).app K) := by
  rw [scalar_factor, ← cancel_epi ((scalarRestrictionIso ρ φ (φ.comp ρ) rfl).hom.app (Q.obj K)),
    Iso.hom_inv_id_app_assoc, ← Category.assoc _ ((res ρ).mapDerivedCategoryFactors.hom.app _),
    ← Category.assoc, scalar_factor, Category.assoc, ← Q.map_comp]
  congr 2

private theorem transport_square (h : φ.comp ρ = ρ.comp σ)
    {K : CochainComplex (ModuleCat.{u+1} A) ℤ}
    {X : DerivedCategory (ModuleCat.{u+1} A)}
    (a : X ⟶ (res φ).mapDerivedCategory.obj X)
    (k : K ⟶ (mc (res φ)).obj K) (c : X ⟶ Q.obj K)
    (hc : a ≫ (res φ).mapDerivedCategory.map c ≫ (res φ).mapDerivedCategoryFactors.hom.app K =
      c ≫ Q.map k) :
    restrictAction ρ φ σ h a ≫
      (res σ).mapDerivedCategory.map ((res ρ).mapDerivedCategory.map c ≫
        (res ρ).mapDerivedCategoryFactors.hom.app K) ≫
      (res σ).mapDerivedCategoryFactors.hom.app ((mc (res ρ)).obj K) =
    ((res ρ).mapDerivedCategory.map c ≫ (res ρ).mapDerivedCategoryFactors.hom.app K) ≫
      Q.map (restrictCochains ρ φ σ h k) := by
  have h₁ := (scalarRestrictionIso σ ρ (φ.comp ρ) h).hom.naturality c
  have h₂ := (scalarRestrictionIso ρ φ (φ.comp ρ) rfl).inv.naturality c
  have h₃ := (res ρ).mapDerivedCategoryFactors.hom.naturality k
  dsimp only [Functor.comp_map] at h₁ h₂ h₃
  unfold restrictAction restrictCochains
  rw [Functor.map_comp, Q.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((res σ).mapDerivedCategory.map ((res ρ).mapDerivedCategory.map c)),
    ← h₁, Category.assoc, ← Category.assoc _ ((res (φ.comp ρ)).mapDerivedCategory.map c),
    ← h₂, Category.assoc, scalar_exchange,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc a, hc,
    Functor.map_comp, Category.assoc, ← Category.assoc _ ((res ρ).mapDerivedCategoryFactors.hom.app _),
    h₃, Category.assoc]

end Scalars

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

section Big

variable (F : FCrystalSituation.{u})
local notation "S" => F.global
local notation "N" => SheafOfModules.unit (crystallineStructureSheaf F.global)
local notation "B" => Functor.obj (bigModuleULift F.global) N
local notation "P" => changeBaseBigModulePullback F.global F.global F.specSigma F.frobenius
  F.toClosedFiber_comp_closedFiberMap_specSigma
local notation "G" => bigBaseModuleGlobalSections F.global
local notation "H" => baseModuleGlobalSections F.global
local notation "R" => moduleRestrictι F.global
local notation "φ" => baseChangeRingHom («S» := F.global) (S' := F.global) F.specSigma
local notation "U" => ModuleCat.restrictScalars (φ)
local notation "W" => derivedRestrictModuleGlobalSectionsObjIso F.global B

variable (I : InjectiveResolution ((bigModuleULift F.global).obj
  (SheafOfModules.unit (crystallineStructureSheaf F.global))))

private def bigModel :
    Plus.ι.obj ((derivedModuleGlobalSections S).obj (uliftUnit.{u+1} (structureSheaf S))) ≅
      Q.obj ((mc (G)).obj I.cochainComplex) :=
  readModel (W) (G) I.plusObj (resolutionIso F I)

private theorem bigModel_inv (Z : InjectiveResolution ((R).obj B))
    (t : (mc (R)).obj I.cochainComplex ⟶ Z.cochainComplex)
    (ht : Nonempty (Homotopy ((((R).mapCochainComplexSingleFunctor 0).inv.app B ≫
      (mc (R)).map I.ι') ≫ t) Z.ι')) :
    (bigModel F I).inv = Q.map (restrictionMap F I Z t) ≫
      ((H).rightDerivedFunctorPlusInjectiveResolutionIso _ Z.toCochainComplexResolution).inv := by
  have h := restrictionMap_eq F I Z t (comparison_of_homotopy (R) I Z t ht)
  rw [resolution_inv]
  exact readModel_inv (W) (G) I.plusObj (resolutionIso F I)
    (H) Z.plusObj (smallResolutionIso F Z) (restrictionMap F I Z t) h

private theorem bigModel_square
    (τ : (mc (P)).obj I.cochainComplex ⟶ I.cochainComplex)
    (hτ : (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map τ) :
          (P).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj I.plusObj) =
      ((P).mapHomotopyCategoryPlusObjSingleIso 0 B).hom ≫ resolutionHom I) :
    Plus.ι.map (action F) ≫ (U).mapDerivedCategory.map (bigModel F I).hom ≫
      (U).mapDerivedCategoryFactors.hom.app ((mc (G)).obj I.cochainComplex) =
    (bigModel F I).hom ≫ Q.map (cochainMap F I I τ) :=
  readModel_square (W) (G) I.plusObj (resolutionIso F I)
    (U) (action F) (cochainMap F I I τ) _ (action_factorization F)
      (bigMap_eq_of_comparison F I I τ hτ)

end Big

section Family

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance actionResolutionPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}
  {C : Type u} [SmallCategory C]

local notation "S" => site p γ g
local notation "ρ" => scalars p γ g
local notation "A" => ModuleCat.restrictScalars (ρ)
local notation "R" => moduleRestrictι (site p γ g)
local notation "G" => bigBaseModuleGlobalSections (site p γ g)
local notation "H" => baseModuleGlobalSections (site p γ g)
local notation "B" => Functor.obj (bigModuleULift (site p γ g))
  (SheafOfModules.unit (crystallineStructureSheaf (site p γ g)))
local notation "O" => crystallineSections p γ g (Ideal.mem_span_singleton_self _)

variable (p γ g) in
/-- The explicit model of crystalline sections on the chosen small resolution.
The last factor changes from the derived restriction of scalars to the
degreewise restriction. -/
@[expose] def resolutionBaseIso :
    O ≅ Q.obj ((mc (sections p γ g)).obj (resolution p γ g).cocomplex) :=
  (A).mapDerivedCategory.mapIso
    ((H).rightDerivedFunctorPlusInjectiveResolutionIso _ (resolution p γ g)) ≪≫
  (A).mapDerivedCategoryFactors.app ((mc (H)).obj (resolution p γ g).cocomplex)

variable {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ} {σ : D →+* D}
  (L : LiftFamily T σ)
  (I : InjectiveResolution ((bigModuleULift (site p γ g)).obj
    (SheafOfModules.unit (crystallineStructureSheaf (site p γ g)))))
  (Z : InjectiveResolution (uliftUnit.{u+1} (structureSheaf (site p γ g))))

local notation "F" => geometricSituation p γ g σ L.dp L.modPrime
local notation "P" => LiftFamily.pullback L
local notation "U" => ModuleCat.restrictScalars σ
local notation "K" => Functor.obj (mc ((G) ⋙ (A))) I.cochainComplex
local notation "act" => crystallineAction (F) p γ g rfl σ
  (geometricSituation_sigma_scalars p γ g σ L.dp L.modPrime)

/-- A comparison on the same big resolution satisfies both the derived
augmentation equation and the degree-zero equation for the tower map. -/
@[expose] def actionComparison :
    { τ : (mc (P)).obj I.cochainComplex ⟶ I.cochainComplex //
      (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map τ) :
          (P).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj I.plusObj) =
        ((P).mapHomotopyCategoryPlusObjSingleIso 0 B).hom ≫ resolutionHom I ∧
      (P).map I.inclusionZero ≫ τ.f 0 = I.inclusionZero } :=
  Classical.indefiniteDescription _ (exists_comparison (F) I I)

/-- Compatibility up to homotopy with the restricted augmentation suffices
for both the comparison on sections and the comparison of affine values. -/
@[expose] def CompatibleRestriction
    (t : (mc (R)).obj I.cochainComplex ⟶ Z.cochainComplex) : Prop :=
  Nonempty (Homotopy (restrictedAugmentation I.toCochainComplexResolution ≫ t) Z.ι')

/-- A single choice of comparison works for every diagram of affine thickenings. -/
theorem exists_compatibleRestriction :
    ∃ t : (mc (R)).obj I.cochainComplex ⟶ Z.cochainComplex, CompatibleRestriction I Z t := by
  obtain ⟨t, ht⟩ := restrictedComparison_exists (p := p) (γ := γ) (g := g)
    I.toCochainComplexResolution Z.toCochainComplexResolution
  exact ⟨t, ⟨Homotopy.ofEq ht⟩⟩

variable (t : (mc (moduleRestrictι (site p γ g))).obj I.cochainComplex ⟶ Z.cochainComplex)

/-- The same comparison used on sections is a quasi-isomorphism on affine values. -/
theorem evaluate_compatibleRestriction (ht : CompatibleRestriction I Z t)
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) :
    QuasiIso ((mc (evaluate T)).map t) :=
  evaluate_comparison_quasiIso_of_homotopy T hT I.toCochainComplexResolution
    Z.toCochainComplexResolution t ht

/-- Restrict the big sections, apply the comparison, and identify the
resulting small resolution with the chosen source of crystalline sections. -/
@[expose] def sectionComparison : Q.obj K ⟶ O :=
  Q.map ((mc (A)).map (restrictionMap (F) I Z t)) ≫
    (compareIso (sections p γ g) Z.toCochainComplexResolution (resolution p γ g)).hom ≫
    (resolutionBaseIso p γ g).inv

private def originalModel : O ≅ Q.obj K :=
  (A).mapDerivedCategory.mapIso (bigModel (F) I) ≪≫
    (A).mapDerivedCategoryFactors.app ((mc (G)).obj I.cochainComplex)

private theorem sectionComparison_eq (ht : CompatibleRestriction I Z t) :
    sectionComparison L I Z t = (originalModel L I).inv :=
  restrict_model (H) (A) (uliftUnit.{u+1} (structureSheaf S))
    Z.toCochainComplexResolution (resolution p γ g) ((mc (G)).obj I.cochainComplex)
    (restrictionMap (F) I Z t) (bigModel (F) I) (bigModel_inv (F) I Z t ht)

/-- The comparison with crystalline sections is invertible. -/
theorem sectionComparison_isIso (ht : CompatibleRestriction I Z t) :
    IsIso (sectionComparison L I Z t) := by
  rw [sectionComparison_eq L I Z t ht]
  infer_instance

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Over the original PD ring the
geometric Frobenius is represented by the strict section map of the big
resolution, with the canonical comparison for restriction of scalars. -/
theorem sectionComparison_square (ht : CompatibleRestriction I Z t)
    (τ : (mc (P)).obj I.cochainComplex ⟶ I.cochainComplex)
    (hτ : (P).mapHomotopyCategoryPlus.map (resolutionHom I) ≫
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map τ) :
          (P).mapHomotopyCategoryPlus.obj ((q _).obj I.plusObj) ⟶ (q _).obj I.plusObj) =
      ((P).mapHomotopyCategoryPlusObjSingleIso 0 B).hom ≫ resolutionHom I) :
    sectionComparison L I Z t ≫ act =
      Q.map (sectionAction L I I τ) ≫ (U).mapDerivedCategoryFactors.inv.app K ≫
        (U).mapDerivedCategory.map (sectionComparison L I Z t) := by
  rw [sectionComparison_eq L I Z t ht]
  apply inverse_square (U).mapDerivedCategory (originalModel L I)
    ((U).mapDerivedCategoryFactors.app K) (act) (Q.map (sectionAction L I I τ))
  exact transport_square ρ
    (baseChangeRingHom («S» := (F).global) (S' := (F).global) (F).specSigma) σ
    ((congrArg (fun φ => RingHom.comp φ ρ) (baseChangeRingHom_specSigma F)).trans
      (geometricSituation_sigma_scalars p γ g σ L.dp L.modPrime))
    (Plus.ι.map (action F)) (cochainMap (F) I I τ) (bigModel (F) I).hom
    (bigModel_square (F) I τ hτ)

end Family

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
