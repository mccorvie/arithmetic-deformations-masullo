module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonModels
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Derived
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Semilinear maps on the Roos model of sections

Complete, Theorem II.3.8.2.1, pp. 208–209. Work over the entire index category.
The resolution over the quotient need not remain injective after restriction.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose

open CategoryTheory CategoryTheory.Limits DerivedCategory Masullo.Roos HomologicalComplex
open CrystallineTower CrystallineTower.Marked
attribute [local instance] HasDerivedCategory.standard

universe u
variable {I : Type u} [SmallCategory I] {R S : Type u} [CommRing R] [CommRing S]

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "mn" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "C" V:arg => HomologicalComplex.extend (Functor.obj complexFunctor V) emb
local notation "lc" => lim.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

section Comparison
variable {V : I ⥤ ModuleCat.{u} R}

/-- Identify last-vertex cochains with the limit of the cobar resolution. -/
@[expose] def strings (V : I ⥤ ModuleCat.{u} R) :
    C V ≅ (lc).obj ((cobar V).extend emb) :=
  ((emb).extendFunctor _).mapIso (limCobarIso V).symm ≪≫
    mapHomologicalComplexExtendIso lim (cobar V) emb

/-- The augmentation in integer degrees. -/
@[expose] def augmentation (V : I ⥤ ModuleCat.{u} R) :
    (single).obj V ⟶ (cobar V).extend emb :=
  (extendSingleIso emb V 0 0 rfl).inv ≫ extendMap (cobarι V) emb

theorem augmentation_quasi (V : I ⥤ ModuleCat.{u} R) : QuasiIso (augmentation V) :=
  quasiIso_comp _ _ (hφ' := (quasiIso_extendMap_iff (cobarι V) emb).mpr inferInstance)

/-- Extend the specified resolution map from degree zero along the cobar augmentation. -/
@[expose] def comparison (J : InjectiveResolution V) :
    (cobar V).extend emb ⟶ J.cochainComplex :=
  extendMap (CochainComplex.exists_desc_of_quasiIso (cobarι V) J.ι).choose emb

theorem comparison_fac (J : InjectiveResolution V) :
    augmentation V ≫ comparison J = J.ι' := by
  erw [augmentation, comparison, Category.assoc, ← extendMap_comp,
    (CochainComplex.exists_desc_of_quasiIso (cobarι V) J.ι).choose_spec]
  rfl

/-- Sections computed by the chosen resolution, starting on the Roos complex. -/
@[expose] def realize (J : InjectiveResolution V) : Q.obj (C V) ⟶ diagramSections J :=
  Q.map (strings V).hom ≫ Q.map ((lc).map (comparison J))

theorem realize_isIso (J : InjectiveResolution V) : IsIso (realize J) := by
  have := augmentation_quasi V
  have h : QuasiIso (comparison J) := (quasiIso_iff_comp_left (augmentation V) _).mp
    (by rw [comparison_fac]; infer_instance)
  have := lim_quasiIso (comparison J) (isZero_extend_X_neg _)
    (fun i hi => J.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
    (roAcyclic_extend_X _ (roAcyclic_cbObj V)) (fun _ => roAcyclic_injective _)
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (Q.map (strings V).hom)))
    ((isIso_Q_map_iff_quasiIso _ _).mpr this)

end Comparison

variable (q : R →+* S) {V : I ⥤ ModuleCat.{u} R} {W : I ⥤ ModuleCat.{u} S}
  (a : V ⟶ W ⋙ ModuleCat.restrictScalars q)
local notation "U" => ModuleCat.restrictScalars q
local notation "D" => Functor.obj (Functor.whiskeringRight I _ _) (U)
local notation "ρ" => NatIso.mapHomologicalComplex (preservesLimitNatIso (J := I) (U)) (ComplexShape.up ℤ)
local notation "sg" => HomologicalComplex.singleMapHomologicalComplex (D) (ComplexShape.up ℤ) 0

section Strings

/-- Scalar restriction on strings is the identity on the underlying functions. -/
@[expose] def restrictStrings (W : I ⥤ ModuleCat.{u} S) :
    complexFunctor.obj (W ⋙ U) ⟶ (mn (U)).obj (complexFunctor.obj W) where
  f n := ModuleCat.ofHom
    (X := (complexFunctor.obj (W ⋙ U)).X n)
    (Y := (U).obj ((complexFunctor.obj W).X n))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    funext s
    exact (dₗ_apply W n x s).trans (dₗ_apply (W ⋙ U) n x s).symm

/-- Apply the semilinear coefficient map at the last vertex of each string. -/
@[expose] def onStrings :
    complexFunctor.obj V ⟶ (mn (U)).obj (complexFunctor.obj W) :=
  complexFunctor.map a ≫ restrictStrings q W

/-- The pointwise formula, before extension by zero. -/
theorem onStrings_apply (n : ℕ) (x : Cochains V n) (s : Fin (n + 1) ⥤ I) :
    ((onStrings q a).f n x : Cochains W n) s = a.app (s.obj (Fin.last n)) (x s) := rfl

/-- The semilinear cochain map in integer degrees. -/
@[expose] def cochainMap : C V ⟶ (mc (U)).obj (C W) :=
  extendMap (onStrings q a) emb ≫ (mapHomologicalComplexExtendIso (U) _ emb).hom

private def cbDegree (n : ℕ) : cbObj V n ⟶ cbObj W n ⋙ U where
  app k := ModuleCat.ofHom (Y := (U).obj ((cbObj W n).obj k))
    { toFun := fun x σ g => a.app _ (cbEv V σ g x)
      map_add' := by intros; funext σ g; exact map_add (a.app (σ.obj (Fin.last n))).hom _ _
      map_smul' := by intros; funext σ g; exact map_smul (a.app (σ.obj (Fin.last n))).hom _ _ }
  naturality _ _ _ := rfl

private def cbAction : cobar V ⟶ (mn (D)).obj (cobar W) where
  f n := cbDegree q a n
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
      cbObj_ext W fun σ g => ?_))
    change cbEv W σ g (cbDₗ W n k (((cbDegree q a n).app k).hom x)) =
      (a.app _).hom (cbEv V σ g (cbDₗ V n k x))
    erw [cbEv_cobar_d, cbEv_cobar_d, map_sum]
    dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    apply congrArg (_ • ·)
    let θ := (SimplexCategory.δ j).toOrderHom
    exact ConcreteCategory.congr_hom
      (a.naturality (σ.map (homOfLE (Fin.le_last (θ (Fin.last n)))))).symm _

private def onCobar : (cobar V).extend emb ⟶ (mc (D)).obj ((cobar W).extend emb) :=
  extendMap (cbAction q a) emb ≫ (mapHomologicalComplexExtendIso (D) _ emb).hom

private theorem cb_limit (n : ℕ) :
    (onStrings q a).f n ≫ (U).map (limCobarXIso W n).inv ≫
      (preservesLimitNatIso (U)).hom.app (cbObj W n) =
    (limCobarXIso V n).inv ≫ lim.map ((cbAction q a).f n) := by
  refine limit.hom_ext fun k => ?_
  have h : (limCobarXIso W n).inv ≫ limit.π (cbObj W n) k = (limCone W n).π.app k :=
    limit.isoLimitCone_inv_π _ _
  have t : (limCobarXIso V n).inv ≫ limit.π (cbObj V n) k = (limCone V n).π.app k :=
    limit.isoLimitCone_inv_π _ _
  erw [Category.assoc, Category.assoc ((U).map _), preservesLimitNatIso_hom_app, preservesLimitIso_hom_π,
    ← Functor.map_comp, h, Category.assoc (limCobarXIso V n).inv, lim_map, limMap_π,
    ← Category.assoc (limCobarXIso V n).inv, t]
  rfl

end Strings

section Squares

private theorem aug_zero {A : Type u} [CommRing A] (M : I ⥤ ModuleCat.{u} A) :
    (augmentation M).f 0 = (singleObjXSelf (.up ℤ) 0 M).hom ≫ (cobarι M).f 0 ≫
      ((cobar M).extendXIso emb (i := 0) (i' := 0) rfl).inv := by
  dsimp only [augmentation]
  erw [comp_f, extendSingleIso_inv_f, extendMap_f (cobarι M) emb (i := 0) (i' := 0) rfl,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have e : (singleObjXSelf (.up ℕ) 0 M).inv = 𝟙 M := rfl
  erw [e, Category.id_comp]

private theorem cb_zero :
    (cobarι V).f 0 ≫ (cbAction q a).f 0 = a ≫ (D).map ((cobarι W).f 0) := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    cbObj_ext W (n := 0) (k := k) fun σ g => ?_))
  exact ConcreteCategory.congr_hom (a.naturality g) x

private theorem cb_augmentation :
    augmentation V ≫ onCobar q a =
      ((single).map a ≫ (sg).inv.app W) ≫ (mc (D)).map (augmentation W) := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f, onCobar,
    aug_zero, aug_zero, singleMapHomologicalComplex_inv_app_self]
  erw [extendMap_mapHomologicalComplexExtendIso_f (D) (cobar W) (cbAction q a) emb
    (i := 0) (i' := 0) rfl, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    reassoc_of% cb_zero q a]
  erw [Iso.inv_hom_id_assoc]

private theorem strings_comm :
    cochainMap q a ≫ (mc (U)).map (strings W).hom ≫ (ρ).hom.app ((cobar W).extend emb) =
      (strings V).hom ≫ (lc).map (onCobar q a) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_map_f]
    dsimp only [cochainMap, strings, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, ComplexShape.Embedding.extendFunctor_map, onCobar]
    erw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl,
      extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl,
      extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl,
      extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (U) (extendXIso _ _ _).inv, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp_assoc lim (extendXIso _ _ _).inv,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have w := (preservesLimitNatIso (U)).hom.naturality
      ((cobar W).extendXIso emb (i := n) rfl).inv
    dsimp only [Functor.comp_map] at w
    erw [w, reassoc_of% cb_limit q a n, Category.assoc (limCobarXIso V n).inv]
  · exact (isZero_extend_X_neg _ i (lt_of_not_ge h)).eq_of_src _ _

end Squares

section Resolution

variable (J : InjectiveResolution V) (K : InjectiveResolution W)
  (H : InjectiveResolution (W ⋙ U))
local notation "fac" => Functor.mapDerivedCategoryFactors (U)
local notation "res" => Functor.mapDerivedCategory (U)

private theorem resolutionTest (K : InjectiveResolution W) (H : InjectiveResolution (W ⋙ U)) :
    ∃ b : (mc (D)).obj K.cochainComplex ⟶ H.cochainComplex,
      Nonempty (Homotopy ((sg).inv.app W ≫ ((mc (D)).map K.ι' ≫ b)) H.ι') ∧
      (sectionBaseIso q H K).inv = (fac).hom.app ((lc).obj K.cochainComplex) ≫
        Q.map ((ρ).hom.app K.cochainComplex) ≫ Q.map ((lc).map b) := by
  have := CochainComplex.isKInjective_of_injective H.cochainComplex 0
  obtain ⟨b, ⟨hb⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    ((sg).inv.app W ≫ (mc (D)).map K.ι') H.ι').1
  have h := (Homotopy.ofEq (Category.assoc _ _ _).symm).trans hb
  refine ⟨b, ⟨h⟩, ?_⟩
  rw [← cancel_epi (sectionBaseIso q H K).hom, Iso.hom_inv_id]
  have w := sectionMap_fac q (𝟙 _) H K (𝟙 _) b
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]; exact h.symm)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at w
  exact w.symm

private theorem comparison_comm (J : InjectiveResolution V) (K : InjectiveResolution W)
    (H : InjectiveResolution (W ⋙ ModuleCat.restrictScalars q)) (x : InjectiveResolution.Hom J H a)
    (b : (mc (D)).obj K.cochainComplex ⟶ H.cochainComplex)
    (hb : Homotopy ((sg).inv.app W ≫ ((mc (D)).map K.ι' ≫ b)) H.ι') :
    Q.map ((lc).map (comparison J)) ≫ Q.map ((lc).map x.hom') =
      Q.map ((lc).map (onCobar q a)) ≫
        Q.map ((lc).map ((mc (D)).map (comparison K))) ≫ Q.map ((lc).map b) := by
  have := CochainComplex.isKInjective_of_injective H.cochainComplex 0
  have := augmentation_quasi V
  have h : Homotopy (augmentation V ≫ comparison J ≫ x.hom')
      (augmentation V ≫ onCobar q a ≫ (mc (D)).map (comparison K) ≫ b) := by
    rw [← Category.assoc (augmentation V) (comparison J), comparison_fac J, x.ι'_comp_hom']
    rw [← Category.assoc, cb_augmentation]
    simp only [Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc (mc (D)), comparison_fac]
    exact hb.symm.compLeft _
  obtain ⟨t⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (augmentation V) h
  simp only [← Q.map_comp, ← Functor.map_comp]
  exact Q_map_eq_of_homotopy _ (lim.mapHomotopy t)

/-- The semilinear map on sections acts by applying the coefficient map to each
last vertex. The two injective resolutions are independent. -/
theorem realize_sectionMap :
    realize J ≫ sectionMap q a J K =
      Q.map (cochainMap q a) ≫ (fac).inv.app (C W) ≫ (res).map (realize K) := by
  let := CoefficientReduction.diagram_injectives I R
  let H := InjectiveResolution.of (W ⋙ U)
  let x : InjectiveResolution.Hom J H a :=
    ⟨InjectiveResolution.desc a H J, congr($(InjectiveResolution.desc_commutes a H J).f 0)⟩
  obtain ⟨b, ⟨hb⟩, he⟩ := resolutionTest q K H
  dsimp only [realize, diagramSections]
  erw [← sectionBase_natural q H K a J x.hom' x.ι'_comp_hom',
    ← Category.assoc _ _ (sectionBaseIso q H K).hom, ← Iso.eq_comp_inv, he]
  have e := comparison_comm (q := q) (a := a) J K H x b hb
  have w := (ρ).hom.naturality (comparison K)
  simp only [Category.assoc, Functor.map_comp]
  erw [e]
  have k := (fac).hom.naturality ((lc).map (comparison K))
  have l := (fac).hom.naturality (strings W).hom
  dsimp only [Functor.comp_map] at k l
  erw [reassoc_of% k, reassoc_of% l, Iso.inv_hom_id_app_assoc]
  erw [← Q.map_comp_assoc ((mc (U)).map ((lc).map (comparison K))), w,
    Q.map_comp ((ρ).hom.app ((cobar W).extend emb)),
    Category.assoc (Q.map ((ρ).hom.app ((cobar W).extend emb))), ← Q.map_comp_assoc (cochainMap q a), ← Q.map_comp_assoc (cochainMap q a ≫ _),
    Category.assoc (cochainMap q a), strings_comm, Q.map_comp (strings V).hom]
  exact (Category.assoc (Q.map (strings V).hom) (Q.map ((lc).map (onCobar q a))) _).symm

end Resolution
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose
