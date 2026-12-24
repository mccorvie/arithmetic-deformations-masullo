module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_SitePre

/-!
# Transport of the two maps to the alternating coface complex

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104.
Reindexing a diagram commutes with exact change of coefficients. We use the same
interchange isomorphism for the normalized inclusion and the inverse site comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite
open CategoryTheory Limits DerivedCategory HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution CoherentLimit
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)

section Lower
variable {J I : Type} [SmallCategory J] [SmallCategory I] (u : J ⥤ I)
  {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "LI" => Functor.obj (Functor.whiskeringRight I C D) L
local notation "LJ" => Functor.obj (Functor.whiskeringRight J C D) L
local notation "PC" => Functor.obj (Functor.whiskeringLeft J I C) u
local notation "PD" => Functor.obj (Functor.whiskeringLeft J I D) u

private theorem interchange_start (K : CochainComplex (I ⥤ C) ℤ) :
    (PD).mapDerivedCategory.map ((LI).mapDerivedCategoryFactors.inv.app K) ≫
      (whiskerRightPreIso u L).hom.app (Q.obj K) =
    (PD).mapDerivedCategoryFactors.hom.app (((LI).mapHomologicalComplex upZ).obj K) ≫
      (LJ).mapDerivedCategoryFactors.inv.app (((PC).mapHomologicalComplex upZ).obj K) ≫
      (LJ).mapDerivedCategory.map ((PC).mapDerivedCategoryFactors.inv.app K) := by
  erw [whiskerRightPreIso_hom_app_Q, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Interchange for a derived map with source a lowered complex. -/
theorem lower_pre_derived {K : CochainComplex (I ⥤ C) ℤ}
    {X : DerivedCategory (I ⥤ C)} {Y : DerivedCategory (J ⥤ C)}
    (f : Q.obj K ⟶ X) (g : Q.obj (((PC).mapHomologicalComplex upZ).obj K) ⟶ Y)
    (t : (PC).mapDerivedCategory.obj X ⟶ Y)
    (h : (PC).mapDerivedCategory.map f ≫ t = (PC).mapDerivedCategoryFactors.hom.app K ≫ g) :
    (PD).mapDerivedCategory.map ((LI).mapDerivedCategoryFactors.inv.app K ≫
      (LI).mapDerivedCategory.map f) ≫
      (whiskerRightPreIso u L).hom.app X ≫ (LJ).mapDerivedCategory.map t =
    (PD).mapDerivedCategoryFactors.hom.app (((LI).mapHomologicalComplex upZ).obj K) ≫
      (LJ).mapDerivedCategoryFactors.inv.app (((PC).mapHomologicalComplex upZ).obj K) ≫
      (LJ).mapDerivedCategory.map g := by
  have hn := (whiskerRightPreIso u L).hom.naturality f
  dsimp only [Functor.comp_map] at hn
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((PD).mapDerivedCategory.map ((LI).mapDerivedCategory.map f)),
    hn, Category.assoc, ← Functor.map_comp, h, ← Category.assoc, interchange_start,
    Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]

/-- Interchange for a chain map with target a lowered complex. -/
theorem lower_pre_chain {K : CochainComplex (I ⥤ C) ℤ} {K' : CochainComplex (J ⥤ C) ℤ}
    {A : CochainComplex (I ⥤ D) ℤ}
    (f : A ⟶ ((LI).mapHomologicalComplex upZ).obj K)
    (g : ((PD).mapHomologicalComplex upZ).obj A ⟶ ((LJ).mapHomologicalComplex upZ).obj K')
    (t : ((PC).mapHomologicalComplex upZ).obj K ⟶ K')
    (h : ((PD).mapHomologicalComplex upZ).map f ≫ ((LJ).mapHomologicalComplex upZ).map t = g) :
    (PD).mapDerivedCategory.map (Q.map f ≫ (LI).mapDerivedCategoryFactors.inv.app K) ≫
      (whiskerRightPreIso u L).hom.app (Q.obj K) ≫
        (LJ).mapDerivedCategory.map ((PC).mapDerivedCategoryFactors.hom.app K ≫ Q.map t) =
    (PD).mapDerivedCategoryFactors.hom.app A ≫
      Q.map g ≫ (LJ).mapDerivedCategoryFactors.inv.app K' := by
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((PD).mapDerivedCategory.map ((LI).mapDerivedCategoryFactors.inv.app K)),
    interchange_start, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app_assoc, ← (LJ).mapDerivedCategoryFactors.inv.naturality t,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, ← Q.map_comp_assoc, h]

/-- The canonical comparison from the extension of a reindexed complex to the new
extension, including the change of alternating cochains. -/
@[expose] def extendPreMap {K : CochainComplex (I ⥤ C) ℕ} {K' : CochainComplex (J ⥤ C) ℕ}
    (a : ((PC).mapHomologicalComplex upN).obj K ⟶ K') :
    ((PC).mapHomologicalComplex upZ).obj (K.extend emb) ⟶ K'.extend emb :=
  ((PC).mapExtendIso K emb).hom ≫ extendMap a emb

/-- On the image of the embedding, extension followed by evaluation gives the old map. -/
theorem extendPreMap_f {K : CochainComplex (I ⥤ C) ℕ} {K' : CochainComplex (J ⥤ C) ℕ}
    (a : ((PC).mapHomologicalComplex upN).obj K ⟶ K') (n : ℕ) :
    (extendPreMap u a).f ((emb).f n) ≫ (K'.extendXIso emb (i := n) rfl).hom =
      (PC).map (K.extendXIso emb (i := n) rfl).hom ≫ a.f n := by
  rw [extendPreMap, comp_f, Category.assoc, extendMap_f_comp_extendXIso, ← Category.assoc,
    Functor.mapExtendIso_hom_f_comp_extendXIso]

/-- Evaluate the two comparison isomorphisms on a nonnegative degree, stripping off
the extension by zero on both sides. -/
theorem lower_extend_component (K : CochainComplex (I ⥤ C) ℕ)
    (i : I) (n : ℕ) :
    let T := ((LI).mapHomologicalComplex upN).obj K
    (((collectExtendIso T).inv ≫ ((LI).mapExtendIso K emb).inv).f ((emb).f n)).app i ≫
        L.map (((K.extendXIso emb (i := n) rfl).hom).app i) =
      ((T.asFunctor.obj i).extendXIso emb (i := n) rfl).hom := by
  intro T
  let E := (evaluation I D).obj i
  have h := NatTrans.congr_app
    (Functor.mapExtendIso_hom_f_comp_extendXIso (LI) K emb (i := n) rfl) i
  have k := Functor.mapExtendIso_hom_f_comp_extendXIso E T emb (i := n) rfl
  let e := ((LI).mapExtendIso K emb) ≪≫ collectExtendIso T
  have he : (e.hom.f ((emb).f n)).app i ≫ ((T.asFunctor.obj i).extendXIso emb (i := n) rfl).hom =
      L.map (((K.extendXIso emb (i := n) rfl).hom).app i) := by
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) k).trans h
  have hcancel := NatTrans.congr_app (congrArg (fun x => x.f ((emb).f n)) e.inv_hom_id) i
  refine (congrArg ((e.inv.f ((emb).f n)).app i ≫ ·) he.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hcancel).trans (Category.id_comp _))

end Lower

section Inner

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive]
  [EnoughInjectives (Δ₁ ⥤ V)]

local notation "F" => (lim (J := Δ₁) (C := V))

/-- Restriction followed by the derived unit and the inverse of the augmented comparison. -/
@[expose] def siteInner {X : Δ₁ ⥤ V} {K : CochainComplex.Plus (Δ₁ ⥤ V)}
    {A : CochainComplex V ℤ}
    (a : inDegreeZero X ⟶ K) (ha : QuasiIso a.hom)
    (f : A ⟶ ((F).mapHomologicalComplex upZ).obj K.obj) :
    Q.obj A ⟶ (positive V).obj
      ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X)) :=
  Q.map f ≫
    (DerivedCategory.Plus.QCompιIso V).inv.app ((F).mapCochainComplexPlus.obj K) ≫
    DerivedCategory.Plus.ι.map ((F).rightDerivedFunctorPlusUnit.app K) ≫
    (DerivedCategory.Plus.ι.mapIso ((F).rightDerivedFunctorPlus.mapIso
      (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map a)
        (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ ha)))).inv ≫
    (genericCompare X).inv

/-- Compute the site comparison against any map out of the restricted resolution. -/
theorem siteInner_fac {X : Δ₁ ⥤ V} {K T : CochainComplex.Plus (Δ₁ ⥤ V)}
    {A : CochainComplex V ℤ}
    (a : inDegreeZero X ⟶ K) (ha : QuasiIso a.hom)
    (f : A ⟶ ((F).mapHomologicalComplex upZ).obj K.obj) (r : K ⟶ T) :
    siteInner a ha f ≫ (genericCompare X).hom ≫ (genericDerived (F)).map (a ≫ r) =
      Q.map (f ≫ ((F).mapHomologicalComplex upZ).map r.hom) ≫
        DerivedCategory.Plus.ι.map ((F).rightDerivedFunctorPlusUnit.app T) := by
  have n := congrArg DerivedCategory.Plus.ι.map ((F).rightDerivedFunctorPlusUnit.naturality r)
  rw [Functor.map_comp, Functor.map_comp] at n
  have e : (DerivedCategory.Plus.ι.mapIso ((F).rightDerivedFunctorPlus.mapIso
      (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map a)
        (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ ha)))).inv ≫
      (genericDerived (F)).map a = 𝟙 _ := Iso.inv_hom_id _
  erw [siteInner, (genericDerived (F)).map_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc _ ((genericDerived (F)).map a),
    e, Category.id_comp, Category.id_comp, Q.map_comp, Category.assoc]
  exact congrArg (Q.map f ≫ ·) n.symm

end Inner

section Pre

variable {J I : Type} [SmallCategory J] [SmallCategory I] (w : J ⥤ I)
  {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B] [AB4OfSize.{0} B]
  [HasCountableCoproducts B] [HasLimitsOfShape Δ₁ B]
  [(lim (J := Δ₁) (C := B)).Additive]
  [(lim (J := Δ₁) (C := I ⥤ B)).Additive]
  [(lim (J := Δ₁) (C := J ⥤ B)).Additive]
  [EnoughInjectives (Δ₁ ⥤ I ⥤ B)] [EnoughInjectives (Δ₁ ⥤ J ⥤ B)]

local notation "FI" => (lim (J := Δ₁) (C := I ⥤ B))
local notation "FJ" => (lim (J := Δ₁) (C := J ⥤ B))
local notation "G" => Functor.obj (Functor.whiskeringLeft J I B) w
local notation "R" => Functor.obj (Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)) (G)


/-- Base change of the inverse site comparison, calculated using one injective
replacement before and after precomposition. -/
theorem siteInner_pre [(R).PreservesInjectiveObjects] {X : Δ₁ ⥤ I ⥤ B} {K T : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)}
    {A : CochainComplex (I ⥤ B) ℤ}
    (a : inDegreeZero X ⟶ K) (ha : QuasiIso a.hom)
    (f : A ⟶ ((FI).mapHomologicalComplex upZ).obj K.obj)
    (a' : inDegreeZero (X ⋙ G) ⟶ (R).mapCochainComplexPlus.obj K) (ha' : QuasiIso a'.hom)
    (f' : ((G).mapHomologicalComplex upZ).obj A ⟶
      ((FJ).mapHomologicalComplex upZ).obj (((R).mapHomologicalComplex upZ).obj K.obj))
    (he : ((G).mapHomologicalComplex upZ).map f ≫ (limPreIso w K.obj).hom = f')
    (hT : ∀ n, Injective (T.obj.X n)) (r : K ⟶ T) (hr : QuasiIso r.hom)
    (hq : (ObjectProperty.isoMk _ (X := (R).mapCochainComplexPlus.obj (inDegreeZero X))
        (Y := inDegreeZero (X ⋙ G))
        ((HomologicalComplex.singleMapHomologicalComplex (R) upZ 0).app X)).inv ≫
      (R).mapCochainComplexPlus.map (a ≫ r) = a' ≫ (R).mapCochainComplexPlus.map r)
    (d : Q.obj (((FI).mapHomologicalComplex upZ).obj T.obj) ≅
      (positive (I ⥤ B)).obj
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X)))
    (hd : d.hom ≫ (genericCompare X).hom ≫ (genericDerived (FI)).map (a ≫ r) =
      DerivedCategory.Plus.ι.map ((FI).rightDerivedFunctorPlusUnit.app T)) :
    (G).mapDerivedCategory.map (siteInner a ha f) ≫
      (genericChangePos (G)
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
      (positive (J ⥤ B)).map (changeAltRead (G) X).hom =
    (G).mapDerivedCategoryFactors.hom.app A ≫ siteInner a' ha' f' := by
  have : PreservesFiniteLimits (R) := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits (R) := ⟨fun _ _ _ => inferInstance⟩
  have hr' : QuasiIso (((R).mapCochainComplexPlus.map r).hom) :=
    inferInstanceAs (QuasiIso (((R).mapHomologicalComplex upZ).map r.hom))
  have hq' : IsIso (DerivedCategory.Plus.Q.map (a' ≫ (R).mapCochainComplexPlus.map r)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (quasiIso_comp _ _)
  have hu := unit_isIso_of_injective (FI) T hT
  have h₁ : siteInner a ha f ≫ d.inv =
      Q.map (f ≫ ((FI).mapHomologicalComplex upZ).map r.hom) := by
    apply (cancel_mono (DerivedCategory.Plus.ι.map ((FI).rightDerivedFunctorPlusUnit.app T))).mp
    erw [Category.assoc, ← hd, Iso.inv_hom_id_assoc, siteInner_fac, hd]
  have h₂ := genericCompare_derived_pre w hT (a ≫ r) d.inv
    ((congrArg (d.inv ≫ ·) hd.symm).trans (d.inv_hom_id_assoc _))
  erw [hq] at h₂
  let q := a' ≫ (R).mapCochainComplexPlus.map r
  have hi : IsIso ((genericDerived (FJ)).map q) := by
    dsimp only [genericDerived, q, Functor.comp_map]
    infer_instance
  apply (cancel_mono ((genericCompare (X ⋙ G)).hom ≫ (genericDerived (FJ)).map q)).mp
  erw [Category.assoc, Category.assoc, ← h₂, ← Category.assoc, ← Functor.map_comp, h₁,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Category.assoc _ (siteInner _ _ _),
    siteInner_fac a' ha' f' ((R).mapCochainComplexPlus.map r),
    ← Q.map_comp_assoc, ((G).mapHomologicalComplex upZ).map_comp, Category.assoc, limPreIso_natural w r.hom,
    ← Category.assoc (((G).mapHomologicalComplex upZ).map f), he]
  rfl

/-- Evaluation of the comparison of limits, before and after precomposition. -/
theorem limPreIso_component (X : CochainComplex (Δ₁ ⥤ I ⥤ B) ℤ) (n : ℤ) (j : J) :
    (limitObjIsoLimitCompEvaluation (X.X n) (w.obj j)).inv ≫
        ((limPreIso w X).hom.f n).app j =
      (limitObjIsoLimitCompEvaluation ((X.X n) ⋙ (G)) j).inv := by
  apply (cancel_epi (limitObjIsoLimitCompEvaluation (X.X n) (w.obj j)).hom).mp
  apply (cancel_mono (limitObjIsoLimitCompEvaluation ((X.X n) ⋙ (G)) j).hom).mp
  erw [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine limit.hom_ext fun d => ?_
  erw [Category.assoc, limitObjIsoLimitCompEvaluation_hom_π,
    limitObjIsoLimitCompEvaluation_hom_π]
  exact NatTrans.congr_app (preservesLimitIso_hom_π (G) (X.X n) d) j

/-- In degree zero the inverse comparison with a single complex is the identity. -/
theorem siteSingleMapInv_f_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (X : C) :
    ((HomologicalComplex.singleMapHomologicalComplex F upZ 0).inv.app X).f 0 = 𝟙 _ := by
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
  exact F.map_id X

/-- Compute reindexing from restriction at each index and the degree zero
augmentation. Keeping the second restricted resolution separate prevents
expansion of all its terms when applying the derived comparison. -/
theorem siteInner_pre_of_components [(R).PreservesInjectiveObjects] {X : Δ₁ ⥤ I ⥤ B} {K T : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)}
    {A : CochainComplex (I ⥤ B) ℤ}
    (a : inDegreeZero X ⟶ K) (ha : QuasiIso a.hom)
    (f : A ⟶ ((FI).mapHomologicalComplex upZ).obj K.obj)
    {K' : CochainComplex.Plus (Δ₁ ⥤ J ⥤ B)} (hk : K' = (R).mapCochainComplexPlus.obj K)
    (a' : inDegreeZero (X ⋙ G) ⟶ K') (ha' : QuasiIso a'.hom)
    (f' : ((G).mapHomologicalComplex upZ).obj A ⟶
      ((FJ).mapHomologicalComplex upZ).obj K'.obj)
    (he : ∀ (n : ℤ) (j : J), HEq
      ((f.f n).app (w.obj j) ≫ (limitObjIsoLimitCompEvaluation (K.obj.X n) (w.obj j)).hom)
      ((f'.f n).app j ≫ (limitObjIsoLimitCompEvaluation (K'.obj.X n) j).hom))
    (hq : HEq ((R).map (a.hom.f 0)) (a'.hom.f 0))
    (hT : ∀ n, Injective (T.obj.X n)) (r : K ⟶ T) (hr : QuasiIso r.hom)
    (d : Q.obj (((FI).mapHomologicalComplex upZ).obj T.obj) ≅
      (positive (I ⥤ B)).obj
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X)))
    (hd : d.hom ≫ (genericCompare X).hom ≫ (genericDerived (FI)).map (a ≫ r) =
      DerivedCategory.Plus.ι.map ((FI).rightDerivedFunctorPlusUnit.app T)) :
    (G).mapDerivedCategory.map (siteInner a ha f) ≫
      (genericChangePos (G)
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
      (positive (J ⥤ B)).map (changeAltRead (G) X).hom =
    (G).mapDerivedCategoryFactors.hom.app A ≫ siteInner a' ha' f' := by

  subst K'
  refine siteInner_pre w a ha f a' ha' f' ?_ hT r hr ?_ d hd
  · ext n : 1
    apply NatTrans.ext
    funext j
    have h := eq_of_heq (he n j)
    have h₀ := limPreIso_component w K.obj n j
    have h₁ := congrArg ((f.f n).app (w.obj j) ≫ ·)
      ((Iso.inv_comp_eq _).mp h₀)
    erw [← Category.assoc _ (limitObjIsoLimitCompEvaluation _ _).hom, h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
    exact h₁
  · rw [(R).mapCochainComplexPlus.map_comp, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.from_single_hom_ext
    exact (congrArg (· ≫ (R).map (a.hom.f 0)) (siteSingleMapInv_f_zero (R) X)).trans
      ((Category.id_comp _).trans (eq_of_heq hq))

end Pre

end Masullo.Foundations.PrismaticSite
