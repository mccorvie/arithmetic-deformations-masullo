module
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Masullo.Foundations.ChartSite.Cohomology
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Masullo.Foundations.ChartSite.NaturalComparison
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
import Mathlib.Algebra.Homology.Functor
public section
noncomputable section
namespace Masullo.ADIII.DeformationDerivedLimits
open CategoryTheory Limits Opposite
open Masullo.ADIII Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
section
variable {A : Type} [CommRing A] {I : Type} [SmallCategory I]

private theorem lift_limits : PreservesLimitsOfSize.{0,0} (moduleCatLift A) :=
  inferInstanceAs (PreservesLimitsOfSize.{0,0}
    (ModuleCat.uliftFunctor.{1,0} A ⋙ ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).toRingHom))

private theorem lift_injective : (moduleCatLift A).PreservesInjectiveObjects := by
  have : (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (ULift.ringEquiv (R := A))
  exact inferInstanceAs ((ModuleCat.uliftFunctor.{1,0} A ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).toRingHom).PreservesInjectiveObjects)

private def limitResolutionIso {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {E : Type*} [Category* E] [Abelian E] (L : C ⥤ E) [L.Additive]
    (X : C) (R : InjectiveResolution X) :
    DerivedCategory.Plus.ι.obj (L.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero X))) ≅
      DerivedCategory.Q.obj (((L.mapHomologicalComplex (.up ℕ)).obj R.cocomplex).extend
        ComplexShape.embeddingUpNat) :=
  L.rightDerivedFunctorPlusInjectiveResolutionIso X R.toCochainComplexResolution ≪≫
    DerivedCategory.Q.mapIso (L.mapExtendIso R.cocomplex ComplexShape.embeddingUpNat)

/-- Paper: Complete III.4.2.4.1, p. 322. The derived limit of a small diagram of modules
commutes with lifting the coefficient universe. -/
theorem lifted_limit (P : I ⥤ ModuleCat.{0} A)
    (R : InjectiveResolution (P ⋙ moduleCatLift A)) :
    Nonempty (DerivedCategory.Q.obj ((((lim : (I ⥤ ModuleCat.{1} (ULift.{1} A)) ⥤
      ModuleCat.{1} (ULift.{1} A)).mapHomologicalComplex (.up ℕ)).obj R.cocomplex).extend
      ComplexShape.embeddingUpNat) ≅
      (moduleCatLift A).mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj
        ((derivedLimit A I).obj (DerivedCategory.Plus.Q.obj (inDegreeZero P))))) := by
  let U := moduleCatLift A
  let W := (Functor.whiskeringRight I (ModuleCat.{0} A) (ModuleCat.{1} (ULift.{1} A))).obj U
  let L := (lim : (I ⥤ ModuleCat.{0} A) ⥤ ModuleCat.{0} A)
  let L' := (lim : (I ⥤ ModuleCat.{1} (ULift.{1} A)) ⥤ ModuleCat.{1} (ULift.{1} A))
  have : U.PreservesInjectiveObjects := lift_injective
  have : PreservesLimitsOfSize.{0,0} U := lift_limits
  have : W.PreservesInjectiveObjects := Masullo.ADIV.CoefficientReduction.whisker_injectives U
  have : PreservesFiniteLimits W := inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringRight I (ModuleCat.{0} A) (ModuleCat.{1} (ULift.{1} A))).obj (moduleCatLift A)))
  have : PreservesFiniteColimits W := by
    apply preservesFiniteColimits_of_evaluation
    intro i
    exact inferInstanceAs (PreservesFiniteColimits ((evaluation I (ModuleCat.{0} A)).obj i ⋙ U))
  have : W.PreservesHomology := Functor.preservesHomologyOfExact W
  have : L.Additive := inferInstanceAs ((lim : (I ⥤ ModuleCat.{0} A) ⥤ ModuleCat.{0} A).Additive)
  have : L'.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  have : EnoughInjectives (I ⥤ ModuleCat.{1} (ULift.{1} A)) :=
    Masullo.ADIV.CoefficientReduction.enoughDiagrams
  let J := injectiveResolution P
  let J' := W.mapInjectiveResolution J
  let e := (limitResolutionIso L' (P ⋙ U) R).symm ≪≫ limitResolutionIso L' (P ⋙ U) J'
  let K := (L.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let f := (NatIso.mapHomologicalComplex (preservesLimitNatIso U).symm (.up ℕ)).app J.cocomplex
  let g := (ComplexShape.embeddingUpNat.extendFunctor _).mapIso f
  refine ⟨e ≪≫ DerivedCategory.Q.mapIso g ≪≫ ?_⟩
  exact DerivedCategory.Q.mapIso (U.mapExtendIso K ComplexShape.embeddingUpNat).symm ≪≫
    (U.mapDerivedCategoryFactors.app (K.extend ComplexShape.embeddingUpNat)).symm ≪≫
    U.mapDerivedCategory.mapIso (limitResolutionIso L P J).symm

end

section
variable {I J E : Type*} [Category* I] [Category* J] [Category* E] [Abelian E]
  [HasLimitsOfShape I E] [HasLimitsOfShape J E]

/-- Reindexing an injective resolution along an equivalence preserves the derived limit. -/
theorem reindex_resolution (e : I ⥤ J) [e.IsEquivalence] (P : J ⥤ E)
    (R : InjectiveResolution P) :
    ∃ R' : InjectiveResolution (e ⋙ P),
      Nonempty (DerivedCategory.Q.obj ((((lim : (J ⥤ E) ⥤ E).mapHomologicalComplex (.up ℕ)).obj
        R.cocomplex).extend ComplexShape.embeddingUpNat) ≅
        DerivedCategory.Q.obj ((((lim : (I ⥤ E) ⥤ E).mapHomologicalComplex (.up ℕ)).obj
        R'.cocomplex).extend ComplexShape.embeddingUpNat)) := by
  let W := (Functor.whiskeringLeft I J E).obj e
  have : W.IsEquivalence := (e.asEquivalence.symm.congrLeft).isEquivalence_functor
  have : W.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  have : W.PreservesHomology := Functor.preservesHomologyOfExact W
  let R' := W.mapInjectiveResolution R
  have : (lim : (I ⥤ E) ⥤ E).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  have : (lim : (J ⥤ E) ⥤ E).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  let u := (NatIso.mapHomologicalComplex (Functor.Initial.limIso e).symm (.up ℕ)).app R.cocomplex
  exact ⟨R', ⟨DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso u)⟩⟩

end

section
variable {A : Type} [CommRing A] {I : Type} [SmallCategory I]

/-- Paper: Complete III.4.2.4.1, p. 322. Collapse the surjective precision tower and
cosimplicial index using the chart-site comparison of Lemma II.2.1.2.1. -/
theorem precisionSimplex (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} A)
    (hD : SurjectivePrecision D) :
    Nonempty ((derivedLimit A ((I × SimplexCategory) × ℕ+ᵒᵈ)).obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero (levelModules D))) ≅
      (derivedLimit A I).obj (DerivedCategory.Plus.Q.obj (cechDiagram D))) := by
  obtain ⟨_, e₁, _, _⟩ := sections_over_charts D
  obtain ⟨_, e₂, _, _⟩ := siteCohomology_iso_derivedLimit D hD
  exact ⟨e₁.symm ≪≫ e₂⟩
end

section
variable {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
  {B : Type*} [Category* B] [Abelian B]

private theorem limit_unit (T : A ⥤ B) [T.Additive] (K : CochainComplex.Plus A)
    (hK : ∀ n, Injective (K.obj.X n)) : IsIso (T.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨m, hm⟩ := K.property
  let L : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective A) K.obj hK
  have hL : L.IsStrictlyGE m :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L (InjectiveObject.ι A) m).mp hm
  let J : CochainComplex.Plus (InjectiveObject A) := ⟨L, m, hL⟩
  exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A).mapCochainComplexPlus.obj J)))

/-- A quasi-isomorphism to a bounded-below complex of injectives computes a right derived
functor by its termwise application. -/
theorem derived_from_resolution (T : A ⥤ B) [T.Additive] (K L : CochainComplex.Plus A)
    (u : K ⟶ L) (hu : QuasiIso u.hom) (hL : ∀ n, Injective (L.obj.X n)) :
    Nonempty (DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj L.obj)) := by
  have : IsIso (DerivedCategory.Plus.Q.map u) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hu
  have := limit_unit T L hL
  exact ⟨DerivedCategory.Plus.ι.mapIso ((T.rightDerivedFunctorPlus.mapIso
    (asIso (DerivedCategory.Plus.Q.map u))) ≪≫ (asIso (T.rightDerivedFunctorPlusUnit.app L)).symm)⟩

end

section
variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]

/-- Restriction along a functor with filtered costructured arrow categories preserves
injective module diagrams, since its left Kan extension is exact. -/
theorem filtered_restriction_injective (b : I ⥤ J) (hb : ∀ j, IsFiltered (CostructuredArrow b j)) :
    ((Functor.whiskeringLeft I J (ModuleCat.{0} R)).obj b).PreservesInjectiveObjects := by
  let L : (I ⥤ ModuleCat.{0} R) ⥤ (J ⥤ ModuleCat.{0} R) := b.lan
  have : PreservesFiniteLimits L := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro K _ _
    apply preservesLimitsOfShape_of_evaluation L K
    intro j
    have := hb j
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim (ModuleCat.{0} R) b j).symm
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (b.lanAdjunction _)

end

section
variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsCoverDense K] [u.IsLocallyFull K]
  [HasLimitsOfShape Cᵒᵖ A]

private theorem dense_limitPre (F : Dᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf K F) [HasLimit F] :
    IsIso (limit.pre F u.op) := by
  apply isIso_of_yoneda_map_bijective
  intro X
  let e := (limit.isLimit F).homEquiv (W := X)
  let e' := (limit.isLimit (u.op ⋙ F)).homEquiv (W := X)
  have h := u.whiskerLeft_obj_map_bijective_of_isCoverDense (K := K)
    ((Functor.const _).obj X) F hF
  have hh : (fun f => e' (f ≫ limit.pre F u.op)) =
      (fun f => Functor.whiskerLeft u.op (e f)) := by
    funext f
    apply NatTrans.ext
    funext U
    exact Category.assoc _ _ _ |>.trans (congrArg (f ≫ ·) (limit.pre_π F u.op U))
  have hcomp : Function.Bijective (e' ∘ fun f => f ≫ limit.pre F u.op) := by
    rw [Function.comp_def, hh]
    exact h.comp e.bijective
  exact (Function.Bijective.of_comp_iff' e'.bijective _).1 hcomp

private def denseSectionsIso {T : D} (hT : IsTerminal T) :
    sheafToPresheaf K A ⋙ (evaluation _ A).obj (op T) ≅
    sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj u.op ⋙ lim := by
  have : HasLimitsOfShape Dᵒᵖ A := ⟨fun F ↦ ⟨⟨_, limitOfDiagramInitial hT.op F⟩⟩⟩
  have (F : Sheaf K A) : IsIso (limit.pre F.obj u.op) := dense_limitPre K u F.obj F.property
  refine NatIso.ofComponents (fun F ↦
    (limitOfDiagramInitial hT.op F.obj).conePointUniqueUpToIso (limit.isLimit F.obj) ≪≫
      asIso (limit.pre F.obj u.op)) ?_
  intro F G f
  apply limit.hom_ext
  intro V
  let eF := (limitOfDiagramInitial hT.op F.obj).conePointUniqueUpToIso (limit.isLimit F.obj)
  let eG := (limitOfDiagramInitial hT.op G.obj).conePointUniqueUpToIso (limit.isLimit G.obj)
  have hF : eF.hom ≫ limit.π F.obj (u.op.obj V) = F.obj.map (hT.op.to (u.op.obj V)) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  have hG : eG.hom ≫ limit.π G.obj (u.op.obj V) = G.obj.map (hT.op.to (u.op.obj V)) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  simp only [Functor.comp_map, evaluation_obj_map, Iso.trans_hom, asIso_hom,
    Category.assoc, lim_map, limMap_π]
  change f.hom.app (op T) ≫ eG.hom ≫ limit.pre G.obj u.op ≫ limit.π (u.op ⋙ G.obj) V =
    eF.hom ≫ limit.pre F.obj u.op ≫ limit.π (u.op ⋙ F.obj) V ≫ f.hom.app (u.op.obj V)
  rw [limit.pre_π, limit.pre_π_assoc, hG, ← Category.assoc eF.hom, hF]
  exact (f.hom.naturality (hT.op.to (u.op.obj V))).symm

/-- Global sections of a sheaf on a site with a terminal object can be computed as the
limit of its values on a cover-dense locally full subsite. -/
theorem denseSections_comparison {T : D} (hT : IsTerminal T) :
    Nonempty (sheafToPresheaf K A ⋙ (evaluation _ A).obj (op T) ≅
      sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj u.op ⋙ lim) :=
  ⟨denseSectionsIso K u hT⟩

end


section

open AlgebraicTopology HomologicalComplex
open Masullo.ADII.Scholze.RelativeTotal
open scoped Simplicial

variable {A : Type} [CommRing A]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)

/-- An additive functor commutes with the alternating coface complex. -/
@[expose] def alternatingMapIso {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
    (F : V ⥤ W) [F.Additive] (L : SimplexCategory ⥤ V) :
    (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex V).obj L) ≅
      (alternatingCofaceMapComplex W).obj (L ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    obtain rfl : i+1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ((alternatingCofaceMapComplex W).obj (L ⋙ F)).d _ _ =
      F.map (((alternatingCofaceMapComplex V).obj L).d _ _)
    refine (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (L ⋙ F)) i).trans ?_
    refine Eq.trans ?_ (congrArg F.map (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD L) i)).symm
    simp only [AlternatingCofaceMapComplex.objD, F.map_sum, F.map_zsmul]
    rfl)

variable {C : Type} [SmallCategory C] (M : C ⥤ CosimplicialObject (ModuleCat.{0} A)) (c : C)
local notation "N" => Functor.obj (HomologicalComplex.asFunctor (normalizedCochains M)) c

private theorem norm_d (n : ℕ) (x : (N).X n) :
    (((N).d n (n+1)) x).val = AlternatingCofaceMapComplex.objD (M.obj c) n x.val := by
  dsimp only [HomologicalComplex.asFunctor, normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  have e : cosimplicialCofaceSum (M.obj c) n =
      (AlternatingCofaceMapComplex.objD (M.obj c) n).hom := by
    simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact DFunLike.congr_fun e x.val

private theorem alt_d (n : ℕ) :
    ((Alt).obj (M.obj c)).d n (n+1) = AlternatingCofaceMapComplex.objD (M.obj c) n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (M.obj c)) n

private def inc : N ⟶ (Alt).obj (M.obj c) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cosimplicialNormSubmodule (M.obj c) n).subtype)
    fun n => by
      rw [alt_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => norm_d M c n x)

private def normIso : N ≅ normalized (M.obj c) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    trans AlternatingCofaceMapComplex.objD (M.obj c) i x.val
    · erw [normalized_d]
      rfl
    · exact (norm_d M c i x).symm)

private theorem inc_quasiIso : QuasiIso (inc M c) := by
  let f := (normIso M c).hom ≫ (Masullo.ADII.Scholze.RelativeTotal.inclusion A).app (M.obj c)
  have h : inc M c = f := by
    apply HomologicalComplex.hom_ext
    intro n
    change (inc M c).f n = (𝟙 _) ≫ ((Masullo.ADII.Scholze.RelativeTotal.inclusion A).app (M.obj c)).f n
    rw [Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (inclusion_val (M.obj c) n z).symm
  rw [h]
  have h₁ : QuasiIso (normIso M c).hom := inferInstance
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := inclusion_quasiIso _)

private def normalizationInclusion :
    normalizedCochains M ⟶ (alternatingCofaceMapComplex _).obj M.flip :=
  CochainComplex.ofHom (fun n =>
    { app := fun x => (inc M x).f n
      naturality := fun {_ _} _ => rfl }) fun n => by
      apply NatTrans.ext
      funext x
      let V := (evaluation _ (ModuleCat.{0} A)).obj x
      have h := ((inc M x) ≫ (alternatingMapIso V M.flip).inv).comm n (n+1)
      exact h.symm

private theorem normalizationInclusion_quasiIso : QuasiIso (normalizationInclusion M) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro x
  let V := (evaluation _ (ModuleCat.{0} A)).obj x
  let q := (alternatingMapIso V M.flip).symm
  let g := inc M x
  have : QuasiIso g := inc_quasiIso M x
  have he : ((V.mapHomologicalComplex (.up ℕ)).map (normalizationInclusion M)) = g ≫ q.hom := by
    ext n : 1
    exact (Category.comp_id _).symm
  rw [he]
  have hq : QuasiIso q.hom := inferInstance
  exact quasiIso_comp _ _ (hφ := inc_quasiIso M x) (hφ' := hq)

/-- Paper: Complete III.4.2.4.1, p. 322. The normalized cochains of the completed
cosimplicial module diagram include quasi-isomorphically into the alternating coface complex. -/
theorem normalization_comparison :
    ∃ i : normalizedCochains M ⟶ (alternatingCofaceMapComplex _).obj M.flip, QuasiIso i :=
  ⟨normalizationInclusion M, normalizationInclusion_quasiIso M⟩

end

section
variable {Λ A : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] (F : System A)
variable [Algebra Λ F.limit]


/-- The positive-index tower of ideal quotients in the coefficient module category. -/
@[expose] def positiveTower : ℕ+ᵒᵈ ⥤ ModuleCat.{0} Λ where
  obj r := ModuleCat.of Λ (A ⧸ F.level (OrderDual.ofDual r).val)
  map f := ModuleCat.ofHom (Ideal.Quotient.factorₐ Λ (F.anti (leOfHom f))).toLinearMap
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl

private def proj (hF : ∀ a : Λ, algebraMap Λ F.limit a = F.of (algebraMap Λ A a)) (n : ℕ) : F.limit →ₗ[Λ] (A ⧸ F.level n) where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, hF]
    rfl

private def towerCone (hF : ∀ a : Λ, algebraMap Λ F.limit a = F.of (algebraMap Λ A a)) : Cone (positiveTower (Λ := Λ) F) where
  pt := ModuleCat.of Λ F.limit
  π := {
    app r := ModuleCat.ofHom (proj F hF (OrderDual.ofDual r).val)
    naturality := fun r s f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x.val s.val = Ideal.Quotient.factor (F.anti (leOfHom f)) (x.val r.val)
      exact (F.compat x (leOfHom f)).symm }

private def stage (n : ℕ) : ℕ+ := ⟨n+1, Nat.succ_pos _⟩

private def coneComponent (c : Cone (positiveTower (Λ := Λ) F)) (r : ℕ+) :
    c.pt →ₗ[Λ] A ⧸ F.level r.val := (c.π.app (OrderDual.toDual r)).hom

private def coneSeq (c : Cone (positiveTower (Λ := Λ) F)) (x : c.pt) :
    ∀ n : ℕ, A ⧸ F.level n
  | 0 => F.step 0 (coneComponent F c (stage 0) x)
  | n+1 => coneComponent F c (stage n) x

private theorem coneSeq_mem (c : Cone (positiveTower (Λ := Λ) F)) (x : c.pt) :
    coneSeq F c x ∈ F.limit := by
  rw [System.limit, TauCeti.mem_ringTowerLimit]
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    let f : OrderDual.toDual (stage (n+1)) ⟶ OrderDual.toDual (stage n) :=
      homOfLE (show stage n ≤ stage (n+1) from Nat.le_succ _)
    have h := ConcreteCategory.congr_hom (c.w f) x
    exact h

private def coneLift (hF : ∀ a : Λ, algebraMap Λ F.limit a = F.of (algebraMap Λ A a)) (c : Cone (positiveTower (Λ := Λ) F)) : c.pt ⟶ (towerCone (Λ := Λ) F hF).pt :=
  ModuleCat.ofHom {
    toFun x := ⟨coneSeq F c x, coneSeq_mem F c x⟩
    map_add' x y := by
      apply Subtype.ext
      funext n
      cases n with
      | zero => exact (congrArg (F.step 0) (map_add (coneComponent F c (stage 0)) x y)).trans (map_add (F.step 0) _ _)
      | succ n => exact map_add (coneComponent F c (stage n)) _ _
    map_smul' a x := by
      apply Subtype.ext
      funext n
      rw [RingHom.id_apply]
      change coneSeq F c (a • x) n = (proj (Λ := Λ) F hF n) (a • (⟨coneSeq F c x, coneSeq_mem F c x⟩ : F.limit))
      rw [map_smul]
      cases n with
      | zero =>
        have h := map_smul (coneComponent F c (stage 0)) a x
        change F.step 0 (coneComponent F c (stage 0) (a • x)) =
          a • F.step 0 (coneComponent F c (stage 0) x)
        rw [h]
        exact map_smul (Ideal.Quotient.factorₐ Λ (F.anti (Nat.le_succ 0))).toLinearMap _ _
      | succ n => exact map_smul (coneComponent F c (stage n)) _ _ }

private theorem pnat_stage (r : ℕ+) : stage (r.val - 1) = r := by
  apply Subtype.ext
  exact Nat.sub_add_cancel r.property

private def towerLimit (hF : ∀ a : Λ, algebraMap Λ F.limit a = F.of (algebraMap Λ A a)) : IsLimit (towerCone (Λ := Λ) F hF) where
  lift := coneLift F hF
  fac c r := by
    let s := OrderDual.ofDual r
    have h : stage (s.val - 1) = s := pnat_stage s
    change coneLift F hF c ≫ (towerCone F hF).π.app (OrderDual.toDual s) = c.π.app (OrderDual.toDual s)
    rw [← h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change coneSeq F c x ((s.val - 1) + 1) = coneComponent F c (stage (s.val - 1)) x
    rfl
  uniq c m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    cases n with
    | zero =>
      have h := ConcreteCategory.congr_hom (hm (OrderDual.toDual (stage 0))) x
      change (m x).val 1 = coneComponent F c (stage 0) x at h
      change (m x).val 0 = F.step 0 (coneComponent F c (stage 0) x)
      rw [← h]
      exact (F.compat (m x) (Nat.le_succ 0)).symm
    | succ n =>
      change (m x).val (n+1) = coneComponent F c (stage n) x
      exact ConcreteCategory.congr_hom (hm (OrderDual.toDual (stage n))) x

/-- The limit of a tower of ideal quotients at positive indices is the module of
compatible sequences at all natural indices. -/
theorem positiveTower_comparison (hF : ∀ a : Λ, algebraMap Λ F.limit a = F.of (algebraMap Λ A a)) :
    ∃ e : ModuleCat.of Λ F.limit ≅ limit (positiveTower (Λ := Λ) F),
      ∀ (r : ℕ+ᵒᵈ) (x : F.limit), limit.π (positiveTower (Λ := Λ) F) r (e.hom x) = x.val (OrderDual.ofDual r).val := by
  let e := (towerLimit F hF).conePointUniqueUpToIso (limit.isLimit (positiveTower (Λ := Λ) F))
  refine ⟨e, ?_⟩
  intro r x
  exact ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp (towerLimit F hF) _ r) x

end

/-- Equality of two ideals induces an isomorphism of their quotient modules. -/
@[expose] def quotientModuleIso {Λ A : Type} [CommRing Λ] [CommRing A] [Algebra Λ A]
    {I₀ I₁ : Ideal A} (e : I₀ = I₁) : ModuleCat.of Λ (A ⧸ I₀) ≅ ModuleCat.of Λ (A ⧸ I₁) :=
  (Ideal.quotientEquivAlgOfEq Λ e).toLinearEquiv.toModuleIso

/-- The quotient-module isomorphism carries a representative to the same representative. -/
theorem quotientModuleIso_mk {Λ A : Type} [CommRing Λ] [CommRing A] [Algebra Λ A]
    {I₀ I₁ : Ideal A} (e : I₀ = I₁) (y : A) :
    (quotientModuleIso (Λ := Λ) e).hom (Ideal.Quotient.mk I₀ y) = Ideal.Quotient.mk I₁ y :=
  Ideal.quotientEquivAlgOfEq_mk Λ e y


/-- Transport of a chain-map component along an equality of complexes and of its degree modules. -/
theorem compose_degree_transport {V : Type*} [Category* V] [HasZeroMorphisms V]
    {K L : CochainComplex V ℕ} (e : K = L) (n : ℕ) {A B : V} (g : L.X n = A) (f : A ⟶ B) :
    (eqToIso e).hom.f n ≫ eqToHom g ≫ f =
      eqToHom ((congrArg (fun Q : CochainComplex V ℕ ↦ Q.X n) e).trans g) ≫ f := by
  subst L
  simp only [eqToIso_refl, Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp]

/-- A conjugated morphism identity gives the corresponding commutative square. -/
theorem remove_transport {V : Type*} [Category* V] {A A' B B' : V}
    (e : A = A') (h : B = B') (f : A ⟶ B) (g : A' ⟶ B')
    (w : eqToHom e.symm ≫ f ≫ eqToHom h = g) :
    f ≫ eqToHom h = eqToHom e ≫ g := by
  subst A'
  simpa only [eqToHom_refl, Category.id_comp] using w


/-- A commutative square with isomorphisms on two opposite sides commutes after inverting them. -/
theorem invert_square {V : Type*} [Category* V] {A B C D : V}
    (e : A ≅ B) (e' : C ≅ D) (f : A ⟶ C) (g : B ⟶ D)
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  apply (cancel_mono e'.hom).mp
  rw [Category.assoc, e'.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The composite of three commutative squares is a commutative square. -/
theorem compose_squares {V : Type*} [Category* V] {A B C D A' B' C' D' : V}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (a' : A' ⟶ B') (b' : B' ⟶ C') (c' : C' ⟶ D')
    (u : A ⟶ A') (v : B ⟶ B') (w : C ⟶ C') (z : D ⟶ D')
    (ha : u ≫ a' = a ≫ v) (hb : v ≫ b' = b ≫ w) (hc : w ≫ c' = c ≫ z) :
    u ≫ a' ≫ b' ≫ c' = (a ≫ b ≫ c) ≫ z := by
  rw [← Category.assoc u, ha, Category.assoc a, ← Category.assoc v, hb, Category.assoc b, hc]
  simp only [Category.assoc]

end Masullo.ADIII.DeformationDerivedLimits
