module

public import Masullo.PartIII.Chapter4.DeformedDeRham_GlobalAlgebra
public import StacksFrontier.Homology.DerivedComplete
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Diagonal
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Linear.FunctorCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Extended

/-! Derived completeness in Complete III.4.2.4.2, pp. 322–323. The product and
diagonal tests are adapted from Part I, TaylorModel.Totalization.Completeness,
and the affine termwise test from DeformedDeRham_GlobalAlgebra. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamBar

open CategoryTheory Limits Opposite AlgebraicTopology Masullo.ADII.Descent
open Masullo.ADII.Higher Masullo.ADII.Scholze DeformedDeRhamGlobal
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Completeness
variable {R : Type*} [CommRing R]

private theorem complete_iso {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    [HasProductsOfShape ℕ C] {X Y : C} (e : X ≅ Y) (r : R) :
    IsDerivedCompleteAt X r ↔ IsDerivedCompleteAt Y r := by
  rw [isDerivedCompleteAt_iff_isIso, isDerivedCompleteAt_iff_isIso,
    ← isIso_comp_right_iff _ (Limits.Pi.map (fun _ : ℕ ↦ e.hom)), oneSubSmulShift_naturality,
    isIso_comp_left_iff]

private theorem complete_map_iff {C D : Type*}
    [Category* C] [Preadditive C] [Linear R C] [HasProductsOfShape ℕ C]
    [Category* D] [Preadditive D] [Linear R D] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] [PreservesLimitsOfShape (Discrete ℕ) F]
    (X : C) (r : R) :
    IsDerivedCompleteAt (F.obj X) r ↔ IsIso (F.map (oneSubSmulShift X r)) := by
  let p := piComparison F (fun _ : ℕ ↦ X)
  have hp : p ≫ oneSubSmulShift (F.obj X) r = F.map (oneSubSmulShift X r) ≫ p := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, piComparison_comp_π, piComparison_comp_π,
      ← F.map_comp, oneSubSmulShift_π, F.map_sub, F.map_smul]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff p, hp, isIso_comp_right_iff]

private theorem complete_pi {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    [HasProductsOfShape ℕ C] {I : Type} [HasProductsOfShape I C] (X : I → C)
    (r : R) (hX : ∀ i, IsDerivedCompleteAt (X i) r) : IsDerivedCompleteAt (∏ᶜ X) r := by
  let D := Discrete.functor X
  let F := lim (J := Discrete I) (C := C)
  have : F.Additive := by
    constructor
    intro A B f g
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_add, Preadditive.comp_add, Preadditive.add_comp]
  have : F.Linear R := by
    constructor
    intro A B f a
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_smul, Linear.comp_smul, Linear.smul_comp]
  apply isDerivedCompleteAt_map F D r
  rw [isDerivedCompleteAt_iff_isIso]
  have : ∀ i, IsIso ((oneSubSmulShift D r).app i) := by
    intro i
    let E := (evaluation (Discrete I) C).obj i
    have : E.Linear R := ⟨fun {_ _} _ _ ↦ rfl⟩
    exact (complete_map_iff E D r).mp (hX i.as)
  exact NatIso.isIso_of_isIso_app _

end Completeness

section Cochains
variable {R : Type} [CommRing R]
local notation "ModR" => ModuleCat R
local notation "Alt" => alternatingCofaceMapComplex ModR
local notation "Ext" => ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat ModR

private instance altAdd : (Alt).Additive where
  map_add := by intros; ext n : 1; rfl

private instance altLinear : (Alt).Linear R where
  map_smul f r := by ext n : 1; rfl

private instance extendLinear : (Ext).Linear R where
  map_smul {X Y} f r := by
    ext j : 1
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      change (HomologicalComplex.extendMap (r • f) _).f j = r • (HomologicalComplex.extendMap f _).f j
      rw [HomologicalComplex.extendMap_f _ _ hn, HomologicalComplex.extendMap_f _ _ hn]
      change _ ≫ (r • f.f n) ≫ _ = _
      rw [Linear.smul_comp, Linear.comp_smul]
    · exact (X.isZero_extend_X _ j (fun n hn ↦ hj ⟨n, hn⟩)).eq_of_src _ _

private instance altProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (Alt) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesLimitsOfShape (Discrete I) ((evaluation _ ModR).obj ⦋n⦌))

private instance extendProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (Ext) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModR hn).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun X ↦ X.isZero_extend_X _ j (fun n hn ↦ hj ⟨n, hn⟩)

local notation "DAlt" => (Alt) ⋙ (Ext) ⋙ DerivedCategory.Q

private def diagModules (R : Type) [CommRing R] :
    CosimplicialObject (CosimplicialObject (ModuleCat.{0} R)) ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

private instance diagAdd : (diagModules R).Additive where
  map_add := by intros; ext a : 2; rfl

private instance diagLinear : (diagModules R).Linear R where
  map_smul _ _ := by ext a : 2; rfl

private instance diagProducts :
    PreservesLimitsOfShape (Discrete ℕ) (diagModules R) := by
  apply preservesLimitsOfShape_of_evaluation
  intro a
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
    ((evaluation _ (CosimplicialObject ModR)).obj a ⋙ (evaluation _ ModR).obj a))

private theorem complete_alt_diagonal (X : CosimplicialObject (CosimplicialObject ModR))
    (r : R) (hX : ∀ a, IsDerivedCompleteAt ((DAlt).obj (X.obj a)) r) :
    IsDerivedCompleteAt ((DAlt).obj ((diagModules R).obj X)) r := by
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModR) (I := ℕ)
  apply (complete_map_iff (diagModules R ⋙ (DAlt)) X r).mpr
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
    DerivedCategory.isIso_Q_map_iff_quasiIso, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.quasiIso_extendMap_iff]
  apply quasiIso_diagonal_of_rows (oneSubSmulShift X r)
  intro a
  let E := (evaluation SimplexCategory (CosimplicialObject ModR)).obj a
  have : E.Linear R := ⟨fun {_ _} _ _ ↦ rfl⟩
  have h := (complete_map_iff (E ⋙ (DAlt)) X r).mp (hX a)
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
    DerivedCategory.isIso_Q_map_iff_quasiIso, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.quasiIso_extendMap_iff] at h
  exact h

private def asModules (R : Type) [CommRing R] : CommAlgCat.{0} R ⥤ ModuleCat.{0} R :=
  forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)

private instance asModulesProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I) (asModules R) := by
  have : PreservesLimitsOfShape (Discrete I) (asModules R ⋙ forget ModR) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete I)
      ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget _ ⋙ forget CommRingCat))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget ModR)

private def cosimplicialModules (R : Type) [CommRing R] :
    CosimplicialObject (CommAlgCat.{0} R) ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  (Functor.whiskeringRight _ _ _).obj (asModules R)

private lemma complete_alt_product {I : Type} (X : I → CosimplicialObject (CommAlgCat.{0} R))
    (r : R) (hX : ∀ i, IsDerivedCompleteAt ((DAlt).obj (X i ⋙ asModules R)) r) :
    IsDerivedCompleteAt ((DAlt).obj ((∏ᶜ X) ⋙ asModules R)) r := by
  let F := cosimplicialModules R ⋙ (DAlt)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModR) (I := I)
  have := Stacks.DerivedProducts.hasProductsOfShape_derivedCategory (A := ModR) (I := I)
  have : PreservesLimitsOfShape (Discrete I) (cosimplicialModules R) := by
    apply preservesLimitsOfShape_of_evaluation
    intro a
    exact inferInstanceAs (PreservesLimitsOfShape (Discrete I)
      ((evaluation _ _).obj a ⋙ asModules R))
  exact (complete_iso (PreservesProduct.iso F X) r).mpr
    (complete_pi (fun i ↦ F.obj (X i)) r hX)

private theorem lift_complete (K : CochainComplex (ModuleCat.{0} R) ℤ) (t : R)
    (h : IsDerivedCompleteAt (DerivedCategory.Q.obj K) t)
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} R)))] :
    IsDerivedCompleteAt (DerivedCategory.Q.obj
      (((moduleCatLift R).mapHomologicalComplex (.up ℤ)).obj K)) (ULift.up t : ULift.{1} R) := by
  let F := (moduleCatLift R).mapHomologicalComplex (.up ℤ)
  let T : ULift.{1} R := ULift.up t
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat.{0} R) (I := ℕ)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q
    (A := ModuleCat.{1} (ULift.{1} R)) (I := ℕ)
  have : PreservesLimitsOfShape (Discrete ℕ) (moduleCatLift R) := by
    unfold moduleCatLift
    infer_instance
  have hs {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
      F.map (t • f) = T • F.map f := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  have he : piComparison F (fun _ : ℕ ↦ K) ≫ oneSubSmulShift (F.obj K) T =
      F.map (oneSubSmulShift K t) ≫ piComparison F (fun _ : ℕ ↦ K) := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      piComparison_comp_π, piComparison_comp_π, Category.assoc, piComparison_comp_π,
      ← F.map_comp, oneSubSmulShift_π, F.map_sub, hs]
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((complete_map_iff DerivedCategory.Q K t).mp h)
  have hi : IsIso (DerivedCategory.Q.map (F.map (oneSubSmulShift K t))) :=
    isIso_lift_Q _ hq
  apply (complete_map_iff DerivedCategory.Q (F.obj K) T).mpr
  rw [← isIso_comp_left_iff (DerivedCategory.Q.map (piComparison F (fun _ : ℕ ↦ K))),
    ← Functor.map_comp, he, Functor.map_comp]
  infer_instance

end Cochains

section Mixed
variable {B : Type} [CommRing B]
local notation "C₀" => CochainComplex (ModuleCat B : Type 1) ℕ

private theorem complete_of_terms (I : Ideal B) (K : C₀) (hk : ∀ n, IsAdicComplete I (K.X n)) :
    IsDerivedComplete I (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  let L := K.extend ComplexShape.embeddingUpNat
  have hL (j : ℤ) : IsDerivedCompleteModule I (L.X j) := by
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      refine IsDerivedCompleteModule.of_iso ?_ (K.extendXIso ComplexShape.embeddingUpNat hn).symm
      exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective B I
        (K.X n)).1 (hk n)
    · have : Subsingleton (L.X j) := ModuleCat.isZero_iff_subsingleton.mp
        (K.isZero_extend_X ComplexShape.embeddingUpNat j (fun i hi ↦ hj ⟨i, hi⟩))
      exact IsDerivedCompleteModule.of_subsingleton _
  refine (isDerivedComplete_iff_forall_isDerivedCompleteModule_homology I
    (DerivedCategory.Q.obj L)).2 fun j ↦ ?_
  exact (IsDerivedCompleteModule.homology L hL j).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) j).symm.app L)

/-- The normalized, lifted diagonal is complete if each chart is computed
by a complex of complete modules. -/
theorem complete_diagonal {C : Type 1} [Category.{0} C]
    (G : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} B)
    (Y : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} B)
    (hy : ∀ a, ∃ (I : Type) (k : I → C), Y.obj a = ∏ᶜ fun i ↦ G.obj (k i))
    (t : B) (h : ∀ i, ∃ (K : C₀) (f : K ⟶ (alt B).obj (G.obj i)),
      QuasiIso f ∧ ∀ n, IsAdicComplete (Ideal.span {t}) (K.X n))
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} B)))] :
    IsDerivedCompleteAt ((RelativeAlgebra.cochains B ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙
      (moduleCatLift B).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).obj
      (Functor.diag _ ⋙ Functor.uncurry.obj Y))
        (ULift.up t : ULift.{1} B) := by
  let Z := ComplexShape.embeddingUpNat
  let L := Z.extendFunctor (ModuleCat.{0} B) ⋙ DerivedCategory.Q
  have ha (i) : IsDerivedCompleteAt (L.obj ((alt B).obj (G.obj i))) t := by
    obtain ⟨K, f, hf, hc⟩ := h i
    have : IsIso (L.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff f Z).mpr hf)
    exact (complete_iso (asIso (L.map f)) t).mp
      (complete_of_terms (Ideal.span {t}) K hc t (Ideal.mem_span_singleton_self t))
  let W := Functor.diag _ ⋙ Functor.uncurry.obj Y
  have hw : IsDerivedCompleteAt (L.obj ((alt B).obj W)) t := by
    refine complete_alt_diagonal (Y ⋙ cosimplicialModules B) t ?_
    intro a
    obtain ⟨I, k, hk⟩ := hy a
    change IsDerivedCompleteAt (L.obj ((alt B).obj (Y.obj a))) t
    rw [hk]
    exact complete_alt_product (fun i ↦ G.obj (k i)) t (fun i ↦ ha _)
  let p : (alt B).obj W ⟶ (RelativeAlgebra.cochains B).obj W :=
    (RelativeTotal.projection B).app ((RelativeAlgebra.modules B).obj W)
  have hp : QuasiIso p := RelativeTotal.projection_quasiIso _
  have : IsIso (L.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff p Z).mpr hp)
  exact lift_complete (((RelativeAlgebra.cochains B).obj W).extend Z) t
    ((complete_iso (asIso (L.map p)) t).mp hw)

end Mixed
end Masullo.ADIII.DeformedDeRhamBar
