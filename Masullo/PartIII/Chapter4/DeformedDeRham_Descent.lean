module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import StacksFrontier.Homology.DerivedComplete
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness

/-! Descent by reduction modulo a parameter, for Complete III.4.2.4.2, p. 323.
The test for descent is right orthogonality to the kernel of sheafification.
After descent the sections are computed on a bounded below injective resolution. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamDescent

open CategoryTheory Limits Opposite Pretriangulated CochainComplex
attribute [local instance] HasDerivedCategory.standard

section Orthogonal

-- Adapted from StacksFrontier.Homology.DerivedComplete.LeftOrthogonal.
-- Only surjectivity is needed to build a compatible sequence of divisions.
/-- Maps into a derived complete object vanish if every such map is divisible by
the parameter. -/
theorem eq_zero_of_surjective {A : Type*} [CommRing A] {D : Type*} [Category* D]
    [Preadditive D] [Linear A D] [HasProductsOfShape ℕ D] (t : A) {P E : D}
    (hc : IsDerivedCompleteAt E t)
    (hs : Function.Surjective (fun f : P ⟶ E ↦ f ≫ (t • 𝟙 E))) (f : P ⟶ E) : f = 0 := by
  let a : ℕ → (P ⟶ E) := fun n ↦ (Function.surjInv hs)^[n] f
  have ha (n : ℕ) : t • a (n+1) = a n := by
    have h : a (n+1) ≫ (t • 𝟙 E) = a n := by
      rw [show a (n+1) = Function.surjInv hs (a n) from Function.iterate_succ_apply' _ _ _]
      exact Function.surjInv_eq hs _
    rwa [Linear.comp_smul, Category.comp_id] at h
  have : IsIso (oneSubSmulShift E t) := hc
  have hz : Pi.lift a = 0 := by
    rw [← cancel_mono (oneSubSmulShift E t), zero_comp]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, zero_comp, ha, sub_self]
  exact (Pi.lift_comp_π a 0).symm.trans (by rw [hz, zero_comp])

private theorem iso_of_local {D E : Type*} [Category* D] [Category* E] [Preadditive D]
    [Preadditive E] [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor E n).Additive]
    [Pretriangulated D] [Pretriangulated E] (L : D ⥤ E) [L.CommShift ℤ] [L.IsTriangulated]
    {X Y : D} (f : X ⟶ Y) (hf : IsIso (L.map f))
    (hx : ∀ P : D, IsZero (L.obj P) → ∀ g : P ⟶ X, g = 0)
    (hy : ∀ P : D, IsZero (L.obj P) → ∀ g : P ⟶ Y, g = 0) : IsIso f := by
  obtain ⟨P, g, δ, h⟩ := distinguished_cocone_triangle f
  have hP : IsZero (L.obj P) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ h)).mpr hf
  have hs : IsZero (L.obj (P⟦(-1 : ℤ)⟧)) :=
    IsZero.of_iso ((CategoryTheory.shiftFunctor E (-1 : ℤ)).map_isZero hP)
      ((L.commShiftIso (-1 : ℤ)).app P)
  have hr := inv_rot_of_distTriang _ h
  have h₁ : (Triangle.mk f g δ).invRotate.mor₁ = 0 := hx _ hs _
  obtain ⟨a, ha⟩ : ∃ a : Y ⟶ X, 𝟙 X = f ≫ a := Triangle.yoneda_exact₂ _ hr (𝟙 X) (by rw [h₁, zero_comp])
  change 𝟙 X = f ≫ a at ha
  refine ⟨a, ha.symm, ?_⟩
  rw [← sub_eq_zero]
  have hz : f ≫ (a ≫ f - 𝟙 Y) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← ha, Category.id_comp, Category.comp_id, sub_self]
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ h _ hz
  rw [hk, hy _ hP k, comp_zero]

end Orthogonal

section Resolutions
variable {C B : Type*} [Category* C] [Abelian C] [Category* B] [Abelian B]
local notation "Q" => DerivedCategory.Q
local notation "c" => ComplexShape.up ℤ

-- Passing between the derived and homotopy categories for a K-injective target,
-- as in StacksFrontier.Algebra.Homology.InjectiveDimension.Criteria.
private lemma Q_map_surjective_of_isKInjective (A B : CochainComplex C ℤ)
    [B.IsKInjective] : Function.Surjective (DerivedCategory.Q.map : (A ⟶ B) → _) := by
  intro f
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj A) B).surjective
      ((DerivedCategory.quotientCompQhIso C).hom.app A ≫ f ≫
        (DerivedCategory.quotientCompQhIso C).inv.app B)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app A)]
  simp only [← DerivedCategory.quotientCompQhIso_hom_naturality,
    hg, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private lemma homotopy_zero_of_Q_map_eq_zero {A B : CochainComplex C ℤ}
    [B.IsKInjective] (f : A ⟶ B) (hf : DerivedCategory.Q.map f = 0) :
    Nonempty (Homotopy f 0) := by
  apply (HomotopyCategory.quotient_map_eq_zero_iff f).1
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ B).injective
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app B)]
  simp only [DerivedCategory.quotientCompQhIso_hom_naturality,
    hf, comp_zero, zero_comp]

variable (L : C ⥤ B) (U : B ⥤ C) [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem zero_of_map_injective (adj : L ⊣ U) (I : CochainComplex B ℤ) [I.IsKInjective]
    (P : DerivedCategory C)
    (f : P ⟶ (Q).obj ((U.mapHomologicalComplex c).obj I))
    (hf : L.mapDerivedCategory.map f = 0) : f = 0 := by
  let K := (Q).objPreimage P
  let e : (Q).obj K ≅ P := (Q).objObjPreimageIso P
  rw [← cancel_epi e.hom, comp_zero]
  have := isKInjective_mapHomologicalComplex_of_exact U L adj I
  obtain ⟨k, hk₀⟩ := Q_map_surjective_of_isKInjective _ _ (e.hom ≫ f)
  rw [← hk₀]
  let a := adj.mapHomologicalComplex c
  let g := (a.homEquiv K I).symm k
  have hL : (Q).map ((L.mapHomologicalComplex c).map k) = 0 := by
    rw [← cancel_epi (L.mapDerivedCategoryFactors.hom.app K),
      ← L.mapDerivedCategoryFactors_hom_naturality, hk₀, Functor.map_comp, hf, comp_zero,
      zero_comp, comp_zero]
  have hg : (Q).map g = 0 := by
    rw [show g = _ from a.homEquiv_counit (g := k), Functor.map_comp, hL, zero_comp]
  obtain ⟨h⟩ := homotopy_zero_of_Q_map_eq_zero g hg
  have hk := a.homEquiv_unit (X := K) (Y := I) (f := g)
  rw [show a.homEquiv K I g = k from (a.homEquiv K I).apply_symm_apply k] at hk
  rw [hk, Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy C (U.mapHomotopy h),
    Functor.map_zero, Functor.map_zero, comp_zero]

private theorem local_injective (adj : L ⊣ U) (I : CochainComplex B ℤ) [I.IsKInjective]
    (P : DerivedCategory C) (hP : IsZero (L.mapDerivedCategory.obj P))
    (f : P ⟶ (Q).obj ((U.mapHomologicalComplex c).obj I)) : f = 0 := by
  exact zero_of_map_injective L U adj I P f (hP.eq_of_src _ _)

private theorem resolve_from [EnoughInjectives B] [U.Full] [U.Faithful] (adj : L ⊣ U)
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    (hK : ∀ P : DerivedCategory C, IsZero (L.mapDerivedCategory.obj P) →
      ∀ g : P ⟶ (Q).obj K, g = 0) :
    ∃ (I : CochainComplex B ℤ) (a : K ⟶ (U.mapHomologicalComplex c).obj I),
      QuasiIso a ∧ I.IsStrictlyGE n ∧ ∀ n, Injective (I.X n) := by
  let L' := L.mapHomologicalComplex c
  have : CochainComplex.IsStrictlyGE (L'.obj K) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ L.map_isZero (K.isZero_of_isStrictlyGE n i hi)
  obtain ⟨I, i, hi, hI, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (L'.obj K) n
  have := isKInjective_of_injective I n
  let d := adj.mapHomologicalComplex c
  let a := d.homEquiv K I i
  have he : L'.map a ≫ d.counit.app I = i :=
    (d.homEquiv_counit (g := a)).symm.trans ((d.homEquiv K I).symm_apply_apply i)
  have : IsIso (d.counit.app I) := HomologicalComplex.Hom.isIso_of_components _
  have ha : QuasiIso (L'.map a) :=
    (quasiIso_iff_comp_right (L'.map a) (d.counit.app I)).mp (by rw [he]; exact hi)
  have hL : IsIso (L.mapDerivedCategory.map ((Q).map a)) := by
    rw [← isIso_comp_right_iff _ (L.mapDerivedCategoryFactors.hom.app _),
      L.mapDerivedCategoryFactors_hom_naturality]
    exact IsIso.comp_isIso' (by infer_instance) ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha)
  refine ⟨I, a, (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ?_, hge, hI⟩
  exact iso_of_local L.mapDerivedCategory _ hL hK (local_injective L U adj I)

private theorem resolve [EnoughInjectives B] [U.Full] [U.Faithful] (adj : L ⊣ U)
    (K : CochainComplex C ℤ) [K.IsStrictlyGE 0]
    (hK : ∀ P : DerivedCategory C, IsZero (L.mapDerivedCategory.obj P) →
      ∀ g : P ⟶ (Q).obj K, g = 0) :
    ∃ (I : CochainComplex B ℤ) (a : K ⟶ (U.mapHomologicalComplex c).obj I),
      QuasiIso a ∧ I.IsStrictlyGE 0 ∧ ∀ n, Injective (I.X n) := by
  exact resolve_from L U adj K 0 hK

/-- For a bounded below object right orthogonal to the kernel of an exact
localization, restriction detects zero morphisms into that object. -/
theorem zero_of_local [EnoughInjectives B] [U.Full] [U.Faithful] (adj : L ⊣ U)
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    (hK : ∀ P : DerivedCategory C, IsZero (L.mapDerivedCategory.obj P) →
      ∀ g : P ⟶ (Q).obj K, g = 0)
    {P : DerivedCategory C} (g : P ⟶ (Q).obj K) (hg : L.mapDerivedCategory.map g = 0) :
    g = 0 := by
  obtain ⟨I, a, ha, hge, hi⟩ := resolve_from L U adj K n hK
  have := isKInjective_of_injective I n
  rw [← cancel_mono ((Q).map a), zero_comp]
  exact zero_of_map_injective L U adj I P _ (by rw [Functor.map_comp, hg, zero_comp])

end Resolutions

section Restrictions

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {R : Type 1} [CommRing R]

-- Module-valued version of the left Kan extension argument for lower shriek.
private theorem lan_exact (v : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan v] [PreservesLimitsOfShape WalkingParallelPair v]
    [∀ F : Cᵒᵖ ⥤ ModuleCat.{1} R, v.op.HasPointwiseLeftKanExtension F] :
    PreservesFiniteLimits (v.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} R) ⥤ (Dᵒᵖ ⥤ ModuleCat.{1} R)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{1}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Y
  let E := ModuleCat.{1} R
  have := Limits.hasColimitsOfSizeShrink.{0,1,1,1} E
  have := AB5OfSize_shrink.{0,1,1,1} E
  have : HasExactColimitsOfShape (StructuredArrow Y.unop v)ᵒᵖ E :=
    Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer (A := E)
      (structuredArrow_op_span_and_parallelPair_completion v Y.unop).1
      (structuredArrow_op_span_and_parallelPair_completion v Y.unop).2
  have : HasExactColimitsOfShape (CostructuredArrow v.op Y) E :=
    HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence v Y.unop)
  exact preservesLimitsOfShape_of_natIso (Stacks.Sites.LowerShriek.lanEvaluationIsoColim E v.op Y).symm

/-- Restriction along a continuous functor preserving fibre products and equalizers
preserves injectives, since its left adjoint is exact. -/
theorem restrict_injective (v : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [v.IsContinuous J K] [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan v] [PreservesLimitsOfShape WalkingParallelPair v]
    (M : Sheaf K (ModuleCat.{1} R)) (hM : Injective M) :
    Injective ((v.sheafPushforwardContinuous _ J K).obj M) := by
  let E := ModuleCat.{1} R
  have := Limits.hasColimitsOfSizeShrink.{0,1,1,1} E
  have := lan_exact (R := R) v
  have : PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback v E J K) := by
    change PreservesFiniteLimits (sheafToPresheaf J E ⋙ v.op.lan ⋙ presheafToSheaf K E)
    infer_instance
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous v E J K).map_injective _ hM

end Restrictions

section Presheaves

variable {D : Type 1} [Category.{0} D] {R : Type 1} [CommRing R]
local notation "Q" => DerivedCategory.Q

/-- The complex of presheaves associated with a presheaf of cochain complexes. -/
@[expose] def assemble (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ) :
    CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ where
  X i := F ⋙ HomologicalComplex.eval _ _ i
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun U ↦ (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦ (F.obj U).d_comp_d i j k)

private theorem telescope_map {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear R C] [Linear R B]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ B] (t : R) (F : C ⥤ B)
    [F.Additive] [F.Linear R] [PreservesLimitsOfShape (Discrete ℕ) F] (K : C) :
    IsIso (F.map (oneSubSmulShift K t)) ↔ IsIso (oneSubSmulShift (F.obj K) t) := by
  have he : piComparison F (fun _ : ℕ ↦ K) ≫ oneSubSmulShift (F.obj K) t =
      F.map (oneSubSmulShift K t) ≫ piComparison F (fun _ : ℕ ↦ K) := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      piComparison_comp_π, piComparison_comp_π, Category.assoc, piComparison_comp_π,
      ← F.map_comp, oneSubSmulShift_π, F.map_sub, Functor.Linear.map_smul]
  rw [← isIso_comp_right_iff _ (piComparison F (fun _ : ℕ ↦ K)), ← he, isIso_comp_left_iff]

variable [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} R))]

private local instance instModAB4 : AB4StarOfSize.{0} (ModuleCat.{1} R) :=
  AB4StarOfSize_shrink.{0,1} (ModuleCat.{1} R)

private local instance instModExact : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{1} R) :=
  AB4StarOfSize.ofShape ℕ

private local instance instPresheafProducts : HasProductsOfShape ℕ
    (DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{1} R)) :=
  Stacks.DerivedProducts.hasProductsOfShape_nat (A := Dᵒᵖ ⥤ ModuleCat.{1} R)

private theorem assemble_complete (t : R) (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ)
    (h : ∀ X, IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{1} R)).obj (F.obj X)) t) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := Dᵒᵖ ⥤ ModuleCat.{1} R)).obj (assemble F)) t := by
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := Dᵒᵖ ⥤ ModuleCat.{1} R)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := Dᵒᵖ ⥤ ModuleCat.{1} R) (I := ℕ)
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{1} R)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat.{1} R) (I := ℕ)
  rw [isDerivedCompleteAt_iff_isIso,
    ← telescope_map t (DerivedCategory.Q (C := Dᵒᵖ ⥤ ModuleCat.{1} R)) (assemble F),
    DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
  intro X
  let E := (evaluation Dᵒᵖ (ModuleCat.{1} R)).obj X
  let G : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ ⥤ CochainComplex (ModuleCat.{1} R) ℤ :=
    E.mapHomologicalComplex (.up ℤ)
  have : E.Linear R := ⟨fun _ _ ↦ rfl⟩
  change QuasiIso (G.map (oneSubSmulShift (assemble F) t))
  have hx : IsIso (oneSubSmulShift ((Q).obj (G.obj (assemble F))) t) := h X
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← Functor.comp_map,
    telescope_map t (G ⋙ (DerivedCategory.Q (C := ModuleCat.{1} R))) (assemble F)]
  exact hx

/-- Étale descent of the reduction is tested on all complexes killed by sheafification. -/
@[expose] def ReductionLocal (J : GrothendieckTopology D) (t : R)
    (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ) : Prop :=
  let L := presheafToSheaf J (ModuleCat.{1} R)
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  ∀ P : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{1} R), IsZero (L.mapDerivedCategory.obj P) →
    ∀ g : P ⟶ (Q).obj (mappingCone (t • 𝟙 (assemble F))), g = 0

/-- Objectwise derived completeness and descent modulo the parameter suffice to
compute the original presheaf by a single bounded below complex of injective sheaves. -/
theorem resolve_of_reduction (J : GrothendieckTopology D) (t : R)
    (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ)
    (hF : ∀ X, (F.obj X).IsStrictlyGE 0)
    (hc : ∀ X, IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{1} R)).obj (F.obj X)) t)
    (hl : ReductionLocal J t F) :
    ∃ (I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ)
      (a : F ⟶ (((sheafToPresheaf J _).mapHomologicalComplex (.up ℤ)).obj I).asFunctor),
      I.IsStrictlyGE 0 ∧ (∀ n, Injective (I.X n)) ∧ ∀ X, QuasiIso (a.app X) := by
  let A := ModuleCat.{1} R
  let L := presheafToSheaf J A
  let U := sheafToPresheaf J A
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : IsGrothendieckAbelian.{1,1,2} (Sheaf J A) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : EnoughInjectives (Sheaf J A) := IsGrothendieckAbelian.enoughInjectives.{1}
  have : (assemble F).IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ Functor.isZero _ fun X ↦ (F.obj X).isZero_of_isStrictlyGE 0 i hi
  have hK (P : DerivedCategory (Dᵒᵖ ⥤ A)) (hp : IsZero (L.mapDerivedCategory.obj P))
      (g : P ⟶ (Q).obj (assemble F)) : g = 0 := by
    refine eq_zero_of_surjective t (assemble_complete t F hc) ?_ g
    intro f
    have hd := DerivedCategory.mappingCone_triangle_distinguished (t • 𝟙 (assemble F))
    obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ _ hd f (hl P hp _)
    refine ⟨v, ?_⟩
    change f = v ≫ (Q).map (t • 𝟙 (assemble F)) at hv
    rw [Functor.Linear.map_smul, DerivedCategory.Q.map_id (assemble F)] at hv
    exact hv.symm
  obtain ⟨I, a, ha, hge, hi⟩ := resolve L U (sheafificationAdjunction J A) (assemble F) hK
  exact ⟨I, HomologicalComplex.complexOfFunctorsToFunctorToComplex.map a, hge, hi,
    (HomologicalComplex.quasiIso_iff_evaluation a).mp ha⟩

end Presheaves
end Masullo.ADIII.DeformedDeRhamDescent
