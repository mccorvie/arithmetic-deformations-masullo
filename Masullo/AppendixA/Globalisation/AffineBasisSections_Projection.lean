module

public import Masullo.AppendixA.Globalisation.AffineBasisSections_Limits
import Masullo.AppendixA.Globalisation.AffineBasisSections_Projection_Imports

/-! Realizing derived base change by a natural map from the scalar cone. -/

noncomputable section
namespace Masullo.ADI.Globalization.SpecialFibre
open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex Mod ℤ

open scoped TensorProduct ChangeOfRings Pointwise
open CochainComplex CochainComplex.DerivedExtensionScalars
local notation "t" => (algebraMap S Sh h)

section

-- The quotient description of the unit and the Milnor projection formulas
-- below are local versions of the private computations in CompletedDiagram.
private def quotientLinearEquiv {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B B) ≃ₗ[A] A ⧸ RingHom.ker f :=
  let e := (RingHom.quotientKerEquivOfSurjective hf).symm
  { e.toAddEquiv with
    map_smul' := fun r x ↦ by
      let y : B := x
      show e (f r * y) = r • e y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }

private def tensorQuotient {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (M : ModuleCat.{0} A) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[A]
      M ⧸ (RingHom.ker f • (⊤ : Submodule A M)) :=
  (TensorProduct.congr (quotientLinearEquiv f hf) (LinearEquiv.refl A M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))

private theorem tensorQuotient_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (M : ModuleCat.{0} A) (x : M) :
    tensorQuotient f hf M ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) =
      Submodule.Quotient.mk x := by
  let B' := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let e : B' ≃ₗ[A] A ⧸ RingHom.ker f := quotientLinearEquiv f hf
  let one : B' := (1 : B)
  have he : e one = 1 := map_one (RingHom.quotientKerEquivOfSurjective hf).symm
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  show TensorProduct.quotTensorEquivQuotSMul M _ (TensorProduct.congr e (LinearEquiv.refl A M)
    (one ⊗ₜ[A] x)) = _
  rw [TensorProduct.congr_tmul, he, LinearEquiv.refl_apply,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

private theorem tensorUnit_exact {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (r : A)
    (hk : RingHom.ker f = Ideal.span {r}) (M : ModuleCat.{0} A) :
    let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app M
    Function.Exact (fun x : M ↦ r • x) u ∧ Function.Surjective u := by
  dsimp only
  let e := tensorQuotient f hf M
  constructor
  · intro x
    rw [← e.map_eq_zero_iff, tensorQuotient_unit, Submodule.Quotient.mk_eq_zero,
      hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((tensorQuotient_unit f hf M x).trans hx)⟩

/-- An injective scalar action and its termwise quotient form a short exact sequence of complexes. -/
private theorem shortExact_of_scalar {P Z : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (r : Sh) (π : P ⟶ Z) (hP : ∀ i, IsSMulRegular (P.X i) r)
    (hπ : ∀ i, Function.Exact (fun x : P.X i ↦ r • x) (π.f i))
    (hs : ∀ i, Function.Surjective (π.f i)) :
    ∃ w : (r • 𝟙 P) ≫ π = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (r • 𝟙 P) ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (hπ i _).mpr ⟨x, rfl⟩
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_⟩
  exact ModuleCat.shortComplex_shortExact _ (hπ i) (hP i) (hs i)

private theorem cancel_square {A B C D : Cx} {a : A ⟶ B} {b : A ⟶ C} {c : C ⟶ D} {d : B ⟶ D}
    (e : a ≫ d = b ≫ c) (ha : QuasiIso a) (hb : QuasiIso b) (hc : QuasiIso c) : QuasiIso d := by
  rw [← quasiIso_iff_comp_left a d, e]
  infer_instance

/-- A derived base-change isomorphism makes the actual cone projection a quasi-isomorphism. -/
private theorem cone_projection (m : ℕ)
    {P : CochainComplex (ModuleCat.{0} Sh) ℤ} {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (π : P ⟶ (resShZ m).obj Y)
    (wP : (t ^ m • 𝟙 P) ≫ π = 0)
    (hR : qis Sh ≤ (qis Sh).inverseImage (scalarCone (t ^ m)))
    (hD : IsIso ((totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).comparison.app P ≫
      DerivedCategory.Q.map (extTranspose m π))) :
    QuasiIso (mappingCone.descShortComplex (ShortComplex.mk _ _ wP)) := by
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)
  let U := ModuleCat.restrictScalars (shToSm m)
  obtain ⟨B, q, hB, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution P
  let η : B ⟶ (resShZ m).obj ((extShZ m).obj B) :=
    ((ModuleCat.extendRestrictScalarsAdj (shToSm m)).unit.mapHomologicalComplex (.up ℤ)).app B
  let a := extTranspose m (q ≫ π)
  have hu (i : ℤ) := tensorUnit_exact (shToSm m) (shToSm_witness m).1 _
    (shToSm_witness m).2 (B.X i)
  have hr : IsRegular (t ^ m) := ((Polynomial.monic_X_sub_C (1 : ℤ)).isRegular.adicCompletion).pow m
  have hb (i : ℤ) : IsSMulRegular (B.X i) (t ^ m) :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hr
  obtain ⟨wB, hSB⟩ := shortExact_of_scalar (t ^ m) η hb
    (fun i ↦ (hu i).1) (fun i ↦ (hu i).2)
  let α : ShortComplex.mk _ _ wB ⟶ ShortComplex.mk _ _ wP :=
    { τ₁ := q
      τ₂ := q
      τ₃ := (resShZ m).map a
      comm₁₂ := by
        show q ≫ (t ^ m • 𝟙 P) = (t ^ m • 𝟙 B) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        apply HomologicalComplex.hom_ext
        intro i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (extTranspose_spec m (q ≫ π) i x).symm }
  have hi : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have he : (extShZ m).map q ≫ extTranspose m π = a := by
    apply (exists_extTranspose m (q ≫ π)).unique
    · intro i x
      exact extTranspose_spec m π i (q.f i x)
    · exact extTranspose_spec m (q ≫ π)
  have hBiso := D.comparison_isIso_of_kFlat B hB
  have hm : DerivedCategory.Q.map ((extShZ m).map q) ≫
      DerivedCategory.Q.map (extTranspose m π) = DerivedCategory.Q.map a :=
    (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg (fun g ↦ DerivedCategory.Q.map g) he)
  have hcomp : (DerivedCategory.Q ⋙ D.functor).map q ≫
      (D.comparison.app P ≫ DerivedCategory.Q.map (extTranspose m π)) =
      D.comparison.app B ≫ DerivedCategory.Q.map a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (D.comparison.naturality q)).trans
      ((Category.assoc _ _ _).trans (congrArg (D.comparison.app B ≫ ·) hm)))
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) := D.functor.map_isIso (DerivedCategory.Q.map q)
  have hba : IsIso (D.comparison.app B ≫ DerivedCategory.Q.map a) := by
    rw [← hcomp]
    exact IsIso.comp_isIso' inferInstance hD
  have ha : IsIso (DerivedCategory.Q.map a) := by
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hBiso hba
  have hqa := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ha
  have qa : QuasiIso ((resShZ m).map a) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology a U).mpr hqa
  have hq' : QuasiIso ((scalarCone (t ^ m)).map q) := hR _ hq
  have eq : (scalarCone (t ^ m)).map q ≫ mappingCone.descShortComplex (ShortComplex.mk _ _ wP) =
      mappingCone.descShortComplex (ShortComplex.mk _ _ wB) ≫ (resShZ m).map a :=
    mappingCone.descShortComplex_naturality α
  have hdesc := mappingCone.quasiIso_descShortComplex hSB
  exact cancel_square eq hq' hdesc qa

open CochainComplex HomComplex in
private theorem fst_nat {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫ CochainComplex.mappingCocone.fst φ₂ =
      CochainComplex.mappingCocone.fst φ₁ ≫ a := by
  ext p : 1
  have hf : ∀ {K L : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : K ⟶ L),
      (mappingCocone.fst φ).f p = (mappingCone.fst φ).1.v (p + -1) p (by lia) := by
    intro K L φ
    simp only [mappingCocone.fst, Int.reduceNeg, HomologicalComplex.neg_f_apply,
      shiftFunctor_obj_X', Cocycle.homOf_f, Cocycle.leftShift_coe,
      Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by lia), shiftFunctor_obj_X, mul_zero,
      Int.reduceSub, mul_neg, neg_mul, one_mul, neg_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, EuclideanDomain.div_self, zero_add, Int.negOnePow_one,
      shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      Units.neg_smul, one_smul]
    rfl
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫ (mappingCocone.fst φ₂).f p =
    (mappingCocone.fst φ₁).f p ≫ a.f p
  rw [hf φ₁, hf φ₂]
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia)
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_fst_v,
      Category.comp_id]
    exact (mappingCone.inl_v_fst_v_assoc φ₁ p (p + -1) (by lia) (a.f p)).symm
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v, comp_zero]
    exact ((mappingCone.inr_f_fst_v_assoc φ₁ (p + -1) p (by lia) (a.f p)).trans zero_comp).symm

variable {Ch : Choices} (K : KanModel Ch)

private theorem proj_nat (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (completedCh K).map f ≫ completedProj K m R₂ =
      completedProj K m R₁ ≫ (resShZ m).map ((K.G m).map f) := by
  have h1 := fst_nat (towerShift ((towerSh K).flip.obj R₁))
    (towerShift ((towerSh K).flip.obj R₂))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (towerShift_naturality ((towerSh K).flip.map f))
  have h2 : (completedCh K).map f ≫ completedProj K m R₂ =
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map _ _
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (towerShift_naturality ((towerSh K).flip.map f))) ≫
        CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₂))) ≫
        Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m :=
    (Category.assoc _ _ _).symm
  refine h2.trans ((congrArg (· ≫ Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m)
    h1).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₁)) ≫ ·)
    (Limits.Pi.map_π _ m)).trans ?_
  exact (Category.assoc _ _ _).symm

private theorem ann (m : ℕ) (R : AffObj) :
    (t ^ m • 𝟙 ((completedCh K).obj R)) ≫ completedProj K m R = 0 := by
  have ht : shToSm m (t ^ m) = 0 := by
    rw [← RingHom.mem_ker, (shToSm_witness m).2]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (completedProj K m R).f i (t ^ m • x) = 0
  rw [map_smul]
  change shToSm m (t ^ m) • (show ((K.G m).obj R).X i from (completedProj K m R).f i x) = 0
  rw [ht, zero_smul]

/-- The projection from the Milnor complex induces a natural comparison on scalar cones. -/
public theorem projection (m : ℕ)
    (hR : qis Sh ≤ (qis Sh).inverseImage (scalarCone (t ^ m))) :
    ∃ u : completedCh K ⋙ scalarCone (t ^ m) ⟶ levelSh K m, ∀ R, QuasiIso (u.app R) := by
  refine ⟨{ app := fun R ↦ mappingCone.descShortComplex (ShortComplex.mk _ _ (ann K m R))
            naturality := ?_ }, fun R ↦ cone_projection m _ (ann K m R) hR (isIso_reductionMap K m R)⟩
  intro R T f
  let α : ShortComplex.mk _ _ (ann K m R) ⟶ ShortComplex.mk _ _ (ann K m T) :=
    { τ₁ := (completedCh K).map f
      τ₂ := (completedCh K).map f
      τ₃ := (levelSh K m).map f
      comm₁₂ := by
        dsimp only [ShortComplex.mk]
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := proj_nat K m f }
  exact mappingCone.descShortComplex_naturality α

end
end Masullo.ADI.Globalization.SpecialFibre
