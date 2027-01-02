module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import StacksFrontier.Homology.KFlat.Flat
import StacksFrontier.Homology.DerivedComplete.AdicDerivedCompletionKoszul
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.Homology.KFlat.Resolution
import StacksFrontier.Homology.KFlat.ScalarBaseChange
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
import StacksFrontier.Homology.Injectives.KInjective.Enlargement
import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Stability

/-! Complete II.3.8.2.5, p. 208. A criterion for the transpose of a semilinear
map of complexes to become invertible after derived completion along a regular
element r. It is enough that the reduction modulo r of the source is K-flat and
that the map of ordinary reductions is a quasi-isomorphism. There is no bound
on the complexes, and no flatness of the map of rings. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.DerivedCriterion

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Additive

variable {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B)

theorem extend_additive : (ModuleCat.extendScalars.{u, u, u + 1} σ).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ).left_adjoint_additive

end Additive

attribute [local instance] extend_additive

/-- Termwise extension of scalars. -/
abbrev bc {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B) :
    CochainComplex (ModuleCat.{u + 1} A) ℤ ⥤ CochainComplex (ModuleCat.{u + 1} B) ℤ :=
  (ModuleCat.extendScalars.{u, u, u + 1} σ).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Termwise restriction of scalars. -/
abbrev rc {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B) :
    CochainComplex (ModuleCat.{u + 1} B) ℤ ⥤ CochainComplex (ModuleCat.{u + 1} A) ℤ :=
  (ModuleCat.restrictScalars.{u + 1} σ).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The transpose of a semilinear map of complexes. -/
abbrev transpose {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B)
    {X : CochainComplex (ModuleCat.{u + 1} A) ℤ} {Y : CochainComplex (ModuleCat.{u + 1} B) ℤ}
    (c : X ⟶ (rc σ).obj Y) : (bc σ).obj X ⟶ Y :=
  (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ).mapHomologicalComplex
    (ComplexShape.up ℤ)).homEquiv X Y).symm c

section Regular

variable {B : Type u} [CommRing B] (r : B)

local notation "π" => Ideal.Quotient.mk (Ideal.span (singleton r : Set B))

/-- The kernel of ordinary reduction modulo r. -/
theorem unit_eq_zero (M : ModuleCat.{u + 1} B) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} π).unit.app M).hom x = 0 ↔
      ∃ y, r • y = x := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (Ideal.span (singleton r : Set B))
  have h : e (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} π).unit.app M).hom x) =
      Submodule.Quotient.mk x :=
    (TensorProduct.quotTensorEquivQuotSMul_mk_tmul _ 1 x).trans (by rw [one_smul])
  refine (e.map_eq_zero_iff (x := _)).symm.trans ?_
  rw [h, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- Ordinary reduction modulo r is surjective. -/
theorem unit_surjective (M : ModuleCat.{u + 1} B) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} π).unit.app M).hom := by
  intro z
  let e := TensorProduct.quotTensorEquivQuotSMul M (Ideal.span (singleton r : Set B))
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e z)
  refine ⟨x, e.injective (Eq.trans ?_ hx)⟩
  exact (TensorProduct.quotTensorEquivQuotSMul_mk_tmul _ 1 x).trans (by rw [one_smul])

/-- Multiplication by r and reduction modulo r. -/
private def seq (C : CochainComplex (ModuleCat.{u + 1} B) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{u + 1} B) ℤ) :=
  ShortComplex.mk (r • 𝟙 C) (((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} π).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app C) (by
      ext i x
      exact (unit_eq_zero r (C.X i) (r • x)).mpr ⟨x, rfl⟩)

private theorem seq_exact (C : CochainComplex (ModuleCat.{u + 1} B) ℤ)
    (hC : ∀ i, IsSMulRegular (C.X i) r) : (seq r C).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ModuleCat.shortComplex_shortExact _ (fun x => ?_) (hC i) (unit_surjective r (C.X i))
  exact unit_eq_zero r (C.X i) x

private theorem quasiIso_smul (C : CochainComplex (ModuleCat.{u + 1} B) ℤ)
    (hC : ∀ i, IsSMulRegular (C.X i) r) (h : ((bc π).obj C).Acyclic) : QuasiIso (r • 𝟙 C) := by
  refine Stacks.Injectives.quasiIso_of_shortExact_of_acyclic_X₃ (seq_exact r C hC) ?_
  exact (CochainComplex.KFlat.ScalarBaseChange.acyclic_restrictScalars_iff.{u, u, u + 1} π _).mpr h

private theorem acyclic_reduction (C : CochainComplex (ModuleCat.{u + 1} B) ℤ)
    (hC : ∀ i, IsSMulRegular (C.X i) r) (h : C.Acyclic) : ((bc π).obj C).Acyclic := by
  refine (CochainComplex.KFlat.ScalarBaseChange.acyclic_restrictScalars_iff.{u, u, u + 1} π _).mp ?_
  exact (seq_exact r C hC).acyclic_X₃ (Stacks.Injectives.quasiIso_of_acyclics _ h h _)

private theorem cone_regular {X Y : CochainComplex (ModuleCat.{u + 1} B) ℤ} (g : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) r) (hY : ∀ i, IsSMulRegular (Y.X i) r) (i : ℤ) :
    IsSMulRegular ((CochainComplex.mappingCone g).X i) r := by
  intro x y h
  have hf : ((CochainComplex.mappingCone.fst g).1.v i (i + 1) rfl).hom x =
      ((CochainComplex.mappingCone.fst g).1.v i (i + 1) rfl).hom y :=
    hX _ (by simpa only [map_smul] using
      congrArg ((CochainComplex.mappingCone.fst g).1.v i (i + 1) rfl).hom h)
  have hs : ((CochainComplex.mappingCone.snd g).v i i (add_zero i)).hom x =
      ((CochainComplex.mappingCone.snd g).v i i (add_zero i)).hom y :=
    hY _ (by simpa only [map_smul] using
      congrArg ((CochainComplex.mappingCone.snd g).v i i (add_zero i)).hom h)
  have hi (z) := ConcreteCategory.congr_hom (CochainComplex.mappingCone.id_X g i (i + 1) rfl) z
  refine (hi x).symm.trans (Eq.trans ?_ (hi y))
  exact congrArg₂ (fun a b => ((CochainComplex.mappingCone.inl g).v (i + 1) i (by lia)).hom a +
    ((CochainComplex.mappingCone.inr g).f i).hom b) hf hs

/-- Reduction modulo a regular element preserves quasi-isomorphisms. -/
theorem quasiIso_reduction {X Y : CochainComplex (ModuleCat.{u + 1} B) ℤ} (g : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) r) (hY : ∀ i, IsSMulRegular (Y.X i) r) (h : QuasiIso g) :
    QuasiIso ((bc π).map g) := by
  rw [CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone] at h ⊢
  exact (acyclic_reduction r _ (cone_regular r g hX hY) h).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso g _)

/-- A map which is a quasi-isomorphism modulo r is orthogonal to the objects
which are derived complete at r. -/
theorem bijective_of_reduction {X Y : CochainComplex (ModuleCat.{u + 1} B) ℤ} (g : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) r) (hY : ∀ i, IsSMulRegular (Y.X i) r)
    (h : QuasiIso ((bc π).map g)) {Z : DerivedCategory (ModuleCat.{u + 1} B)}
    (hZ : IsDerivedCompleteAt Z r) :
    Function.Bijective (fun k : DerivedCategory.Q.obj Y ⟶ Z => DerivedCategory.Q.map g ≫ k) := by
  let C := CochainComplex.mappingCone g
  have hT := DerivedCategory.mappingCone_triangle_distinguished g
  have hC : QuasiIso (r • 𝟙 C) := by
    refine quasiIso_smul r C (cone_regular r g hX hY) ?_
    rw [CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone] at h
    exact h.of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso g _).symm
  have hr : IsIso (r • 𝟙 (DerivedCategory.Q.obj C)) := by
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hC
    rwa [Functor.map_smul, CategoryTheory.Functor.map_id] at this
  have hz (n : ℤ) (k : (DerivedCategory.Q.obj C)⟦n⟧ ⟶ Z) : k = 0 := by
    have : IsIso (r • 𝟙 ((DerivedCategory.Q.obj C)⟦n⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u + 1} B)) n).map_id, ← Functor.map_smul]
      infer_instance
    exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hZ
      ⟨fun _ _ t => (cancel_epi _).mp t,
        fun g => ⟨inv (r • 𝟙 ((DerivedCategory.Q.obj C)⟦n⟧)) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ k
  constructor
  · intro k k' hk
    apply sub_eq_zero.mp
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ hT (k - k')
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr hk))
    have ht' := hz 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ t)
    have hzero : t = 0 := (cancel_epi _).mp (ht'.trans comp_zero.symm)
    rw [ht, hzero, comp_zero]
  · intro k
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) k (hz (-1) _)
    exact ⟨t, ht.symm⟩

end Regular

/-- The derived completion along a family generating the ideal of r inverts
every map orthogonal to the objects complete at r. -/
theorem completion_isIso {B : Type u} [CommRing B] {n : ℕ} (a : Fin n → B) (r : B)
    (ha : Ideal.span (Set.range a) = Ideal.span {r})
    {X Y : DerivedCategory (ModuleCat.{u + 1} B)} (f : X ⟶ Y)
    (hf : ∀ Z : DerivedCategory (ModuleCat.{u + 1} B), IsDerivedCompleteAt Z r →
      Function.Bijective (fun k : Y ⟶ Z => f ≫ k)) :
    IsIso ((KoszulCompletion.completionFunctor a).map f) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct (ULift.{u + 1} B)
  let F := KoszulCompletion.completionFunctor.{u, u + 1} a
  let η := KoszulCompletion.completionUnit.{u, u + 1} a
  have hc (Z) : IsDerivedCompleteAt (F.obj Z) r :=
    koszulPowerCompletion_complete B a T (KoszulCompletion.completionData a T) Z r
      (ha ▸ Ideal.mem_span_singleton_self r)
  have hu (W Z) := Masullo.Foundations.PrismaticSite.koszul_bijective.{u} a a rfl W Z
  obtain ⟨g, hg : f ≫ g = η.app X⟩ := (hf _ (hc X)).surjective (η.app X)
  obtain ⟨b, hb : η.app Y ≫ b = g⟩ := (hu Y X).surjective g
  have hn : η.app X ≫ F.map f = f ≫ η.app Y := (η.naturality f).symm
  refine ⟨b, (hu X X).injective ?_, (hu Y Y).injective ((hf _ (hc Y)).injective ?_)⟩
  · change η.app X ≫ F.map f ≫ b = η.app X ≫ 𝟙 _
    rw [← Category.assoc, hn, Category.assoc, hb, hg]
    exact (Category.comp_id _).symm
  · change f ≫ η.app Y ≫ b ≫ F.map f = f ≫ η.app Y ≫ 𝟙 _
    rw [← Category.assoc (η.app Y), hb, ← Category.assoc, hg, hn]
    exact congrArg (f ≫ ·) (Category.comp_id _).symm

section Reduction

variable {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B) (r : A) (s : B)

local notation "πA" => Ideal.Quotient.mk (Ideal.span (singleton r : Set A))
local notation "πB" => Ideal.Quotient.mk (Ideal.span (singleton s : Set B))

/-- The map of residue rings. -/
@[expose] def residue (hs : σ r = s) : A ⧸ Ideal.span {r} →+* B ⧸ Ideal.span {s} :=
  Ideal.quotientMap _ σ (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, hs])

theorem residue_comp (hs : σ r = s) : (residue σ r s hs).comp πA = (πB).comp σ := RingHom.ext fun _ => rfl

/-- The two orders of reduction and extension of scalars. -/
private def exchange (hs : σ r = s) :
    ModuleCat.extendScalars.{u, u, u + 1} σ ⋙ ModuleCat.extendScalars.{u, u, u + 1} πB ≅
    ModuleCat.extendScalars.{u, u, u + 1} πA ⋙
      ModuleCat.extendScalars.{u, u, u + 1} (residue σ r s hs) :=
  (ModuleCat.extendScalarsComp.{u, u + 1} σ πB).symm ≪≫
    eqToIso (congrArg (fun f => ModuleCat.extendScalars.{u, u, u + 1} f) (residue_comp σ r s hs).symm) ≪≫
    ModuleCat.extendScalarsComp.{u, u + 1} πA (residue σ r s hs)

private theorem quasiIso_congr {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (h : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let e' := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  have := e'.hom.naturality f
  rw [← quasiIso_iff_comp_right _ (e'.hom.app Y), this]
  infer_instance

/-- Extension of scalars preserves quasi-isomorphisms of K-flat complexes. -/
theorem quasiIso_extend {X Y : CochainComplex (ModuleCat.{u + 1} A) ℤ} (f : X ⟶ Y)
    (hX : CochainComplex.KFlat.{u, u + 1} X) (hY : CochainComplex.KFlat.{u, u + 1} Y) (h : QuasiIso f) :
    QuasiIso ((bc σ).map f) := by
  let D := totalDerivedExtensionScalars.{u, u, u + 1} σ
  have := D.comparison_isIso_of_kFlat X hX
  have := D.comparison_isIso_of_kFlat Y hY
  have : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have hn := D.comparison.naturality f
  have : IsIso (D.comparison.app X ≫ (DerivedCategory.Q.map ((bc σ).map f))) := by
    have : IsIso (D.functor.map (DerivedCategory.Q.map f) ≫ D.comparison.app Y) := inferInstance
    exact hn ▸ this
  exact IsIso.of_isIso_comp_left (D.comparison.app X) _

private theorem extend_regular (hB : s ∈ nonZeroDivisors B) (M : ModuleCat.{u + 1} A)
    [Module.Flat A M] : IsSMulRegular ((ModuleCat.extendScalars.{u, u, u + 1} σ).obj M) s := by
  let := σ.toAlgebra
  have : Module.Flat B ((ModuleCat.extendScalars.{u, u, u + 1} σ).obj M) :=
    inferInstanceAs (Module.Flat B (B ⊗[A] M))
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors hB

/-- The transpose of the localization of a semilinear map of complexes. -/
abbrev derivedTranspose {X : CochainComplex (ModuleCat.{u + 1} A) ℤ}
    {Y : CochainComplex (ModuleCat.{u + 1} B) ℤ} (c : X ⟶ (rc σ).obj Y) :
    (totalDerivedExtensionScalars.{u, u, u + 1} σ).functor.obj (DerivedCategory.Q.obj X) ⟶
      DerivedCategory.Q.obj Y :=
  ((totalDerivedExtensionScalars.{u, u, u + 1} σ).adjunction.homEquiv _ _).symm
    (DerivedCategory.Q.map c ≫
      (ModuleCat.restrictScalars.{u + 1} σ).mapDerivedCategoryFactors.inv.app Y)

private theorem transpose_resolution {F X : CochainComplex (ModuleCat.{u + 1} A) ℤ}
    {Y : CochainComplex (ModuleCat.{u + 1} B) ℤ} (φ : F ⟶ X) (c : X ⟶ (rc σ).obj Y) :
    (totalDerivedExtensionScalars.{u, u, u + 1} σ).functor.map (DerivedCategory.Q.map φ) ≫
        derivedTranspose σ c =
      (totalDerivedExtensionScalars.{u, u, u + 1} σ).comparison.app F ≫
        DerivedCategory.Q.map ((bc σ).map φ ≫ transpose σ c) := by
  let D := totalDerivedExtensionScalars.{u, u, u + 1} σ
  let e := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} σ).mapHomologicalComplex
    (ComplexShape.up ℤ)
  rw [← Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_eq]
  refine Eq.trans ?_
    (@CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_homEquiv_Q_map.{u, u, u + 1}
      A B _ _ σ _ _ D.functor D.comparison D.isLeftDerived F Y ((bc σ).map φ ≫ transpose σ c)).symm
  have h : e.homEquiv F Y ((bc σ).map φ ≫ transpose σ c) = φ ≫ c := by
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  rw [h, ← Category.assoc, ← Functor.map_comp]

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The transpose of a semilinear
map of complexes is orthogonal to the objects complete at s, provided that the
ordinary reduction of the source is K-flat and the map of ordinary reductions is
a quasi-isomorphism. -/
theorem bijective_transpose (hs : σ r = s) (hA : r ∈ nonZeroDivisors A) (hB : s ∈ nonZeroDivisors B)
    {X : CochainComplex (ModuleCat.{u + 1} A) ℤ} {Y : CochainComplex (ModuleCat.{u + 1} B) ℤ}
    (c : X ⟶ (rc σ).obj Y) (hX : ∀ i, IsSMulRegular (X.X i) r)
    (hY : ∀ i, IsSMulRegular (Y.X i) s) (hk : CochainComplex.KFlat.{u, u + 1} ((bc πA).obj X))
    (hq : QuasiIso ((bc πB).map (transpose σ c)))
    {Z : DerivedCategory (ModuleCat.{u + 1} B)} (hZ : IsDerivedCompleteAt Z s) :
    Function.Bijective (fun k : DerivedCategory.Q.obj Y ⟶ Z => derivedTranspose σ c ≫ k) := by
  obtain ⟨F, φ, hF, hFf, hφ, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u + 1} X
  let D := totalDerivedExtensionScalars.{u, u, u + 1} σ
  have h₀ : QuasiIso ((bc πA).map φ) :=
    quasiIso_reduction r φ (fun i => Module.Flat.isSMulRegular_of_nonZeroDivisors hA) hX hφ
  have h₁ : QuasiIso ((bc (residue σ r s hs)).map ((bc πA).map φ)) :=
    quasiIso_extend _ _ (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u + 1} πA F hF)
      hk h₀
  have h₂ : QuasiIso ((bc πB).map ((bc σ).map φ)) := quasiIso_congr (exchange σ r s hs) φ h₁
  have h₃ : QuasiIso ((bc πB).map ((bc σ).map φ ≫ transpose σ c)) := by
    rw [Functor.map_comp]
    infer_instance
  have h := bijective_of_reduction s _ (fun i => extend_regular σ s hB (F.X i)) hY h₃ hZ
  have hcF := D.comparison_isIso_of_kFlat F hF
  let e := @asIso _ _ _ _ _ hcF
  have : IsIso (DerivedCategory.Q.map φ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hφ
  have ht := transpose_resolution σ φ c
  have hi : IsIso (D.functor.map (DerivedCategory.Q.map φ)) := inferInstance
  have hc (k : DerivedCategory.Q.obj Y ⟶ Z) :
      D.functor.map (DerivedCategory.Q.map φ) ≫ derivedTranspose σ c ≫ k =
        D.comparison.app F ≫ DerivedCategory.Q.map ((bc σ).map φ ≫ transpose σ c) ≫ k := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) ht).trans (Category.assoc _ _ _))
  constructor
  · intro k k' hk
    apply h.injective
    apply (cancel_epi (D.comparison.app F)).mp
    exact (hc k).symm.trans ((congrArg (_ ≫ ·) hk).trans (hc k'))
  · intro k
    obtain ⟨t, ht'⟩ := h.surjective (e.inv ≫
      D.functor.map (DerivedCategory.Q.map φ) ≫ k)
    refine ⟨t, (cancel_epi (D.functor.map (DerivedCategory.Q.map φ))).mp ((hc t).trans ?_)⟩
    exact (congrArg (_ ≫ ·) ht').trans (e.hom_inv_id_assoc _)

end Reduction

end Masullo.ADIV.PrimeComparison.DerivedCriterion
