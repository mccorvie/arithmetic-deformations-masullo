module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Nakayama
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.AlgebraicGeometry.Group.Affine
import Masullo.PartI.Chapter3.EtaleDescent.Global.BarAffine
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.AlgCat.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-! Proofs for Complete Theorem III.4.2.4.2, pp. 322–323. The principal-completion
criterion, filtered affine colimits, and multiplicative extension by the
cosimplicial bar construction of Part I. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamGlobal

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Scholze
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

/-- Localized spans with invertible components give the compatible family of isomorphisms. -/
theorem comparison_of_span {J D : Type*} [Category* J] [Category* D]
    {B T C A : J ⥤ D} (a : B ⟶ T) (k : T ⟶ C) (b : B ⟶ A)
    (ha : ∀ X, IsIso (a.app X)) (hk : ∀ X, IsIso (k.app X)) (hb : ∀ X, IsIso (b.app X)) :
    ∃ e : ∀ P, C.obj P ≅ A.obj P,
      (∀ P, a.app P ≫ k.app P ≫ (e P).hom = b.app P) ∧
        ∀ {P Q} (f : P ⟶ Q), C.map f ≫ (e Q).hom = (e P).hom ≫ A.map f := by
  have := NatIso.isIso_of_isIso_app a
  have := NatIso.isIso_of_isIso_app k
  have := NatIso.isIso_of_isIso_app b
  let e := (asIso (a ≫ k)).symm ≪≫ asIso b
  refine ⟨fun P ↦ e.app P, fun P ↦ ?_, fun {_ _} f ↦ e.hom.naturality f⟩
  have h : (a ≫ k) ≫ e.hom = b := IsIso.hom_inv_id_assoc _ _
  simpa only [NatTrans.comp_app, Category.assoc, Iso.app_hom] using NatTrans.congr_app h P

/-- Exact universe lift followed by localization inverts quasi-isomorphisms. -/
theorem isIso_lift_Q {R : Type} [CommRing R] {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso f) :
    IsIso (((moduleCatLift R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (HomologicalComplex.quasiIso_map_of_preservesHomology f (moduleCatLift R))

section AlgebraComparison
variable {S : Type} [CommRing S]

/-- Weak equivalences of the multiplicative models follow from normalized quasi-isomorphisms. -/
theorem algebra_weak_of_normalized {X Y : SimplexCategory ⥤ CommAlgCat.{0} S}
    (f : X ⟶ Y) (hf : QuasiIso ((RelativeAlgebra.cochains S).map f)) :
    RelativeAlgebra.weakEquivalences S ((RelativeAlgebra.functor S).map f) := by
  let k := RelativeAlgebra.κ S
  let D := RelativeAlgebra.functor S ⋙ ChainAlgebra.evaluation (CommRingCat.of S)
  let C := RelativeAlgebra.cochains S ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} S)
  have hn : QuasiIso (C.map f) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hf
  refine quasiIso_of_comp_right (D.map f) (k.app Y)
    (hφ := RelativeAlgebra.quasiIso_κ_app S Y) (hφφ' := ?_)
  have h : D.map f ≫ k.app Y = k.app X ≫ C.map f := k.naturality f
  rw [h]
  exact quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_κ_app S X) (hφ' := hn)

end AlgebraComparison
section Mixed

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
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

private structure CommonReduction (t : B) (P K : C₀) where
  Q : C₀
  p : P ⟶ Q
  k : K ⟶ Q
  wp : (t • 𝟙 P) ≫ p = 0
  wk : (t • 𝟙 K) ≫ k = 0
  hp : (ShortComplex.mk _ _ wp).ShortExact
  hk : (ShortComplex.mk _ _ wk).ShortExact

private theorem scalar_square (t : B) {P P' : C₀} (f : P ⟶ P') :
    f ≫ (t • 𝟙 P') = (t • 𝟙 P) ≫ f := by
  rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private theorem quasiIso_common (t : B) {P P' K K' : C₀} (f : P ⟶ P') (g : K ⟶ K')
    (a : CommonReduction t P K) (b : CommonReduction t P' K') (r : a.Q ⟶ b.Q)
    (hf : QuasiIso f) (hp : f ≫ b.p = a.p ≫ r) (hk : g ≫ b.k = a.k ≫ r)
    (hc : ∀ n, IsAdicComplete (Ideal.span {t}) (K.X n))
    (hc' : ∀ n, IsAdicComplete (Ideal.span {t}) (K'.X n)) :
    QuasiIso g := by
  let u : ShortComplex.mk _ _ a.wp ⟶ ShortComplex.mk _ _ b.wp :=
    ⟨f, f, r, scalar_square t f, hp⟩
  have hr : QuasiIso r := HomologicalComplex.HomologySequence.quasiIso_τ₃ u a.hp b.hp hf hf
  let v : ShortComplex.mk _ _ a.wk ⟶ ShortComplex.mk _ _ b.wk :=
    ⟨g, g, r, scalar_square t g, hk⟩
  exact Projectivity.quasiIso_of_parameter t a.hk b.hk v (𝟙 K) (𝟙 K')
    inferInstance inferInstance (Category.id_comp _) (Category.id_comp _)
    (complete_of_terms _ _ hc) (complete_of_terms _ _ hc') hr


section Recognition
open scoped Pointwise
variable {t : B}

/-- A linear map identified with the principal adic completion unit. -/
@[expose] def Completes {X Y : ModuleCat.{0} B} (t : B) (f : X ⟶ Y) : Prop :=
  ∃ e : AdicCompletion (Ideal.span {t}) X ≃ₗ[B] Y,
    ∀ x, e (AdicCompletion.of (Ideal.span {t}) X x) = f x

private theorem complete_quotient {X Y Z : ModuleCat.{0} B} {f : X ⟶ Y}
    (hf : Completes t f) (p : Y ⟶ Z) (hp : Function.Exact (fun y : Y ↦ t • y) p)
    (hs : Function.Surjective p) :
    Function.Exact (fun x : X ↦ t • x) (f ≫ p) ∧ Function.Surjective (f ≫ p) := by
  obtain ⟨e, he⟩ := hf
  let I := Ideal.span {t}
  have hv (y : AdicCompletion I X) : AdicCompletion.eval I X 1 y = 0 ↔
      ∃ z : AdicCompletion I X, t • z = y := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton _), pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, hz⟩⟩
  constructor
  · intro x
    refine (hp (f x)).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hz : AdicCompletion.eval I X 1 (AdicCompletion.of I X x) = 0 :=
        (hv _).mpr ⟨e.symm y, e.injective (by rw [map_smul, LinearEquiv.apply_symm_apply, he]; exact hy)⟩
      have hx : x ∈ I ^ 1 • (⊤ : Submodule B X) := (Submodule.Quotient.mk_eq_zero _).mp hz
      rw [pow_one, Submodule.ideal_span_singleton_smul] at hx
      obtain ⟨z, _, hz⟩ := hx
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨f z, (map_smul f.hom _ _).symm⟩
  · intro z
    obtain ⟨y, rfl⟩ := hs z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I X 1 (e.symm y))
    have hm : AdicCompletion.eval I X 1 (AdicCompletion.of I X x - e.symm y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hx
    obtain ⟨w, hw⟩ := (hv _).mp hm
    refine ⟨x, sub_eq_zero.mp ?_⟩
    have hw' : t • e w = f x - y := by
      rw [← map_smul, hw, map_sub, he, LinearEquiv.apply_symm_apply]
    exact (map_sub p.hom _ _).symm.trans ((hp _).mpr ⟨e w, hw'⟩)

private theorem complete_reduction {P K : C₀} (u : P ⟶ K)
    (hu : ∀ n, Completes t (u.f n)) (hr : ∀ n, IsSMulRegular (P.X n) t) :
    ∃ a : CommonReduction t P K, a.p = u ≫ a.k ∧
      ∀ n, IsAdicComplete (Ideal.span {t}) (K.X n) := by
  let p := cokernel.π (t • 𝟙 K)
  have w : (t • 𝟙 K) ≫ p = 0 := cokernel.condition _
  have w' : (t • 𝟙 P) ≫ u ≫ p = 0 := by
    rw [← Category.assoc, ← scalar_square, Category.assoc, w, comp_zero]
  have hk : (ShortComplex.mk _ _ w).ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (t • 𝟙 K)) (HomologicalComplex.mono_of_mono_f _ ?_)
      (inferInstanceAs (Epi p))
    intro n
    obtain ⟨e, _⟩ := hu n
    have reg : IsSMulRegular (K.X n) t :=
      IsSMulRegular.of_injective e.symm e.symm.injective (hr n).adicCompletion
    exact (ModuleCat.mono_iff_injective _).mpr reg
  have hp : (ShortComplex.mk _ _ w').ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hk n
    have h₁ : Function.Exact (fun y : K.X n ↦ t • y) (p.f n) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact
    have h₂ : Function.Surjective (p.f n) := (ModuleCat.epi_iff_surjective _).mp h.epi_g
    obtain ⟨h₃,h₄⟩ := complete_quotient (hu n) (p.f n) h₁ h₂
    exact ModuleCat.shortComplex_shortExact _ h₃ (hr n) h₄
  refine ⟨⟨_, _, _, w', w, hp, hk⟩, rfl, fun n ↦ ?_⟩
  obtain ⟨e, _⟩ := hu n
  have : IsAdicComplete (Ideal.span {t}) (AdicCompletion (Ideal.span {t}) (P.X n)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  exact IsAdicComplete.of_linearEquiv e

/-- A quasi-isomorphism between termwise scalar-regular complexes induces one between
their termwise completed complexes in a commuting square. -/
theorem quasiIso_complete_square {P P' K K' : C₀} (f : P ⟶ P') (g : K ⟶ K')
    (u : P ⟶ K) (v : P' ⟶ K') (hs : f ≫ v = u ≫ g) (hf : QuasiIso f)
    (hu : ∀ n, Completes t (u.f n)) (hv : ∀ n, Completes t (v.f n))
    (hr : ∀ n, IsSMulRegular (P.X n) t) (hr' : ∀ n, IsSMulRegular (P'.X n) t) :
    QuasiIso g := by
  obtain ⟨a, ha, hc⟩ := complete_reduction u hu hr
  obtain ⟨b, hb, hd⟩ := complete_reduction v hv hr'
  have hw : (t • 𝟙 K) ≫ g ≫ b.k = 0 := by
    rw [← Category.assoc, ← scalar_square, Category.assoc, b.wk, comp_zero]
  let c := CokernelCofork.ofπ _ hw
  let r := a.hk.gIsCokernel.desc c
  have hg : g ≫ b.k = a.k ≫ r :=
    (a.hk.gIsCokernel.fac c WalkingParallelPair.one).symm
  refine quasiIso_common t f g a b r hf ?_ hg hc hd
  rw [ha, hb, ← Category.assoc, hs, Category.assoc, hg, Category.assoc]

end Recognition
end Mixed
section CosimplicialAlgebra

variable (B : Type) [CommRing B]

/-- Alternating cochains on a cosimplicial commutative algebra. -/
@[expose] def alt :
    (SimplexCategory ⥤ CommAlgCat.{0} B) ⥤ CochainComplex (ModuleCat.{0} B) ℕ :=
  RelativeAlgebra.modules B ⋙ alternatingCofaceMapComplex (ModuleCat.{0} B)

/-- The alternating complex comparison implies the normalized comparison. -/
theorem normalized_of_alternating {X Y : SimplexCategory ⥤ CommAlgCat.{0} B}
    (f : X ⟶ Y) (hf : QuasiIso ((alt B).map f)) :
    QuasiIso ((RelativeAlgebra.cochains B).map f) := by
  let k := Functor.whiskerLeft (RelativeAlgebra.modules B) (RelativeTotal.projection B)
  let C := RelativeAlgebra.cochains B
  have hx : QuasiIso (k.app X) := RelativeTotal.projection_quasiIso _
  have hy : QuasiIso (k.app Y) := RelativeTotal.projection_quasiIso _
  have h : (alt B).map f ≫ k.app Y = k.app X ≫ C.map f := k.naturality f
  refine (quasiIso_iff_comp_left (k.app X) (C.map f)).mp ?_
  rw [← h]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := hy)

section Filtered
variable {J : Type} [SmallCategory J] [IsFiltered J]

private theorem underlying_preserves :
    PreservesColimitsOfShape J (RelativeAlgebra.underlying B) := by
  let U := RelativeAlgebra.underlying B
  have h : U ⋙ forget (ModuleCat B) = forget (CommAlgCat B) := by
    dsimp only [U, RelativeAlgebra.underlying]
    rw [Functor.assoc, HasForget₂.forget_comp, HasForget₂.forget_comp]
  have : PreservesColimitsOfShape J (U ⋙ forget (ModuleCat B)) :=
    h.symm ▸ (inferInstance : PreservesColimitsOfShape J (forget (CommAlgCat B)))
  exact preservesColimitsOfShape_of_reflects_of_preserves U (forget (ModuleCat B))

private theorem alt_preserves : PreservesColimitsOfShape J (alt B) := by
  have := underlying_preserves (J := J) B
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  let L := (evaluation SimplexCategory (CommAlgCat.{0} B)).obj ⦋n⦌ ⋙ RelativeAlgebra.underlying B
  let e : alt B ⋙ HomologicalComplex.eval (ModuleCat.{0} B) (.up ℕ) n ≅ L :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
  exact preservesColimitsOfShape_of_natIso e.symm

/-- In a filtered diagram whose alternating-cochain transitions are quasi-isomorphisms,
the map from each stage to the cosimplicial colimit is a normalized quasi-isomorphism. -/
theorem normalized_colimit_ι (X : J ⥤ SimplexCategory ⥤ CommAlgCat.{0} B)
    (hX : ∀ ⦃i j : J⦄ (f : i ⟶ j), QuasiIso ((alt B).map (X.map f))) (j : J) :
    QuasiIso ((RelativeAlgebra.cochains B).map (colimit.ι X j)) := by
  apply normalized_of_alternating
  refine (quasiIso_iff _).mpr fun n ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (.up ℕ) n
  have hT : PreservesColimitsOfShape J T := inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have he : ((X ⋙ alt B) ⋙ T).IsEventuallyConstantFrom j := fun _ u ↦
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hX u) n)
  have := alt_preserves (J := J) B
  exact he.isIso_ι_of_isColimit
    (isColimitOfPreserves T (isColimitOfPreserves (alt B) (colimit.isColimit X)))

end Filtered
end CosimplicialAlgebra

section SmallSmooth
variable (H : Type) [Field H] [NumberField H]

/-- Smooth affine B-algebras have a small model, since they are finitely generated. -/
theorem smallSmoothB : EssentiallySmall.{0} (smoothBAlgebras H).FullSubcategory := by
  let T : (smoothBAlgebras H).FullSubcategory ⥤ FGAlgCat.{0} (𝓞 H) :=
    ObjectProperty.lift _ (smoothBAlgebras H).ι (fun A ↦ by
      let _ : Algebra.Smooth (𝓞 H) A.obj := A.property
      exact (inferInstance : Algebra.FiniteType (𝓞 H) A.obj))
  have : T.Full := by dsimp only [T]; infer_instance
  have : T.Faithful := by dsimp only [T]; infer_instance
  exact essentiallySmall_of_fully_faithful T

/-- The existing spectrum functor over B is fully faithful. -/
def specBFullyFaithful : (specBFunctor H).FullyFaithful := by
  let L : (smoothBAlgebras H).FullSubcategoryᵒᵖ ⥤ Over (specB H) :=
    (smoothBAlgebras H).ι.op ⋙ algSpec (CommRingCat.of (𝓞 H))
  let h (X : (smoothBAlgebras H).FullSubcategoryᵒᵖ) : (specBFunctor H).obj X = L.obj X :=
    specBFunctor_obj H X
  let e : specBFunctor H ≅ L := NatIso.ofComponents (fun X ↦ eqToIso (h X)) (fun {X Y} f ↦ by
    apply Over.OverMorphism.ext
    simp only [eqToIso.hom, Over.comp_left, Over.eqToHom_left]
    have w := specBFunctor_map_left H f
    change _ = eqToHom (congrArg Comma.left (h X)) ≫
      Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op
    exact (Iso.inv_comp_eq (eqToIso (congrArg Comma.left (h X)))).mp w)
  exact (((smoothBAlgebras H).fullyFaithfulι.op).comp
    (algSpec.fullyFaithful (R := CommRingCat.of (𝓞 H)))).ofIso e.symm

end SmallSmooth

section ExtendBar

open Masullo.ADII.Descent.AffineBar

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
variable {B : Type} [CommRing B] (U : C ⥤ D) (A : Cᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} B)

private def smallEquiv : SmallModel.{0} C ≌ C := (equivSmallModel C).symm

/-- The global cosimplicial algebra obtained by the diagonal bar on a small
model of the affine charts. -/
def globalDiagram : Dᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} B :=
  diagonal ((smallEquiv (C := C)).functor ⋙ U) ((smallEquiv (C := C)).functor.op ⋙ A)

/-- Natural augmentation of the affine algebra to the restriction of the global bar. -/
def globalAugmentation [U.Full] [U.Faithful] : A ⟶ U.op ⋙ globalDiagram U A := by
  let e := smallEquiv (C := C)
  have : e.functor.Full := e.fullyFaithfulFunctor.full
  have : e.functor.Faithful := e.fullyFaithfulFunctor.faithful
  exact (Functor.isoWhiskerRight e.op.counitIso.symm A).hom ≫
    Functor.whiskerLeft e.op.inverse
      (diagonalAugmentation (e.functor ⋙ U) (e.functor.op ⋙ A)) ≫
    (Functor.isoWhiskerRight e.op.counitIso (U.op ⋙ globalDiagram U A)).hom

/-- On a realized affine, the extra codegeneracy of the bar gives the
quasi-isomorphism of the normalized cochains. -/
theorem globalAugmentation_quasiIso [U.Full] [U.Faithful] (X : Cᵒᵖ) :
    QuasiIso ((RelativeAlgebra.cochains B).map ((globalAugmentation U A).app X)) := by
  let e := smallEquiv (C := C)
  have : e.functor.Full := e.fullyFaithfulFunctor.full
  have : e.functor.Faithful := e.fullyFaithfulFunctor.faithful
  let V := e.functor ⋙ U
  let F := e.functor.op ⋙ A
  have : V.Full := inferInstanceAs (e.functor ⋙ U).Full
  have : V.Faithful := inferInstanceAs (e.functor ⋙ U).Faithful
  let i := e.op.inverse.obj X
  have h : QuasiIso ((alt B).map ((diagonalAugmentation V F).app i)) :=
    quasiIso_diagonalAugmentation V F i (RelativeAlgebra.underlying B)
  apply normalized_of_alternating
  let a := A.map (e.op.counitIso.inv.app X)
  let f := (diagonalAugmentation V F).app i
  let b : (V.op ⋙ diagonal V F).obj i ⟶ (U.op ⋙ globalDiagram U A).obj X :=
    (U.op ⋙ globalDiagram U A).map (e.op.counitIso.hom.app X)
  have : IsIso a := inferInstanceAs (IsIso (A.map (e.op.counitIso.inv.app X)))
  have : IsIso b := inferInstanceAs
    (IsIso ((U.op ⋙ globalDiagram U A).map (e.op.counitIso.hom.app X)))
  have hc : (alt B).map ((globalAugmentation U A).app X) =
      (alt B).map a ≫ (alt B).map f ≫ (alt B).map b :=
    (Functor.map_comp (alt B) a (f ≫ b)).trans
      (congrArg ((alt B).map a ≫ ·) (Functor.map_comp (alt B) f b))
  rw [hc]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := h))

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The global cosimplicial
algebra is a diagonal whose rows are products of values on affine charts. -/
theorem globalDiagram_obj (X : Dᵒᵖ) :
    ∃ Y : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} B,
      (∀ a, ∃ (I : Type) (k : I → Cᵒᵖ), Y.obj a = ∏ᶜ fun i ↦ A.obj (k i)) ∧
      (globalDiagram U A).obj X = Functor.diag _ ⋙ Functor.uncurry.obj Y :=
  let e := (smallEquiv (C := C)).functor
  ⟨(bar (e ⋙ U) (e.op ⋙ A)).obj X, fun a ↦ ⟨Index (e ⋙ U) X.unop a,
    fun i ↦ op (e.obj (i.chain.obj 0)), rfl⟩, rfl⟩

end ExtendBar

end Masullo.ADIII.DeformedDeRhamGlobal
