module

public import Masullo.PartII.Chapter2.Globalisation.Classical
public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalChart
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueFactor
import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion
import Masullo.PartII.Chapter3.Comparisons.UncompletedProper_Imports
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.ExtendScalars.IndependentUniverses
import StacksFrontier.RingTheory.Dualizing.Ext
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.RingTheory.AdicCompletion.QuotientBijective
import StacksFrontier.Algebra.Homology.DerivedHomologyLinear
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomBijectiveOfInjective
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Masullo.Foundations.ChartSite.FibreAcyclicity
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Filtered.Final

/-! # Reduction to affine comparisons over the residue ring

Proofs for Complete II.3.7.1.4, pp. 205–206. The scalar tests identify equivalences
modulo the successive quotients by `I` and by `p` using mapping cones. They apply both
to the filtered colimit over generators and to the derived limit over presentations.
In the latter case we use bounded below injective models, where a quasi-isomorphism
of cones is a homotopy equivalence. Derived Nakayama then detects the comparison
on the completed objects.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.EtaleRestriction.Residue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars Masullo.PartII.Chapter2 Masullo.ADIV
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
section
variable {R : Type u} [CommRing R]

-- Adapted from the private scalar test of UncompletedSiteCompletion.
private theorem scalar_iso (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hf : ∀ i, Module.Flat R (P.X i))
    (hz : let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
      IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P))) :
    IsIso (s • 𝟙 (DerivedCategory.Q.obj P)) := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} R) : V.obj L ≃ₗ[R] L ⧸ (I • (⊤ : Submodule R L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} R) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} R) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule R L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} R) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hz' : IsZero (DerivedCategory.Q.obj ((V.mapHomologicalComplex _).obj P)) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro i
    have h₁ : IsZero (T.homology i) :=
      ((DerivedCategory.homologyFunctor _ i).map_isZero hz).of_iso
        ((DerivedCategory.homologyFunctorFactors _ i).app T).symm
    let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
      (T.sc i).mapHomologyIso U
    exact (U.map_isZero h₁).of_iso (((DerivedCategory.homologyFunctorFactors _ i).app _) ≪≫ e)
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    have h₀ := hz'.of_iso (DerivedCategory.Q.mapIso (asIso ρ))
    rw [IsZero.iff_id_eq_zero] at h₀
    rw [zero_smul, ← h₀]
    infer_instance
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n x
      exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      have hreg : IsSMulRegular (P.X n) s :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    have ht := DerivedCategory.triangleOfSES_distinguished hS
    have he : IsIso (DerivedCategory.Q.map (s • 𝟙 P)) :=
      (Triangle.isZero₃_iff_isIso₁ _ ht).mp hz'
    rwa [Functor.map_smul, DerivedCategory.Q.map_id] at he

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). If `W ⊗^L R/(s)` vanishes then `s` acts invertibly on `W`. -/
private theorem invertible_of_reduction_zero (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (W : DerivedCategory (ModuleCat.{u} R))
    (hz : IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W)) : IsIso (s • 𝟙 W) := by
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage W)
  let e : DerivedCategory.Q.obj P ≅ W :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hi := D.comparison_isIso_of_kFlat P hP
  have := scalar_iso I s hs hr P hf
    (hz.of_iso (D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi).symm)
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  infer_instance

private theorem complete_cone (I : Ideal R)
    {X Y W : DerivedCategory (ModuleCat.{u} R)}
    {g : X ⟶ Y} {v : Y ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk g v w ∈ distTriang _) (hX : IsDerivedComplete I X)
    (hY : IsDerivedComplete I Y) : IsDerivedComplete I W := by
  intro a ha
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hd))
    (isDerivedComplete_shift I hX 1 a ha) (isDerivedComplete_shift I hY 1 a ha)

private theorem complete_zero_of_invertible (W : DerivedCategory (ModuleCat.{u} R)) (s : R)
    (hc : IsDerivedCompleteAt W s) (hi : IsIso (s • 𝟙 W)) : IsZero W := by
  rw [IsZero.iff_id_eq_zero]
  exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc
    ((isIso_iff_coyoneda_map_bijective _).mp hi W) _

end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) (p : Nat.Primes)

private def reductionPlus (G : AllOrders.Prism A) (p : Nat.Primes) :=
  reduceToBase G.I ⋙ derivedBaseChange (Ideal.Quotient.mk
    (Ideal.span {(p.val : A ⧸ G.I)}))

include N in
/-- A derived `(p,I)`-complete object vanishes if its derived residue vanishes. -/
private theorem nakayama (W : DerivedCategory (ModuleCat.{u} A))
    (hc : IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I) W)
    (hz : IsZero ((derivedBaseChange (Ideal.Quotient.mk (Ideal.span {(p.val : A ⧸ G.I)}))).obj
      ((derivedBaseChange (Ideal.Quotient.mk G.I)).obj W))) : IsZero W := by
  have hp : IsLeftRegular (p.val : A ⧸ G.I) := by
    have := N.flat
    have h := Module.Flat.isSMulRegular_of_isRegular (M := A ⧸ G.I)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
    intro x y hxy
    exact h (by simpa only [zsmul_eq_mul, Int.cast_natCast] using hxy)
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  have hi : IsIso ((p.val : A ⧸ G.I) • 𝟙 (D.functor.obj W)) :=
    invertible_of_reduction_zero _ _ rfl (Or.inr hp) _ hz
  have hD : IsIso (D.functor.map ((p.val : A) • 𝟙 W)) := by
    rw [Nat.cast_smul_eq_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rwa [Nat.cast_smul_eq_nsmul] at hi
  obtain ⟨C, v, w, hd⟩ := distinguished_cocone_triangle ((p.val : A) • 𝟙 W)
  have hC : IsZero (D.functor.obj C) :=
    Triangle.isZero₃_of_isIso₁ _ (D.functor.map_distinguished _ hd) hD
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, r, e⟩
    · exact ⟨0, h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, e, Or.inr r⟩
  have hsI : s ∈ G.I := hs ▸ Ideal.subset_span (Set.mem_singleton s)
  have hC' := complete_zero_of_invertible C s
    (complete_cone _ hd hc hc s ((le_sup_right : G.I ≤ Ideal.span {(p.val : A)} ⊔ G.I) hsI))
    (invertible_of_reduction_zero _ _ hs hr C hC)
  exact complete_zero_of_invertible W (p.val : A)
    (hc _ ((le_sup_left : Ideal.span {(p.val : A)} ≤ Ideal.span {(p.val : A)} ⊔ G.I)
      (Ideal.subset_span (Set.mem_singleton _))))
    ((Triangle.isZero₃_iff_isIso₁ _ hd).mp hC')

private theorem reduction_unit (M : DerivedCategory (ModuleCat.{u} A)) :
    let B := derivedBaseChange (Ideal.Quotient.mk G.I) ⋙
      derivedBaseChange (Ideal.Quotient.mk (Ideal.span {(p.val : A ⧸ G.I)}))
    IsIso (B.map ((CompletedSupplements.primeCompletionUnitO G p).app M)) := by
  intro B
  let J := Ideal.span {(p.val : A)} ⊔ G.I
  let hJ : J.FG := (Submodule.fg_span_singleton _).sup (CompletedSupplements.prismFg_I G)
  let a := Ideal.Quotient.mk G.I
  let b := Ideal.Quotient.mk (Ideal.span {(p.val : A ⧸ G.I)})
  have hk : J ≤ RingHom.ker (b.comp a) := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      exact (congrArg b (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero b)
  let c := Ideal.Quotient.lift J (b.comp a) hk
  let e : B ≅ derivedBaseChange (Ideal.Quotient.mk J) ⋙ derivedBaseChange c :=
    totalDerivedExtensionScalarsComp.{u,0} a b ≪≫
      (totalDerivedExtensionScalarsComp.{u,0} (Ideal.Quotient.mk J) c).symm
  have hu := UncompletedSiteCompletion.isIso_reduction_completionUnit hJ M
  exact (NatIso.isIso_map_iff e _).mpr ((derivedBaseChange c).map_isIso
    ((derivedBaseChange (Ideal.Quotient.mk J)).map ((completionUnit J hJ).app M)))

include N in
private theorem completion_isIso {M T : DerivedCategory.Plus (ModuleCat.{u} A)} (g : M ⟶ T)
    (hg : IsIso ((reductionPlus G p).map g)) :
    IsIso ((DerivedCategory.Plus.ι ⋙ CompletedSupplements.primeCompletionO G p).map g) := by
  let F := CompletedSupplements.primeCompletionO G p
  let η := CompletedSupplements.primeCompletionUnitO G p
  let g' := DerivedCategory.Plus.ι.map g
  let B := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor ⋙
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk
      (Ideal.span {(p.val : A ⧸ G.I)}))).functor
  have hu (X) : IsIso (B.map (η.app X)) := reduction_unit (G := G) p X
  have hn : η.app _ ≫ F.map g' = g' ≫ η.app _ := (η.naturality g').symm
  have hB : IsIso (B.map (F.map g')) := by
    apply (isIso_comp_left_iff (B.map (η.app _)) _).mp
    rw [← B.map_comp, hn, B.map_comp]
    exact IsIso.comp_isIso' hg (hu _)
  let J := Ideal.span {(p.val : A)} ⊔ G.I
  let hJ : J.FG := (Submodule.fg_span_singleton _).sup (CompletedSupplements.prismFg_I G)
  have hc := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators J hJ).val
  rw [(completionGenerators J hJ).property] at hc
  obtain ⟨W, _, _, hd⟩ := distinguished_cocone_triangle (F.map g')
  exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp (nakayama N p W
    (complete_cone J hd (hc.1 _) (hc.1 _))
    (Triangle.isZero₃_of_isIso₁ _ (B.map_distinguished _ hd) hB))

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (k : AllOrders.Choice)

private theorem of_derivedLimit [Smooth f]
    (h : IsIso ((reductionPlus G p).map ((derivedLimit A (Chart f)).map
      (DerivedCategory.Plus.Q.map (chartsToDerivedSections f N k))))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ CompletedSupplements.primeCompletionO G p).map (facToEt f N k)) := by
  apply completion_isIso N p
  have := etaleToPresentations_isIso f N k
  apply (isIso_comp_right_iff _ ((reductionPlus G p).map (etaleToPresentations f N k))).mp
  rw [← Functor.map_comp, facToEt_comp_etaleToPresentations, Functor.map_comp]
  infer_instance

end

-- Adapted from the private scalar and K-injective limit tests in UncompletedSiteAffine.
section Scalar
variable {R : Type u} [CommRing R]
section ReductionUnit

private theorem restrictScalars_map_smul {S : Type u} [CommRing S] (φ : R →+* S) (a : R)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (φ a • 𝟙 X) =
      a • 𝟙 ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj X) := by
  let e := (DerivedCategory.Q (C := ModuleCat.{u} S)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := ModuleCat.{u} S)).objPreimage X
  have h0 : ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (φ a • 𝟙 Y) = a • 𝟙 _ := by
    ext n x
    rfl
  have h1 : (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (φ a • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.naturality
      (φ a • 𝟙 Y)
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.app Y)]
    have h2 : φ a • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} R)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map e.hom),
    ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

private theorem reduction_zero_of_invertible (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (W : DerivedCategory (ModuleCat.{u} R)) (hi : IsIso (s • 𝟙 W)) :
    IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W) := by
  let q := Ideal.Quotient.mk I
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let Z := D.functor.obj W
  have he : s • 𝟙 ((ModuleCat.restrictScalars.{u} q).mapDerivedCategory.obj Z) = 0 := by
    have hq : q s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hs ▸ Ideal.subset_span (Set.mem_singleton s))
    rw [← restrictScalars_map_smul, hq, zero_smul, Functor.map_zero]
  have hz (g : W ⟶ (ModuleCat.restrictScalars.{u} q).mapDerivedCategory.obj Z) : g = 0 := by
    apply (cancel_epi (s • 𝟙 W)).mp
    rw [comp_zero, Linear.smul_comp, Category.id_comp, ← Category.comp_id g,
      ← Linear.comp_smul, he, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  exact (D.adjunction.homEquiv W Z).injective ((hz _).trans (hz _).symm)

end ReductionUnit

/-- Reduction modulo a regular or zero generator inverts a map exactly when the
generator acts invertibly on its cone. -/
private theorem principal_test (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L)
    (W : CochainComplex (ModuleCat.{u} R) ℤ) (e : W ≅ CochainComplex.mappingCone g) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I)).map (DerivedCategory.Q.map g)) ↔
      QuasiIso (s • 𝟙 W) := by
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hd := D.functor.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished g)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  constructor
  · intro h
    exact invertible_of_reduction_zero I s hs hr _
      ((Triangle.isZero₃_of_isIso₁ _ hd h).of_iso (D.functor.mapIso (DerivedCategory.Q.mapIso e)))
  · intro h
    exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp
      ((reduction_zero_of_invertible I s hs _ h).of_iso (D.functor.mapIso (DerivedCategory.Q.mapIso e.symm)))

end Scalar
section Diagram

variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]

local notation "Ev" => evaluation C (ModuleCat A)
local notation "Lm" => (lim : (C ⥤ ModuleCat A) ⥤ ModuleCat A)
local notation "Q" => (DerivedCategory.Q (C := ModuleCat A))
local notation "red" I => Q ⋙ derivedBaseChange (Ideal.Quotient.mk I)

private theorem kInjective_model (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    (injectiveModel K).obj.IsKInjective := by
  obtain ⟨n, hn⟩ := (injectiveModel K).property
  have := injectiveModel_injective K
  exact CochainComplex.isKInjective_of_injective _ n

/-- A pointwise equivalence modulo a regular or zero generator induces an equivalence
modulo that generator on limits of K-injectives. -/
private theorem principal_limit_isIso (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [K.IsKInjective] [L.IsKInjective]
    (g : K ⟶ L) (hg : ∀ c, IsIso ((red I).map ((((Ev).obj c).mapHomologicalComplex _).map g))) :
    IsIso ((red I).map (((Lm).mapHomologicalComplex _).map g)) := by
  let W := CochainComplex.mappingCone g
  have hw : W.IsKInjective := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal]
    exact ObjectProperty.ext_of_isTriangulatedClosed₃
      (HomotopyCategory.subcategoryAcyclic _).rightOrthogonal _
      (HomotopyCategory.mappingCone_triangleh_distinguished g)
      ((CochainComplex.isKInjective_iff_rightOrthogonal K).mp inferInstance)
      ((CochainComplex.isKInjective_iff_rightOrthogonal L).mp inferInstance)
  have h : QuasiIso (s • 𝟙 W) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro c
    exact (principal_test I s hs hr _ _
      (CochainComplex.mappingCone.mapHomologicalComplexIso g ((Ev).obj c))).mp (hg c)
  apply (principal_test I s hs hr _ _
    (CochainComplex.mappingCone.mapHomologicalComplexIso g Lm)).mpr
  have hq := homotopyEquivalences_le_quasiIso _ _ _
    ((Lm).homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKInjective.quasiIso_iff _).mp h))
  have he : ((Lm).mapHomologicalComplex _).map (s • 𝟙 W) =
      s • 𝟙 (((Lm).mapHomologicalComplex _).obj W) := by
    ext1 i
    apply limit.hom_ext
    intro c
    change limMap (s • 𝟙 (W.X i)) ≫ limit.π _ c = (s • 𝟙 (limit (W.X i))) ≫ limit.π _ c
    rw [limMap_π, Linear.smul_comp, Category.id_comp]
    change _ ≫ (s • 𝟙 _) = _
    rw [Linear.comp_smul, Category.comp_id]
  rw [he] at hq
  exact hq

private theorem evaluation_quasiIso (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    QuasiIso ((((Ev).obj c).mapHomologicalComplex _).map (toInjectiveModel K).hom) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mp
    ((exists_injectiveModel K).choose_spec.choose_spec : QuasiIso (toInjectiveModel K).hom) c

variable {G : AllOrders.Prism A} (N : AllOrders.Normalized G) (p : Nat.Primes)

/-- Derived extension of scalars from `A` to `(A/I)/p` in two steps. -/
@[expose] public def reduction (G : AllOrders.Prism A) (p : Nat.Primes) :=
  derivedBaseChange (Ideal.Quotient.mk G.I) ⋙
    derivedBaseChange (Ideal.Quotient.mk (Ideal.span {(p.val : A ⧸ G.I)}))

include N in
/-- Apply the principal test for `p` over `A/I`, using flatness over the integers. -/
private theorem prime_test {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L)
    (W : CochainComplex (ModuleCat.{u} A) ℤ) (e : W ≅ CochainComplex.mappingCone g) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map g)) ↔
      IsIso ((red G.I).map (p.val • 𝟙 W)) := by
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  let J := Ideal.span {(p.val : A ⧸ G.I)}
  let F := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk J)
  have hd := F.functor.map_distinguished _ (D.functor.map_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished g))
  have hp : IsLeftRegular (p.val : A ⧸ G.I) := by
    have := N.flat
    have h := Module.Flat.isSMulRegular_of_isRegular (M := A ⧸ G.I)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
    intro x y hxy
    exact h (by simpa only [zsmul_eq_mul, Int.cast_natCast] using hxy)
  have he : (red G.I).map (p.val • 𝟙 W) =
      (p.val : A ⧸ G.I) • 𝟙 (D.functor.obj (DerivedCategory.Q.obj W)) := by
    suffices D.functor.map (DerivedCategory.Q.map (p.val • 𝟙 W)) =
        (p.val : A ⧸ G.I) • 𝟙 (D.functor.obj (DerivedCategory.Q.obj W)) from this
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul,
      CategoryTheory.Functor.map_id, Nat.cast_smul_eq_nsmul]
  rw [he]
  constructor
  · intro h
    exact invertible_of_reduction_zero J _ rfl (Or.inr hp) _
      ((Triangle.isZero₃_of_isIso₁ _ hd h).of_iso
        (F.functor.mapIso (D.functor.mapIso (DerivedCategory.Q.mapIso e))))
  · intro h
    exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp
      ((reduction_zero_of_invertible J _ rfl _ h).of_iso
        (F.functor.mapIso (D.functor.mapIso (DerivedCategory.Q.mapIso e.symm))))

include N in
/-- Test a residue equivalence on a diagram using a pair of scalar cones before
evaluation, in the order `p`, then a generator of `I`. -/
public theorem evaluation_test (s : A) (hs : G.I = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s)
    {D : Type (u+1)} [Category.{u} D] {K L : CochainComplex (D ⥤ ModuleCat.{u} A) ℤ}
    (g : K ⟶ L) :
    QuasiIso (s • 𝟙 (CochainComplex.mappingCone
      ((p.val : A) • 𝟙 (CochainComplex.mappingCone g)))) ↔
      ∀ c : D, IsIso ((reduction G p).map (DerivedCategory.Q.map
        ((((evaluation D (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g))) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  apply forall_congr'
  intro c
  let E := (evaluation D (ModuleCat.{u} A)).obj c
  let T := E.mapHomologicalComplex (.up ℤ)
  let W := CochainComplex.mappingCone g
  let B := CochainComplex.mappingCone ((p.val : A) • 𝟙 W)
  have eq : T.map ((p.val : A) • 𝟙 W) = p.val • 𝟙 (T.obj W) := by
    rw [Nat.cast_smul_eq_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  let e : T.obj B ≅ CochainComplex.mappingCone (p.val • 𝟙 (T.obj W)) :=
    CochainComplex.mappingCone.mapHomologicalComplexIso _ E ≪≫ eqToIso
      (congrArg (fun t : T.obj W ⟶ T.obj W => CochainComplex.mappingCone t) eq)
  exact ((prime_test N p _ _ (CochainComplex.mappingCone.mapHomologicalComplexIso g E)).trans
    (principal_test G.I s hs hr _ _ e)).symm

include N in
private theorem limit_isIso {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    [K.IsKInjective] [L.IsKInjective] (g : K ⟶ L)
    (hg : ∀ c, IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map g)))) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map (((Lm).mapHomologicalComplex _).map g))) := by
  let W := CochainComplex.mappingCone g
  have hw : W.IsKInjective := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal]
    exact ObjectProperty.ext_of_isTriangulatedClosed₃
      (HomotopyCategory.subcategoryAcyclic _).rightOrthogonal _
      (HomotopyCategory.mappingCone_triangleh_distinguished g)
      ((CochainComplex.isKInjective_iff_rightOrthogonal K).mp inferInstance)
      ((CochainComplex.isKInjective_iff_rightOrthogonal L).mp inferInstance)
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, r, e⟩
    · exact ⟨0, h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, e, Or.inr r⟩
  have h := principal_limit_isIso G.I s hs hr (p.val • 𝟙 W) (fun c => by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact (prime_test N p _ _ (CochainComplex.mappingCone.mapHomologicalComplexIso g
      ((Ev).obj c))).mp (hg c))
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact (prime_test N p _ _ (CochainComplex.mappingCone.mapHomologicalComplexIso g Lm)).mpr h

private theorem modelMap {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : K ⟶ L)
    (l : injectiveModel K ⟶ injectiveModel L)
    (h : Homotopy (toInjectiveModel K ≫ l).hom (g ≫ toInjectiveModel L).hom) :
    (derivedLimit A C).map (DerivedCategory.Plus.Q.map g) ≫ (derivedByModel Lm L).hom =
      (derivedByModel Lm K).hom ≫ DerivedCategory.Plus.Q.map ((Lm).mapCochainComplexPlus.map l) := by
  have hq : DerivedCategory.Plus.Q.map (toInjectiveModel K) ≫ DerivedCategory.Plus.Q.map l =
      DerivedCategory.Plus.Q.map g ≫ DerivedCategory.Plus.Q.map (toInjectiveModel L) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply DerivedCategory.Plus.ι.map_injective
    exact DerivedCategory.Q_map_eq_of_homotopy _ h
  have hu := isIso_unit_injectiveModel Lm K
  have hv := isIso_unit_injectiveModel Lm L
  have hn := (Lm).rightDerivedFunctorPlusUnit.naturality l
  simp only [Functor.comp_map] at hn
  simp only [derivedByModel, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, derivedLimit]
  rw [← Category.assoc, ← Functor.map_comp, ← hq, Functor.map_comp, Category.assoc,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  symm
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

include N in
private theorem evalLift {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : K ⟶ L)
    (l : injectiveModel K ⟶ injectiveModel L)
    (h : Homotopy (toInjectiveModel K ≫ l).hom (g ≫ toInjectiveModel L).hom) (c : C)
    (hg : IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map g.hom)))) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map l.hom))) := by
  let E := ((Ev).obj c).mapHomologicalComplex (.up ℤ)
  let F := DerivedCategory.Q ⋙ reduction G p
  have hi (X : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
      IsIso (F.map (E.map (toInjectiveModel X).hom)) := by
    have hX : QuasiIso (E.map (toInjectiveModel X).hom) := evaluation_quasiIso X c
    exact (reduction G p).map_isIso (DerivedCategory.Q.map _)
  have e : F.map (E.map ((toInjectiveModel K).hom ≫ l.hom)) =
      F.map (E.map (g.hom ≫ (toInjectiveModel L).hom)) :=
    congrArg (reduction G p).map (DerivedCategory.Q_map_eq_of_homotopy _ (((Ev).obj c).mapHomotopy h))
  rw [E.map_comp, E.map_comp, F.map_comp, F.map_comp] at e
  exact (isIso_comp_left_iff (F.map (E.map (toInjectiveModel K).hom)) (F.map (E.map l.hom))).mp
    ((congrArg IsIso e).mpr (IsIso.comp_isIso' hg (hi L)))

include N in
/-- Lift a pointwise residue equivalence to injective models before taking limits. -/
private theorem derivedLimit_isIso {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)}
    (g : K ⟶ L)
    (hg : ∀ c, IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map g.hom)))) :
    IsIso ((reductionPlus G p).map ((derivedLimit A C).map (DerivedCategory.Plus.Q.map g))) := by
  have := kInjective_model K
  have := kInjective_model L
  have hq : QuasiIso (toInjectiveModel K).hom := (exists_injectiveModel K).choose_spec.choose_spec
  obtain ⟨l₀, ⟨hl⟩⟩ := ADIV.Interpolation.NearbyCycles.Descent.FixedResidue.factor
    (g ≫ toInjectiveModel L).hom (toInjectiveModel K).hom
  let l : injectiveModel K ⟶ injectiveModel L := ObjectProperty.homMk l₀
  have h := limit_isIso N p l.hom (fun c => evalLift N p g l hl c (hg c))
  apply (isIso_comp_right_iff _ ((reductionPlus G p).map (derivedByModel Lm L).hom)).mp
  let B := reductionPlus G p
  have e := (B.map_comp ((derivedLimit A C).map (DerivedCategory.Plus.Q.map g))
    (derivedByModel Lm L).hom).symm.trans
      ((congrArg B.map (modelMap g l hl)).trans (B.map_comp _ _))
  have hi : IsIso (B.map (DerivedCategory.Plus.Q.map ((Lm).mapCochainComplexPlus.map l))) := h
  exact (congrArg IsIso e).mpr (IsIso.comp_isIso' (B.map_isIso (derivedByModel Lm K).hom) hi)

end Diagram
section Filtered

variable {A : Type u} [CommRing A] {C : Type u} [SmallCategory C] [IsFiltered C]

local notation "Ev" => evaluation C (ModuleCat A)
local notation "Cl" => (colim : (C ⥤ ModuleCat A) ⥤ ModuleCat A)
local notation "Q" => (DerivedCategory.Q (C := ModuleCat A))
local notation "red" I => Q ⋙ derivedBaseChange (Ideal.Quotient.mk I)

private theorem principal_colimit_isIso (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    (g : K ⟶ L) (hg : ∀ c, IsIso ((red I).map ((((Ev).obj c).mapHomologicalComplex _).map g))) :
    IsIso ((red I).map (((Cl).mapHomologicalComplex _).map g)) := by
  let W := CochainComplex.mappingCone g
  have h : QuasiIso (s • 𝟙 W) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro c
    exact (principal_test I s hs hr _ _
      (CochainComplex.mappingCone.mapHomologicalComplexIso g ((Ev).obj c))).mp (hg c)
  apply (principal_test I s hs hr _ _
    (CochainComplex.mappingCone.mapHomologicalComplexIso g Cl)).mpr
  have hq := HomologicalComplex.quasiIso_map_of_preservesHomology (s • 𝟙 W) Cl
  have he : ((Cl).mapHomologicalComplex _).map (s • 𝟙 W) =
      s • 𝟙 (((Cl).mapHomologicalComplex _).obj W) := by
    ext1 i
    apply colimit.hom_ext
    intro c
    change colimit.ι _ c ≫ colimMap (s • 𝟙 (W.X i)) =
      colimit.ι _ c ≫ (s • 𝟙 (colimit (W.X i)))
    rw [ι_colimMap, Linear.comp_smul, Category.comp_id]
    change (s • 𝟙 _) ≫ _ = _
    rw [Linear.smul_comp, Category.id_comp]
  rw [he] at hq
  exact hq

variable {G : AllOrders.Prism A} (N : AllOrders.Normalized G) (p : Nat.Primes)

include N in
private theorem colimit_isIso {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    (g : K ⟶ L)
    (hg : ∀ c, IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map g)))) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map (((Cl).mapHomologicalComplex _).map g))) := by
  let W := CochainComplex.mappingCone g
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, r, e⟩
    · exact ⟨0, h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, e, Or.inr r⟩
  have h := principal_colimit_isIso G.I s hs hr (p.val • 𝟙 W) (fun c => by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact (prime_test N p _ _ (CochainComplex.mappingCone.mapHomologicalComplexIso g
      ((Ev).obj c))).mp (hg c))
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact (prime_test N p _ _ (CochainComplex.mappingCone.mapHomologicalComplexIso g Cl)).mpr h

/-- The canonical inclusion in the colimit of a constant diagram of complexes. -/
private def includeConstant (K : CochainComplex (ModuleCat.{u} A) ℤ) (c : C) :
    K ⟶ ((Cl).mapHomologicalComplex _).obj
      (((Functor.const C).mapHomologicalComplex _).obj K) where
  f n := colimit.ι ((Functor.const C).obj (K.X n)) c
  comm' i j _ := ι_colimMap ((Functor.const C).map (K.d i j)) c

attribute [local instance] IsFiltered.isConnected

private theorem includeConstant_isIso (K : CochainComplex (ModuleCat.{u} A) ℤ) (c : C) :
    IsIso (includeConstant K c) := by
  have h (n : ℤ) : IsIso ((includeConstant K c).f n) := by
    let M := K.X n
    let e := (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone C M)
    have he : colimit.ι ((Functor.const C).obj M) c ≫ e.hom = 𝟙 M :=
      colimit.comp_coconePointUniqueUpToIso_hom _ _
    exact (isIso_comp_right_iff (colimit.ι ((Functor.const C).obj M) c) e.hom).mp
      ((congrArg IsIso he).mpr inferInstance)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- On the filtered category of arrows out of a fixed index, compare the diagram
with the constant diagram at the source. -/
private def fromSource (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) (c : C) :
    ((Functor.const (Under c)).mapHomologicalComplex _).obj (K.asFunctor.obj c) ⟶
    (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (Under.forget c)).mapHomologicalComplex _).obj K where
  f n :=
    { app := fun j => (K.X n).map j.hom
      naturality := fun i j g => by
        change 𝟙 _ ≫ _ = (K.X n).map i.hom ≫ (K.X n).map (Under.Hom.right g)
        rw [Category.id_comp, ← (K.X n).map_comp, Under.w] }
  comm' n m _ := by
    apply NatTrans.ext
    funext j
    exact (K.d n m).naturality j.hom

include N in
/-- A leg of a filtered colimit is a residue equivalence if all arrows out of its
source are. Restrict along the final functor from the under category of the source. -/
private theorem leg_isIso (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ)
    (Y : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : K ⟶ ((Functor.const C).mapHomologicalComplex _).obj Y)
    (hb : ∀ n, Nonempty (IsColimit (Cocone.mk (Y.X n) (b.f n))))
    (c : C) (hg : ∀ {d : C} (g : c ⟶ d),
      IsIso ((reduction G p).map (DerivedCategory.Q.map (K.asFunctor.map g)))) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((Ev).obj c).mapHomologicalComplex _).map b))) := by
  let U := Under.forget c
  let E := ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U).mapHomologicalComplex (.up ℤ)
  let D := (colim : (Under c ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).mapHomologicalComplex (.up ℤ)
  let r := D.map (E.map b)
  have h (n : ℤ) : IsIso (r.f n) :=
    ((Functor.Final.isColimitWhiskerEquiv U _).symm (hb n).some).isIso_colimMap_ι
  have hr := HomologicalComplex.Hom.isIso_of_components r
  let j := Under.mk (𝟙 c)
  let a := fromSource K c
  let i := includeConstant (K.asFunctor.obj c) j
  let t := includeConstant Y j
  have hi : IsIso i := includeConstant_isIso _ _
  have ht : IsIso t := includeConstant_isIso _ _
  let g := (((Ev).obj c).mapHomologicalComplex _).map b
  have eq : i ≫ D.map a ≫ r = g ≫ t := by
    ext1 n
    change colimit.ι _ j ≫ colimMap (a.f n) ≫ colimMap ((E.map b).f n) =
      (b.f n).app c ≫ colimit.ι ((Functor.const (Under c)).obj (Y.X n)) j
    rw [ι_colimMap_assoc, ι_colimMap]
    change (K.X n).map (𝟙 c) ≫ _ = _
    rw [(K.X n).map_id, Category.id_comp]
    rfl
  let F := DerivedCategory.Q ⋙ reduction G p
  have ha : IsIso (F.map (D.map a)) := colimit_isIso N p a (fun x => hg x.hom)
  apply (isIso_comp_right_iff (F.map g) (F.map t)).mp
  rw [← F.map_comp]
  apply (congrArg IsIso (congrArg F.map eq)).mp
  rw [F.map_comp, F.map_comp]
  infer_instance
end Filtered

section Generators

open Opposite

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (U : X.AffineEtale)

local notation "J" => GeneratingSet.toChart (f := f) U
local notation "E" => ComplexShape.embeddingUpNat
local notation "K" => HomologicalComplex.extend (normalizedCochains F) E
local notation "W" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A)) J
local notation "Y" => Functor.obj
  (HomologicalComplex.asFunctor (ObjectProperty.FullSubcategory.obj (affineComplexOf f F))) (op U)

private def generatorLegs :
    ((W).mapHomologicalComplex _).obj K ⟶
      ((Functor.const (GeneratingSet f U)).mapHomologicalComplex _).obj Y where
  f n :=
    { app := fun V => ((chartsToAffine f F).hom.f n).app ((J).obj V)
      naturality := fun V V' g => by
        let T := (affineComplexOf f F).obj.X n
        have h : ((K).X n).map ((J).map g) ≫ ((chartsToAffine f F).hom.f n).app ((J).obj V') =
            ((chartsToAffine f F).hom.f n).app ((J).obj V) ≫ T.map (𝟙 (op U)) :=
          ((chartsToAffine f F).hom.f n).naturality ((J).map g)
        exact h.trans (congrArg (((chartsToAffine f F).hom.f n).app ((J).obj V) ≫ ·)
          (T.map_id (op U))) }
  comm' i j hij := by
    apply NatTrans.ext
    funext V
    exact congrArg (fun a => NatTrans.app a ((J).obj V)) ((chartsToAffine f F).hom.comm i j)

/-- The colimit description in each integer degree, including the zero terms below zero. -/
private theorem generatorLegs_colimit (i : ℤ) :
    Nonempty (IsColimit (Cocone.mk ((Y).X i) ((generatorLegs f F U).f i))) := by
  let L := ((Functor.lan (Chart.toAffineEtale f) :
    (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (normalizedCochains F)
  by_cases hi : ∃ n : ℕ, (E).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let e := (W).mapIso ((normalizedCochains F).extendXIso E (i := n) rfl).symm
    let t := (L.extendXIso E (i := n) rfl).symm.app (op U)
    refine ⟨(IsColimit.equivOfNatIsoOfIso e (generatingSetCocone F n U)
      (Cocone.mk ((Y).X ((E).f n)) ((generatorLegs f F U).f ((E).f n)))
      (Cocone.ext t (fun V => ?_))) (generatingSetCocone_isColimit F n U).some⟩
    refine (Category.assoc (e.inv.app V) ((generatingSetCocone F n U).ι.app V) t.hom).trans ?_
    exact (chartsToAffine_app f F ((J).obj V) n).symm
  · push Not at hi
    exact ⟨IsColimit.ofIsZero _ ((W).map_isZero
      ((normalizedCochains F).isZero_extend_X E i hi))
      (((evaluation _ (ModuleCat.{u} A)).obj (op U)).map_isZero (L.isZero_extend_X E i hi))⟩

/-- Paper: Complete (II.3.7.1.14), pp. 205–206. Each presentation gives the same
residue complex as the filtered colimit when enlargement induces residue equivalences. -/
public theorem chartsToAffine_isIso [Smooth f]
    (hg : ∀ (U : X.AffineEtale) {V V' : GeneratingSet f U} (g : V ⟶ V'),
      IsIso ((reduction G p).map (DerivedCategory.Q.map
        ((cechDiagram f N k).obj.asFunctor.map ((GeneratingSet.toChart U).map g)))))
    (c : Chart f) :
    IsIso ((reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map
        (chartsToAffine f (completedLevels f N k)).hom))) := by
  have := generatingSet_isFiltered (f := f) c.U
  exact leg_isIso N p _ _ (generatorLegs f (completedLevels f N k) c.U)
    (generatorLegs_colimit f (completedLevels f N k) c.U)
    ⟨c.V, c.generates⟩ (fun g => hg c.U g)
end Generators

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

private theorem of_charts [Smooth f]
    (h : ∀ c : Chart f, IsIso ((reduction G p).map (DerivedCategory.Q.map
        ((((evaluation (Chart f) (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map
          (chartsToDerivedSections f N k).hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ CompletedSupplements.primeCompletionO G p).map (facToEt f N k)) :=
  of_derivedLimit N p f k (derivedLimit_isIso N p (chartsToDerivedSections f N k) h)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Generator invariance and affine étale
descent modulo `(I,p)` suffice for the first equivalence. The colimit and the derived limit
are taken on the actual cochain maps defining `facToEt`. -/
public theorem of_local [Smooth f]
    (hg : ∀ (U : X.AffineEtale) {V V' : GeneratingSet f U} (g : V ⟶ V'),
      IsIso ((reduction G p).map (DerivedCategory.Q.map
        ((cechDiagram f N k).obj.asFunctor.map ((GeneratingSet.toChart U).map g)))))
    (he : ∀ U : X.AffineEtale,
      IsIso ((reduction G p).map (DerivedCategory.Q.map
        ((((evaluation _ (ModuleCat.{u} A)).obj (Opposite.op U)).mapHomologicalComplex _).map
          (affineToDerivedSections f (completedLevels f N k)).hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ CompletedSupplements.primeCompletionO G p).map
      (facToEt f N k)) := by
  apply of_charts f N k p
  intro c
  let F := ((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q ⋙ reduction G p
  let a := (chartsToAffine f (completedLevels f N k)).hom
  let b := ((restrictToPresentations f).mapCochainComplexPlus.map
    (affineToDerivedSections f (completedLevels f N k))).hom
  have ha : IsIso (F.map a) := chartsToAffine_isIso f N k p hg c
  have hb : IsIso (F.map b) := he c.U
  exact (congrArg IsIso (F.map_comp a b)).mpr (IsIso.comp_isIso' ha hb)
end
end Masullo.PartII.Chapter3.EtaleRestriction.Residue
