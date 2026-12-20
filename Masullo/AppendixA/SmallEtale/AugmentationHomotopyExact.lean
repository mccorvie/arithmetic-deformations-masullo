module

public import Masullo.AppendixA.SmallEtale.TranspositionHomotopy
import Masullo.AppendixA.SmallEtale.AugmentationHomotopyExact_Imports

/-! Complete, Appendix A, §A.3.6.1. The transposition homotopy over ordinary forms. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite

open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical TensorProduct

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton ADII.h)
local notation "Sh" => AdicCompletion Ih S
local notation "hat" => ADII.ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "forgetBase" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap S Sh)) (ComplexShape.up ℕ)
local notation "DR[" R "]" =>
  Functor.obj (Functor.mapHomologicalComplex (ModuleCat.restrictScalars ADII.completedBaseAug) (ComplexShape.up ℕ))
    (KaehlerDifferential.deRhamComplex ℤ R)

section

open scoped Pointwise

private theorem ahe342_aug_h : ADII.completedBaseAug (algebraMap S Sh ADII.h) = 0 := by
  have hv : (AdicCompletion.evalOneₐ Ih).toRingHom (algebraMap S Sh ADII.h) = 0 :=
    (AdicCompletion.evalOneₐ_of Ih ADII.h).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  let f := Polynomial.evalRingHom (1 : ℤ)
  have hf : ∀ a ∈ Ih, f a = 0 := by
    intro a ha
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [f, map_mul, Polynomial.coe_evalRingHom, ADII.h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, mul_zero]
  exact (congrArg (Ideal.Quotient.lift Ih f hf) hv).trans (map_zero _)

private theorem ahe342_hat_zero {M : ModuleCat.{0} S} {N : ModuleCat.{0} ℤ}
    (g : ADII.ToricPresentation.hCompletion.obj M ⟶
      (ModuleCat.restrictScalars ADII.completedBaseAug).obj N)
    (hg : ∀ x : M, g (AdicCompletion.of Ih M x) = 0) : g = 0 := by
  let G : AdicCompletion Ih M →ₗ[Sh] (ModuleCat.restrictScalars ADII.completedBaseAug).obj N := g.hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change AdicCompletion Ih M at x
  change G x = 0
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val 1)
  have hx : x - AdicCompletion.of Ih M y ∈ (Ih ^ 1 • ⊤ : Submodule S (AdicCompletion Ih M)) := by
    have hI : (Ih).FG := Submodule.fg_span_singleton ADII.h
    apply (AdicCompletion.pow_smul_top_eq_ker_eval (I := Ih) (M := M) (n := 1) hI).ge
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hy.symm)
  have hz : G (x - AdicCompletion.of Ih M y) = 0 := by
    rw [pow_one] at hx
    refine Submodule.smul_induction_on (p := fun z : AdicCompletion Ih M ↦ G z = 0) hx
      (fun q hq z _ ↦ ?_) (fun a b ha hb ↦ (map_add G a b).trans (by rw [ha, hb, add_zero]))
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [mul_comm, mul_smul, ← IsScalarTower.algebraMap_smul Sh ADII.h]
    refine (map_smul G _ _).trans ?_
    refine (ModuleCat.restrictScalars.smul_def ADII.completedBaseAug _ (M := N) _).trans ?_
    rw [ahe342_aug_h]
    exact N.isModule.zero_smul _
  have hy' : G (AdicCompletion.of Ih M y) = 0 := hg y
  rwa [map_sub, hy', sub_zero] at hz

private theorem ahe342_completion_additive : ADII.ToricPresentation.hCompletion.Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    exact (congrArg (AdicCompletion.map Ih) (ModuleCat.hom_add f g)).trans (map_add _ _ _)

end

section Cylinder

open CategoryTheory Category Limits HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

private theorem ahe342_cylinder_aug {K L M : CochainComplex C ℤ} {f g : K ⟶ L}
    (H : Homotopy f g) (ε : L ⟶ M) (α : K ⟶ M)
    (hf : f ≫ ε = α) (hg : g ≫ ε = α)
    (hH : ∀ a b, H.hom a b ≫ ε.f b = 0) :
    cylinder.desc f g H ≫ ε = cylinder.π K ≫ α := by
  let u := biprod.lift (𝟙 K) (-𝟙 K)
  have hbase : homotopyCofiber.inr u ≫ (cylinder.desc f g H ≫ ε) =
      homotopyCofiber.inr u ≫ (cylinder.π K ≫ α) := by
    simp only [u, ← Category.assoc, cylinder.desc, homotopyCofiber.inr_desc, cylinder.π,
      biprod.desc_comp, hf, hg, Category.id_comp]
  apply HomologicalComplex.hom_ext
  intro n
  refine homotopyCofiber.ext_from_X u (n+1) n (by rfl) ?_ ?_
  · change cylinder.inlX K (n+1) n (by rfl) ≫ _ = cylinder.inlX K (n+1) n (by rfl) ≫ _
    simp only [HomologicalComplex.comp_f, cylinder.inlX_π_assoc, zero_comp, cylinder.desc,
      homotopyCofiber.inlX_desc_f_assoc]
    change (0 + H.hom (n+1) n) ≫ ε.f n = 0
    rw [zero_add, hH]
  · exact congrArg (fun v ↦ HomologicalComplex.Hom.f v n) hbase

private theorem ahe342_extend_aug_hom {K L M : CochainComplex C ℕ} [HasZeroObject C]
    {f g : K ⟶ L} (H : Homotopy f g) (ε : L ⟶ M) (hH : ∀ a b, H.hom a b ≫ ε.f b = 0) :
    ∀ a b, (H.extend ComplexShape.embeddingUpNat).hom a b ≫
      (HomologicalComplex.extendMap ε ComplexShape.embeddingUpNat).f b = 0 := by
  let emb := ComplexShape.embeddingUpNat
  intro a b
  by_cases ha : ∃ a', emb.f a' = a
  · obtain ⟨a', ha'⟩ := ha
    by_cases hb : ∃ b', emb.f b' = b
    · obtain ⟨b', hb'⟩ := hb
      rw [Homotopy.extend_hom_eq H emb ha' hb', HomologicalComplex.extendMap_f ε emb hb']
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (H.hom a' b') (ε.f b'), hH, zero_comp, comp_zero]
    · exact (isZero_extend_X M emb b (fun i hi ↦ hb ⟨i, hi⟩)).eq_of_tgt _ _
  · exact (isZero_extend_X K emb a (fun i hi ↦ ha ⟨i, hi⟩)).eq_of_src _ _

variable [HasZeroObject C] [CategoryWithHomology C]

private theorem ahe342_slice_equal {M : CochainComplex C ℕ} {A B : Over M}
    (f g : A ⟶ B) (H : Homotopy f.left g.left) (hH : ∀ a b, H.hom a b ≫ B.hom.f b = 0) :
    let W : MorphismProperty (Over M) := fun _ _ u ↦ QuasiIso u.left
    W.Q.map f = W.Q.map g := by
  intro W
  let emb := ComplexShape.embeddingUpNat
  let E := emb.extendFunctor C
  let X := E.obj A.left
  let Y := E.obj B.left
  let χ := cylinder.desc (E.map f.left) (E.map g.left) (H.extend emb)
  let π := cylinder.π X
  have hχ : χ ≫ E.map B.hom = π ≫ E.map A.hom :=
    ahe342_cylinder_aug (H.extend emb) _ _
      ((E.map_comp _ _).symm.trans (congrArg E.map (Over.w f)))
      ((E.map_comp _ _).symm.trans (congrArg E.map (Over.w g)))
      (ahe342_extend_aug_hom H B.hom hH)
  let D := X.cylinder
  let t : D ⟶ D.truncGE emb := D.πTruncGE emb
  let : X.IsStrictlySupported emb := by
    change (A.left.extend emb).IsStrictlySupported emb
    infer_instance
  let : Y.IsStrictlySupported emb := by
    change (B.left.extend emb).IsStrictlySupported emb
    infer_instance
  let p' : D.truncGE emb ⟶ X := truncGEMap π emb ≫ inv (X.πTruncGE emb)
  let k' : D.truncGE emb ⟶ Y := truncGEMap χ emb ≫ inv (Y.πTruncGE emb)
  have htπ : t ≫ p' = π := by
    dsimp only [t, p']
    rw [← Category.assoc, πTruncGE_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have htχ : t ≫ k' = χ := by
    dsimp only [t, k']
    rw [← Category.assoc, πTruncGE_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hk' : k' ≫ E.map B.hom = p' ≫ E.map A.hom := by
    rw [← cancel_epi t, ← Category.assoc, htχ, ← Category.assoc, htπ]
    exact hχ
  have hπ : QuasiIso π :=
    show QuasiIso (cylinder.homotopyEquiv X (fun n ↦ ⟨n-1, by change n-1+1 = n; omega⟩)).hom
      from inferInstance
  have : QuasiIso (truncGEMap π emb) :=
    (quasiIso_truncGEMap_iff π emb).mpr fun _ n _ ↦ hπ.quasiIsoAt n
  have hq' : QuasiIso p' := by dsimp only [p']; infer_instance
  let J := D.truncGE' emb
  let p : J ⟶ A.left := E.preimage p'
  let k : J ⟶ B.left := E.preimage k'
  let i₀ : A.left ⟶ J := E.preimage (cylinder.ι₀ X ≫ t)
  let i₁ : A.left ⟶ J := E.preimage (cylinder.ι₁ X ≫ t)
  have hp : QuasiIso p := by
    apply (quasiIso_extendMap_iff p emb).mp
    change QuasiIso (E.map (E.preimage p'))
    rwa [E.map_preimage]
  have hk : k ≫ B.hom = p ≫ A.hom := by
    apply E.map_injective
    simp only [Functor.map_comp, k, p, Functor.map_preimage]
    exact hk'
  have h₀ : i₀ ≫ p = 𝟙 _ := by
    apply E.map_injective
    simp only [Functor.map_comp, i₀, p, Functor.map_preimage, Category.assoc, htπ]
    exact (cylinder.ι₀_π X).trans (E.map_id A.left).symm
  have h₁ : i₁ ≫ p = 𝟙 _ := by
    apply E.map_injective
    simp only [Functor.map_comp, i₁, p, Functor.map_preimage, Category.assoc, htπ]
    exact (cylinder.ι₁_π X).trans (E.map_id A.left).symm
  have hf' : i₀ ≫ k = f.left := by
    apply E.map_injective
    simp only [Functor.map_comp, i₀, k, Functor.map_preimage, Category.assoc, htχ]
    exact cylinder.ι₀_desc _ _ (H.extend emb)
  have hg' : i₁ ≫ k = g.left := by
    apply E.map_injective
    simp only [Functor.map_comp, i₁, k, Functor.map_preimage, Category.assoc, htχ]
    exact cylinder.ι₁_desc _ _ (H.extend emb)
  let Q := Over.mk (p ≫ A.hom)
  let P : Q ⟶ A := Over.homMk p rfl
  let F : Q ⟶ B := Over.homMk k hk
  let I₀ : A ⟶ Q := Over.homMk i₀ (by
    change i₀ ≫ p ≫ A.hom = A.hom
    rw [← Category.assoc, h₀, Category.id_comp])
  let I₁ : A ⟶ Q := Over.homMk i₁ (by
    change i₁ ≫ p ≫ A.hom = A.hom
    rw [← Category.assoc, h₁, Category.id_comp])
  have hP : IsIso (W.Q.map P) := Localization.inverts _ W P hp
  have hI : W.Q.map I₀ = W.Q.map I₁ := by
    rw [← cancel_mono (W.Q.map P), ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact Over.OverMorphism.ext (h₀.trans h₁.symm)
  rw [← show I₀ ≫ F = f from Over.OverMorphism.ext hf',
    ← show I₁ ≫ F = g from Over.OverMorphism.ext hg', Functor.map_comp, Functor.map_comp, hI]

end Cylinder

section Global

variable {X : AffineChart} (T : FramedPresentation X.chart)
local notation "A" => MvPolynomial (Fin T.vars) S
local notation "R₀" => X.ring ⧸ hIdeal X.ring

private def sw332_82_completionUnit (M : ModuleCat.{0} S) :
    M ⟶ (ModuleCat.restrictScalars (algebraMap S Sh)).obj (ADII.ToricPresentation.hCompletion.obj M) :=
  ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars (algebraMap S Sh)).obj
      (ADII.ToricPresentation.hCompletion.obj M))
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change AdicCompletion.of Ih M (r • x) = (algebraMap S Sh r) • AdicCompletion.of Ih M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

/-- Paper: Complete Definition A.3.6.7, p. 503. The canonical map from the doubly
completed envelope to the model carrying the completed base action. -/
def globalEnvelopeCompletion : T.complex ⟶ (forgetBase).obj ((hat).obj T.complex) where
  f n := sw332_82_completionUnit (T.complex.X n)
  comm' a b _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact AdicCompletion.map_of Ih (T.complex.d a b).hom x

/-- Paper: Complete Definition A.3.6.7, p. 503. The scalar comparison is the canonical
completion map on each form. -/
theorem globalEnvelopeCompletion_apply (n : ℕ) (x : T.complex.X n) :
    (globalEnvelopeCompletion T).f n x = AdicCompletion.of Ih (T.complex.X n) x := by rfl

/-- Paper: Complete Definition A.3.6.7, p. 503. The envelope is already complete for
the powers of h, so giving it the completed base action preserves the cochain complex. -/
theorem globalEnvelopeCompletion_isIso : IsIso (globalEnvelopeCompletion T) := by
  let M := T.data.completedModule
  have hI : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  have hc : IsAdicComplete Ih M :=
    (IsAdicComplete.map_algebraMap_iff Ih M).mp (hI ▸ T.data.completed_complete T.regular)
  have hdegree (n : ℕ) : IsIso ((globalEnvelopeCompletion T).f n) := by
    haveI : ∀ _ : Fin n ↪o Fin T.vars, IsAdicComplete Ih M := fun _ ↦ hc
    have hforms : IsAdicComplete Ih (Fin n ↪o Fin T.vars → M) :=
      IsAdicComplete.pi Ih (fun _ : Fin n ↪o Fin T.vars ↦ M)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (AdicCompletion.of_bijective_iff.mpr hforms)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete Definition A.3.6.7, p. 503. On the base chart the ordinary de Rham
augmentation kills positive mixed symbols and takes coefficients and exterior parameters
to their residues. Continuity is for the cofinal diagonal of the two-precision filtration. -/
@[expose] def IsGlobalEnvelopeAugmentation (ε : (hat).obj T.complex ⟶ DR[R₀]) : Prop :=
  (∀ r (J : Fin r ↪o Fin T.vars) (p : A) (ν : Fin T.data.arity → ℕ),
    let red := (Ideal.Quotient.mk (hIdeal X.ring)).comp T.data.ε.toRingHom
    ε.f r (AdicCompletion.of Ih (T.complex.X r)
      (fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0)) =
        if ν = 0 then red p • exteriorPower.ιMulti R₀ r (fun j ↦
          KaehlerDifferential.D ℤ R₀ (red (MvPolynomial.X (J j)))) else 0) ∧
  ∀ r, ∃ n, ∀ x : T.complex.X r, (∀ J, (x J).val n = 0) →
    ε.f r (AdicCompletion.of Ih (T.complex.X r) x) = 0

section

private theorem ahe342_realize_surjective : Function.Surjective T.data.realize := by
  rw [← LinearMap.range_eq_top, Presentation.realize, Finsupp.range_linearCombination]
  have he : Set.range T.data.generator =
      ((↑) : T.data.mixedSpan → Localization (scalarDenoms A)) ⁻¹' Set.range T.data.mixed := by
    ext x
    constructor
    · rintro ⟨ν, rfl⟩
      exact ⟨ν, rfl⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, Subtype.ext hν⟩
  rw [he]
  exact Submodule.span_span_coe_preimage

private theorem ahe342_dense_zero (r n : ℕ) {N : Type} [AddCommGroup N] [Module S N]
    (F : (Fin r ↪o Fin T.vars → T.data.completedModule) →ₗ[S] N)
    (hF : ∀ J (p : A) ν, F (fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0) = 0)
    (hc : ∀ x, (∀ J, (x J).val n = 0) → F x = 0) : F = 0 := by
  have hsingle (J : Fin r ↪o Fin T.vars) (v : T.data.mixedSpan) :
      F (Pi.single J (T.data.toCompleted v)) = 0 := by
    obtain ⟨w, rfl⟩ := ahe342_realize_surjective T v
    let G := F.comp ((LinearMap.single S (fun _ : Fin r ↪o Fin T.vars ↦ T.data.completedModule) J).comp
      ((T.data.toCompleted.comp T.data.realize).restrictScalars S))
    change G w = 0
    induction w using Finsupp.induction_linear with
    | zero => exact map_zero G
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single ν p =>
      change F (Pi.single J (T.data.toCompleted (T.data.realize (Finsupp.single ν p)))) = 0
      rw [Presentation.realize, Finsupp.linearCombination_single, map_smul]
      have he : Pi.single J (p • T.data.toCompleted (T.data.generator ν)) =
          (fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0) := by
        funext I
        by_cases h : I = J
        · subst I
          rw [Pi.single_eq_same, ite_eq_left rfl]
        · rw [Pi.single_eq_of_ne h, ite_eq_right h]
      rw [he]
      exact hF J p ν
  apply LinearMap.ext
  intro x
  choose v hv using fun J : Fin r ↪o Fin T.vars ↦
    Submodule.mkQ_surjective (T.data.level (n+1) (n+1)) ((x J).val n)
  let y : Fin r ↪o Fin T.vars → T.data.completedModule := fun J ↦ T.data.toCompleted (v J)
  have hy : F y = 0 := by
    rw [← LinearMap.sum_single_apply (fun _ : Fin r ↪o Fin T.vars ↦ T.data.completedModule) y, map_sum]
    exact Finset.sum_eq_zero fun J _ ↦ hsingle J (v J)
  have hz : F (x - y) = 0 := hc _ fun J ↦ sub_eq_zero.mpr (hv J).symm
  rw [map_sub, hy, sub_zero] at hz
  exact hz.trans (LinearMap.zero_apply _).symm

end

section

private theorem ahe342_global_exists :
    ∃ ε : (hat).obj T.complex ⟶ DR[R₀], IsGlobalEnvelopeAugmentation T ε ∧
      ∀ r (x : T.complex.X r), (∀ J, (x J).val 0 = 0) →
        ε.f r (AdicCompletion.of Ih (T.complex.X r) x) = 0 := by
  obtain ⟨f, ⟨e, he, hf⟩, -⟩ := T.existsUnique_augmentedRestriction
  let adj := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} ADII.completedBaseAug
  let u : (hat).obj T.complex ⟶
      ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        ((ModuleCat.extendScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ) |>.obj ((hat).obj T.complex)) :=
    { f := fun r ↦ adj.unit.app (((hat).obj T.complex).X r)
      comm' := fun a b _ ↦ (adj.unit.naturality (((hat).obj T.complex).d a b)).symm }
  let ε : (hat).obj T.complex ⟶ DR[R₀] :=
    u ≫ ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).map f
  have hε (r : ℕ) (z : T.complex.X r) :
      ε.f r (AdicCompletion.of Ih (T.complex.X r) z) =
        ∑ J : Fin r ↪o Fin T.vars, e ((z J).val 0) •
          exteriorPower.ιMulti R₀ r (fun i ↦ KaehlerDifferential.D ℤ R₀
            (Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε (MvPolynomial.X (J i))))) := hf r z
  have hz (r : ℕ) (x : T.complex.X r) (hx : ∀ J, (x J).val 0 = 0) :
      ε.f r (AdicCompletion.of Ih (T.complex.X r) x) = 0 := by
    rw [hε]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    let w := exteriorPower.ιMulti R₀ r (fun i ↦ KaehlerDifferential.D ℤ R₀
      (Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε (MvPolynomial.X (J i)))))
    exact (congrArg (· • w) ((congrArg e (hx J)).trans (map_zero e))).trans (zero_smul _ _)
  have hspec : IsGlobalEnvelopeAugmentation T ε := by
    constructor
    · intro r J p ν
      let z : T.complex.X r := fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0
      refine (hε r z).trans ?_
      dsimp only [z, RingHom.comp_apply]
      rw [Finset.sum_eq_single J]
      · rw [ite_eq_left rfl]
        change e ((T.data.level 1 1).mkQ (p • T.data.generator ν)) •
          exteriorPower.ιMulti R₀ r (fun i ↦ KaehlerDifferential.D ℤ R₀
            (Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε (MvPolynomial.X (J i))))) =
          (if ν = 0 then Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε p) •
            exteriorPower.ιMulti R₀ r (fun i ↦ KaehlerDifferential.D ℤ R₀
              (Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε (MvPolynomial.X (J i))))) else 0)
        rw [he]
        split_ifs <;> simp only [zero_smul]
      · intro K _ hK
        rw [ite_eq_right hK]
        change e 0 • _ = 0
        rw [map_zero, zero_smul]
      · exact fun hJ ↦ (hJ (Finset.mem_univ J)).elim
    · exact fun r ↦ ⟨0, hz r⟩
  exact ⟨ε, hspec, hz⟩

end

/-- Paper: Complete Definition A.3.6.7, p. 503. Reduction followed by de Rham
restriction gives the unique continuous augmentation of the completed envelope. -/
theorem existsUnique_globalEnvelopeAugmentation :
    ∃! ε : (hat).obj T.complex ⟶ DR[R₀], IsGlobalEnvelopeAugmentation T ε := by
  obtain ⟨ε, hspec, hz⟩ := ahe342_global_exists T
  refine ⟨ε, hspec, fun ε' hspec' ↦ ?_⟩
  apply HomologicalComplex.hom_ext
  intro r
  apply sub_eq_zero.mp
  apply ahe342_hat_zero (N := (KaehlerDifferential.deRhamComplex ℤ R₀).X r)
  let g := ε'.f r - ε.f r
  let G := ((ModuleCat.restrictScalars (algebraMap S Sh)).map g).hom.comp
    (sw332_82_completionUnit (T.complex.X r)).hom
  obtain ⟨n, hn⟩ := hspec'.2 r
  have hG : G = 0 := by
    apply ahe342_dense_zero T r n
    · intro J p ν
      change ε'.f r _ - ε.f r _ = 0
      exact sub_eq_zero.mpr ((hspec'.1 r J p ν).trans (hspec.1 r J p ν).symm)
    · intro x hx
      let z : T.complex.X r := x
      change ε'.f r (AdicCompletion.of Ih (T.complex.X r) z) -
        ε.f r (AdicCompletion.of Ih (T.complex.X r) z) = 0
      refine sub_eq_zero.mpr ((hn z hx).trans ?_)
      symm
      apply hz r z
      have hx0 (J : Fin r ↪o Fin T.vars) : (x J).val 0 = 0 := by
        have hrec (m : ℕ) : (x J).val m = 0 → (x J).val 0 = 0 := by
          induction m with
          | zero => exact id
          | succ m ih =>
            intro hm
            apply ih
            have h := (x J).property m
            rw [hm, map_zero] at h
            exact h.symm
        exact hrec n (hx J)
      exact hx0
  intro x
  exact DFunLike.congr_fun hG x

/-- Paper: Complete Definition A.3.6.7, p. 503. The augmentation of the completed
envelope to the ordinary de Rham complex of the special fibre. -/
def globalEnvelopeAugmentation : (hat).obj T.complex ⟶ DR[R₀] :=
  (existsUnique_globalEnvelopeAugmentation T).exists.choose

/-- Paper: Complete Definition A.3.6.7, p. 503. The augmentation is the unique
continuous map with the stated reduction on elementary forms. -/
theorem globalEnvelopeAugmentation_def :
    globalEnvelopeAugmentation T = (existsUnique_globalEnvelopeAugmentation T).exists.choose := by rfl

/-- Paper: Complete Definition A.3.6.7, p. 503. The augmentation has the stated
elementary values and continuity on the base chart. -/
theorem globalEnvelopeAugmentation_spec :
    IsGlobalEnvelopeAugmentation T (globalEnvelopeAugmentation T) :=
  (existsUnique_globalEnvelopeAugmentation T).exists.choose_spec

section

private theorem ahe342_global_zero_at_level_zero (r : ℕ) (x : T.complex.X r)
    (hx : ∀ J, (x J).val 0 = 0) :
    (globalEnvelopeAugmentation T).f r (AdicCompletion.of Ih (T.complex.X r) x) = 0 := by
  obtain ⟨ε, hε, hz⟩ := ahe342_global_exists T
  have he := (existsUnique_globalEnvelopeAugmentation T).unique (globalEnvelopeAugmentation_spec T) hε
  rw [he]
  exact hz r x hx

end

section Coefficients
open scoped Pointwise
local notation "Q" => T.data.mixedSpan ⧸ T.data.level 1 1

private def ahe342_valZero : T.data.completedModule →ₗ[A] Q where
  toFun x := x.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ahe342_valZero_apply (z : T.data.completedModule) :
    ahe342_valZero T z = z.val 0 := by rfl

private theorem ahe342_h_kill (x : Q) : (algebraMap S A ADII.h) • x = 0 := by
  obtain ⟨v, rfl⟩ := (T.data.level 1 1).mkQ_surjective x
  rw [← map_smul]
  apply Submodule.Quotient.mk_eq_zero _ |>.mpr
  apply Submodule.mem_sup_left
  rw [pow_one]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

private theorem ahe342_qInt_action (n : ℕ) (x : Q) : ADII.qInt n • x = n • x := by
  obtain ⟨c, hc⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := ADII.qInt n) (a := 1)
  rw [qInt_eval_one, map_natCast, Polynomial.C_1, ← ADII.h] at hc
  have h := congrArg (fun s : S ↦ s • x) hc
  rw [sub_smul, mul_smul, ← IsScalarTower.algebraMap_smul A ADII.h, ahe342_h_kill T,
    sub_eq_zero] at h
  simpa only [Nat.cast_smul_eq_nsmul] using h

private theorem ahe342_divided_val_zero
    (i j : Fin T.vars) (hne : i ≠ j)
    (heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)) (n : ℕ) :
    (T.dividedDifference i j hne heq n).val 0 = 0 := by
  obtain ⟨_, ⟨e, he, _⟩, _⟩ := T.existsUnique_augmentedRestriction
  let V := T.dividedDifference i j hne heq n
  have h := congrArg (fun u : T.data.completedModule ↦ u.val 0) (T.dividedDifference_spec i j hne heq n)
  change ADII.qInt (n+1) • V.val 0 =
    (T.data.level 1 1).mkQ ((MvPolynomial.X j ^ (n+1) - MvPolynomial.X i ^ (n+1)) • T.data.generator 0) at h
  rw [ahe342_qInt_action T] at h
  have hz := congrArg e h
  rw [map_nsmul, he, ite_eq_left rfl, map_sub, map_pow, map_pow, heq, sub_self, map_zero] at hz
  have : Algebra.Smooth ℤ R₀ := ADII.Affine.smooth_specialFiber X.ring X.chart.smooth
  have hreg : IsSMulRegular R₀ ((n+1 : ℕ) : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
  apply e.injective
  rw [map_zero]
  apply hreg.right_eq_zero_of_smul
  simpa only [natCast_zsmul] using hz

end Coefficients

section
local notation "H" => AdicCompletion T.ordinaryIdeal A
local notation "Q" => T.data.mixedSpan ⧸ T.data.level 1 1
private theorem ahe342_single_eq {B : Type} [AddCommGroup B] {r n : ℕ}
    (J : Fin r ↪o Fin n) (z : B) :
    Pi.single J z = fun I ↦ if I = J then z else 0 := by
  funext I
  by_cases h : I = J
  · subst I
    simp only [Pi.single_eq_same, ite_true]
  · rw [Pi.single_eq_of_ne h, ite_eq_right h]

private theorem ahe342_wedge_perm {B : Type} [AddCommGroup B] [Module S B] {r n : ℕ}
    (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (z : B) :
    wedgeForm (v ∘ σ) z = (↑↑(Equiv.Perm.sign σ) : S) • wedgeForm v z := by
  funext J
  simp only [wedgeForm_apply, Pi.smul_apply, smul_smul, Function.comp_apply]
  exact congrArg (· • z) (Matrix.det_permute' σ (Matrix.of fun s t : Fin r ↦ if J s = v t then (1 : S) else 0))

private theorem ahe342_permute_zero {r n : ℕ} {B N : Type} [AddCommGroup B] [Module S B]
    [AddCommGroup N] [Module S N] (F : (Fin r ↪o Fin n → B) →ₗ[S] N)
    (v : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (z : B)
    (hz : F (wedgeForm (v ∘ σ) z) = 0) : F (wedgeForm v z) = 0 := by
  have hv : (v ∘ σ) ∘ σ.symm = v := funext fun i ↦ congrArg v (σ.apply_symm_apply i)
  have he := ahe342_wedge_perm (v ∘ σ) σ.symm z
  rw [hv] at he
  rw [he, map_smul, hz, smul_zero]

private theorem ahe342_ordinary_dense_zero (r n : ℕ) {N : Type} [AddCommGroup N] [Module S N]
    (F : (Fin r ↪o Fin T.vars → H) →ₗ[S] N)
    (hF : ∀ (J : Fin r ↪o Fin T.vars) (m : Fin T.vars →₀ ℕ),
      F (wedgeForm J (algebraMap A H (MvPolynomial.monomial m 1))) = 0)
    (hc : ∀ x, (∀ J, (x J).val n = 0) → F x = 0) : F = 0 := by
  have hpoly (J : Fin r ↪o Fin T.vars) (p : A) :
      F (Pi.single J (algebraMap A H p)) = 0 := by
    let G := F.comp ((LinearMap.single S (fun _ : Fin r ↪o Fin T.vars ↦ H) J).comp
      (IsScalarTower.toAlgHom S A H).toLinearMap)
    change G p = 0
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      have hm : G (MvPolynomial.monomial m 1) = 0 := by
        change F (Pi.single J (algebraMap A H (MvPolynomial.monomial m 1))) = 0
        rw [ahe342_single_eq, ← wedgeForm_orderEmb]
        exact hF J m
      rw [← show c • MvPolynomial.monomial m (1 : S) = MvPolynomial.monomial m c from by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hm, smul_zero]
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
  apply LinearMap.ext
  intro x
  choose p hp using fun J : Fin r ↪o Fin T.vars ↦
    Submodule.mkQ_surjective (T.ordinaryIdeal ^ n • (⊤ : Submodule A A)) ((x J).val n)
  let y : Fin r ↪o Fin T.vars → H := fun J ↦ algebraMap A H (p J)
  have hy : F y = 0 := by
    have he := LinearMap.sum_single_apply (fun _ : Fin r ↪o Fin T.vars ↦ H) y
    exact (congrArg F he.symm).trans ((map_sum F _ _).trans (Finset.sum_eq_zero fun J _ ↦ hpoly J (p J)))
  have hz : F (x - y) = 0 := hc _ fun J ↦ sub_eq_zero.mpr (hp J).symm
  rw [map_sub, hy, sub_zero] at hz
  exact hz.trans (LinearMap.zero_apply _).symm


variable (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars)

private theorem ahe342_wedge_val_zero {r : ℕ} (v : Fin r → Fin T.vars)
    (z : T.data.completedModule) (hz : z.val 0 = 0) (J : Fin r ↪o Fin T.vars) :
    (wedgeForm v z J).val 0 = 0 := by
  rw [wedgeForm_apply]
  change (Matrix.of fun s t : Fin r ↦ if J s = v t then (1 : S) else 0).det • z.val 0 = 0
  rw [hz, smul_zero]

private theorem ahe342_monomial_val_zero (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (b : ℕ) (m : Fin T.vars →₀ ℕ) (v : Fin (b+1) → Fin T.vars) (hv : Function.Injective v)
    (J : Fin b ↪o Fin T.vars) :
    ((T.transpositionHomotopy l i j hne hs).hom (b+1) b
      (wedgeForm v (algebraMap A H (MvPolynomial.monomial m 1))) J).val 0 = 0 := by
  let D := T.transpositionHomotopy l i j hne hs
  let F : (Fin (b+1) ↪o Fin T.vars → H) →ₗ[S] Q :=
    ((ahe342_valZero T).restrictScalars S).comp
      ((LinearMap.proj J).comp (D.hom (b+1) b).hom)
  let z := algebraMap A H (MvPolynomial.monomial m 1)
  change F (wedgeForm v z) = 0
  have hf := (T.transpositionHomotopy_spec l i j hne hs).1 m b
  have hV (n : ℕ) := ahe342_divided_val_zero T i j hne (T.aug_eq_of_swap l hs) n
  by_cases hi : ∃ k, v k = i
  · obtain ⟨k, hk⟩ := hi
    let w := v ∘ Equiv.swap 0 k
    have hw : Function.Injective w := hv.comp (Equiv.swap 0 k).injective
    have h0 : w 0 = i := (congrArg v (Equiv.swap_apply_left 0 k)).trans hk
    apply ahe342_permute_zero F v (Equiv.swap 0 k) z
    change F (wedgeForm w z) = 0
    by_cases hj : ∃ t, w t = j
    · obtain ⟨t, ht⟩ := hj
      cases b with
      | zero =>
        have ht' : t = (0 : Fin 1) := Fin.eq_zero t
        exact (hne (h0.symm.trans ((congrArg w ht'.symm).trans ht))).elim
      | succ b =>
        let u := w ∘ Equiv.swap 1 t
        have hu : Function.Injective u := hw.comp (Equiv.swap 1 t).injective
        have ht0 : t ≠ 0 := fun h ↦ hne (h0.symm.trans ((congrArg w h.symm).trans ht))
        have hu0 : u 0 = i :=
          (congrArg w (Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one : (0 : Fin (b+2)) ≠ 1) ht0.symm)).trans h0
        have hu1 : u 1 = j := (congrArg w (Equiv.swap_apply_left 1 t)).trans ht
        let a : Fin b → Fin T.vars := fun s ↦ u s.succ.succ
        have ha (s : Fin b) : a s ≠ i ∧ a s ≠ j :=
          ⟨fun h ↦ Fin.succ_ne_zero _ (hu (h.trans hu0.symm)),
           fun h ↦ Fin.succ_ne_zero s (Fin.succ_injective _ (hu (h.trans hu1.symm)))⟩
        have he : u = Fin.cons i (Fin.cons j a) := by
          funext t
          refine Fin.cases hu0 (fun s ↦ ?_) t
          exact Fin.cases hu1 (fun _ ↦ rfl) s
        apply ahe342_permute_zero F w (Equiv.swap 1 t) z
        change F (wedgeForm u z) = 0
        rw [he]
        have hd := ((T.transpositionHomotopy_spec l i j hne hs).1 m b).2 a ha |>.2.2
        change (ahe342_valZero T) (D.hom (b+2) (b+1) (wedgeForm (Fin.cons i (Fin.cons j a)) z) J) = 0
        rw [hd]
        apply ahe342_wedge_val_zero T
        rw [← ahe342_valZero_apply]
        simp only [map_smul, map_add]
        have hVi : ahe342_valZero T (T.dividedDifference i j hne (T.aug_eq_of_swap l hs) (m i)) = 0 := hV _
        have hVj : ahe342_valZero T (T.dividedDifference i j hne (T.aug_eq_of_swap l hs) (m j)) = 0 := hV _
        rw [hVi, hVj]
        rw [mul_smul, ← MvPolynomial.algebraMap_eq, ahe342_h_kill T]
        simp only [smul_zero, add_zero]
    · let a := Fin.tail w
      have ha (s : Fin b) : a s ≠ i ∧ a s ≠ j :=
        ⟨fun h ↦ Fin.succ_ne_zero s (hw (h.trans h0.symm)), fun h ↦ hj ⟨s.succ, h⟩⟩
      have he : w = Fin.cons i a := by
        funext t
        exact Fin.cases h0 (fun _ ↦ rfl) t
      rw [he]
      change (ahe342_valZero T) (D.hom (b+1) b (wedgeForm (Fin.cons i a) z) J) = 0
      rw [(hf.2 a ha).1]
      apply ahe342_wedge_val_zero T
      rw [← ahe342_valZero_apply]
      rw [map_smul, show ahe342_valZero T (T.dividedDifference i j hne (T.aug_eq_of_swap l hs) (m i)) = 0 from hV _, smul_zero]
  · by_cases hj : ∃ k, v k = j
    · obtain ⟨k, hk⟩ := hj
      let w := v ∘ Equiv.swap 0 k
      have hw : Function.Injective w := hv.comp (Equiv.swap 0 k).injective
      have h0 : w 0 = j := (congrArg v (Equiv.swap_apply_left 0 k)).trans hk
      let a := Fin.tail w
      have ha (s : Fin b) : a s ≠ i ∧ a s ≠ j :=
        ⟨fun h ↦ hi ⟨Equiv.swap 0 k s.succ, h⟩, fun h ↦ Fin.succ_ne_zero s (hw (h.trans h0.symm))⟩
      apply ahe342_permute_zero F v (Equiv.swap 0 k) z
      have he : w = Fin.cons j a := by
        funext t
        exact Fin.cases h0 (fun _ ↦ rfl) t
      change F (wedgeForm w z) = 0
      rw [he]
      change (ahe342_valZero T) (D.hom (b+1) b (wedgeForm (Fin.cons j a) z) J) = 0
      rw [(hf.2 a ha).2.1]
      change ahe342_valZero T (-wedgeForm a _ J) = 0
      rw [map_neg]
      let p : A := MvPolynomial.monomial ((m.erase i).erase j) 1 * MvPolynomial.X i ^ m i
      let V := T.dividedDifference i j hne (T.aug_eq_of_swap l hs) (m j)
      have hz : (p • V).val 0 = 0 := by
        rw [← ahe342_valZero_apply, map_smul, ahe342_valZero_apply, hV, smul_zero]
      exact congrArg Neg.neg (ahe342_wedge_val_zero T a (p • V) hz J) |>.trans (neg_zero)
    · have ha (s : Fin (b+1)) : v s ≠ i ∧ v s ≠ j := ⟨fun h ↦ hi ⟨s,h⟩, fun h ↦ hj ⟨s,h⟩⟩
      change (ahe342_valZero T) (D.hom (b+1) b (wedgeForm v z) J) = 0
      rw [hf.1 v ha]
      exact map_zero _

private theorem ahe342_transposition_val_zero (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (a b : ℕ) (x : T.ordinaryComplex.X a) (J : Fin b ↪o Fin T.vars) :
    ((T.transpositionHomotopy l i j hne hs).hom a b x J).val 0 = 0 := by
  let D := T.transpositionHomotopy l i j hne hs
  by_cases h : a = b+1
  · subst a
    obtain ⟨r, hr⟩ := (T.transpositionHomotopy_spec l i j hne hs).2 (b+1) b 0
    let F : (Fin (b+1) ↪o Fin T.vars → H) →ₗ[S] Q :=
      ((ahe342_valZero T).restrictScalars S).comp ((LinearMap.proj J).comp (D.hom (b+1) b).hom)
    have hF : F = 0 := by
      apply ahe342_ordinary_dense_zero T (b+1) r
      · intro I m
        exact ahe342_monomial_val_zero T l i j hne hs b m I I.injective J
      · intro z hz
        exact hr z hz J
    exact DFunLike.congr_fun hF x
  · rw [D.zero a b (fun hrel ↦ h hrel.symm)]
    rfl
end

variable (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars)

/-- Paper: Complete Lemma A.3.6.8, p. 503. Clause c1. Every component of the completed
polynomial transposition homotopy is killed by the ordinary de Rham augmentation. -/
theorem transposition_augmentation_zero (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    let ε := globalEnvelopeCompletion T ≫ (forgetBase).map (globalEnvelopeAugmentation T)
    ∀ a b, (T.transpositionHomotopy l i j hne hs).hom a b ≫ ε.f b = 0 := by
  intro ε a b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (T.transpositionHomotopy l i j hne hs).hom a b x
  change (globalEnvelopeAugmentation T).f b ((globalEnvelopeCompletion T).f b y) = 0
  rw [globalEnvelopeCompletion_apply]
  exact ahe342_global_zero_at_level_zero T b y
    (fun J ↦ ahe342_transposition_val_zero T l i j hne hs a b x J)

section

private theorem ahe342_completed_homotopy_zero
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (a b : ℕ) :
    ADII.ToricPresentation.hCompletion.map ((T.transpositionHomotopy l i j hne hs).hom a b) ≫
      (globalEnvelopeAugmentation T).f b = 0 := by
  apply ahe342_hat_zero (N := (KaehlerDifferential.deRhamComplex ℤ R₀).X b)
  intro x
  let D := T.transpositionHomotopy l i j hne hs
  let ε := globalEnvelopeAugmentation T
  have h := congrArg (fun u ↦ u.hom x) (transposition_augmentation_zero T l i j hne hs a b)
  change ε.f b ((globalEnvelopeCompletion T).f b (D.hom a b x)) = 0 at h
  change ε.f b (AdicCompletion.map Ih (D.hom a b).hom
    (AdicCompletion.of Ih (T.ordinaryComplex.X a) x)) = 0
  exact (congrArg (ε.f b) (AdicCompletion.map_of Ih (D.hom a b).hom x)).trans
    ((congrArg (ε.f b) (globalEnvelopeCompletion_apply T b (D.hom a b x))).symm.trans h)

end

/-- Paper: Complete Lemma A.3.6.8, p. 503. The two completed endpoints have the same
ordinary de Rham augmentation. -/
theorem transposition_endpoint_augmentation (_hne : i ≠ j) (_hs : ∀ k, l.vars k = Equiv.swap i j k) :
    (hat).map (l.map ≫ T.k) ≫ globalEnvelopeAugmentation T =
      (hat).map T.k ≫ globalEnvelopeAugmentation T := by
  let : ADII.ToricPresentation.hCompletion.Additive := ahe342_completion_additive
  let D := ADII.ToricPresentation.hCompletion.mapHomotopy (T.transpositionHomotopy l i j _hne _hs)
  let H := D.compRight (globalEnvelopeAugmentation T)
  have hH : H.hom = 0 := funext fun a ↦ funext fun b ↦ ahe342_completed_homotopy_zero T l i j _hne _hs a b
  apply HomologicalComplex.hom_ext
  intro n
  simpa only [hH, map_zero, zero_add] using H.comm n

/-- Paper: Complete Lemma A.3.6.8, p. 503. Clause c3. The two named endpoints of the
transposition homotopy agree after localizing complexes over the ordinary de Rham
complex of the special fibre at the underlying quasi-isomorphisms. -/
theorem transposition_endpoints_localize (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    let ε := globalEnvelopeAugmentation T
    let weakEquivalences : MorphismProperty (Over DR[R₀]) := fun _ _ f ↦ QuasiIso f.left
    let P := Over.mk ((hat).map T.k ≫ ε)
    let K := Over.mk ε
    let f₀ : P ⟶ K := Over.homMk ((hat).map T.k) rfl
    let f₁ : P ⟶ K :=
      Over.homMk ((hat).map (l.map ≫ T.k)) (transposition_endpoint_augmentation T l i j hne hs)
    weakEquivalences.Q.map f₁ = weakEquivalences.Q.map f₀ := by
  intro ε weakEquivalences P K f₀ f₁
  let : ADII.ToricPresentation.hCompletion.Additive := ahe342_completion_additive
  let H := ADII.ToricPresentation.hCompletion.mapHomotopy (T.transpositionHomotopy l i j hne hs)
  exact ahe342_slice_equal f₁ f₀ H (ahe342_completed_homotopy_zero T l i j hne hs)

end Global

section Affine

variable {X : AffineChart} {T : FramedPresentation X.chart} {W : (fibre X).Etale}
local notation "A" => MvPolynomial (Fin T.vars) S

/-- Paper: Complete Lemma A.3.6.6, p. 502. On each exterior matrix entry and at each
cofinal envelope precision, the operator on the lifted algebra is the étale extension
of the operator on the ordinary polynomial completion. The two finite operators have
the same bound on their differential order and agree under scalar extension on
polynomials. The annihilation condition puts both operators over the same nilpotent
neighbourhood. Orders are expressed via commutators with the ambient ring actions,
which factor through the respective finite quotient rings. -/
@[expose] def IsAffineOperatorProlongation (L : AmbientLift T.toPolynomialPresentation W)
    {a b : ℕ} (f : T.ordinaryComplex.X a ⟶ T.complex.X b)
    (g : L.ordinaryComplex.X a ⟶ (L.complex T.regular).X b) : Prop :=
  ∀ (I : Fin a ↪o Fin T.vars) (J : Fin b ↪o Fin T.vars) (n : ℕ),
    let Q := T.data.mixedSpan ⧸ T.data.level (n + 1) (n + 1)
    let Q' := (L.B ⊗[A] T.data.mixedSpan) ⧸ L.levelModule n
    ∃ (r s : ℕ) (F : (A ⧸ T.ordinaryIdeal ^ (r + 1)) →ₗ[S] Q)
        (G : (L.B ⧸ (T.ordinaryIdeal.map L.polynomial) ^ (r + 1)) →ₗ[S] Q'),
      (∀ p ∈ T.ordinaryIdeal ^ (r + 1), ∀ v : Q, p • v = 0) ∧
      (∀ p ∈ (T.ordinaryIdeal.map L.polynomial) ^ (r + 1), ∀ v : Q', p • v = 0) ∧
      F.IsDifferentialOperatorOfOrderLE A s ∧ G.IsDifferentialOperatorOfOrderLE L.B s ∧
      (∀ z : AdicCompletion T.ordinaryIdeal A,
        F (AdicCompletion.evalₐ T.ordinaryIdeal (r + 1) z) =
          (f (fun K ↦ if K = I then z else 0) J).val n) ∧
      (∀ z : L.B, G (Ideal.Quotient.mk _ z) = (g (fun K ↦ if K = I then z else 0) J).val n) ∧
      ∀ (p : A) (v : T.data.mixedSpan),
        F (Ideal.Quotient.mk _ p) = (T.data.level (n + 1) (n + 1)).mkQ v →
          G (Ideal.Quotient.mk _ (L.polynomial p)) = (L.levelModule n).mkQ (1 ⊗ₜ[A] v)

/-- Paper: Complete Lemma A.3.6.6, p. 502. The cochain endpoints and homotopy
on a marked étale lift, specified by the finite-order extensions of all three
polynomial operators. -/
structure AffineTransposition (L : AmbientLift T.toPolynomialPresentation W)
    (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) where
  coefficient : L.ordinaryComplex ⟶ L.complex T.regular
  permuted : L.ordinaryComplex ⟶ L.complex T.regular
  homotopy : Homotopy permuted coefficient
  coefficient_prolongs : ∀ a, IsAffineOperatorProlongation L (T.k.f a) (coefficient.f a)
  permuted_prolongs : ∀ a, IsAffineOperatorProlongation L ((l.map ≫ T.k).f a) (permuted.f a)
  homotopy_prolongs : ∀ a b, IsAffineOperatorProlongation L
    ((T.transpositionHomotopy l i j hne hs).hom a b) (homotopy.hom a b)

end Affine

section Operators

private theorem ahe342_universal (C : Type) [CommRing C] [Algebra S C] (s : ℕ) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module S P) (_ : Module C P)
      (_ : IsScalarTower S C P) (D : C →ₗ[S] P),
      D.IsUniversalDifferentialOperatorOfOrderLE C s := by
  obtain ⟨P, ha, hm, hC, ht, D, hD, hu⟩ :=
    @LinearMap.exists_universal_isDifferentialOperatorOfOrderLE.{0,0,0,0} S C C _ _ _ _ _ _ _ s
  refine ⟨P, ha, hm, hC, ht, D, hD, ?_⟩
  intro N _ _ _ _ E hE
  obtain ⟨hinj, hrange⟩ := hu N
  have hmem : E ∈ Set.range (fun α : P →ₗ[C] N ↦ α.restrictScalars S ∘ₗ D) :=
    hrange.symm ▸ hE
  obtain ⟨α, hα⟩ := hmem
  refine ⟨α, fun m ↦ DFunLike.congr_fun hα m, fun β hβ ↦ hinj ?_⟩
  ext m
  exact (hβ m).trans (DFunLike.congr_fun hα m).symm

private theorem ahe342_etale_operator_zero {C B N : Type} [CommRing C] [CommRing B]
    [Algebra S C] [Algebra S B] [Algebra C B] [IsScalarTower S C B] [Algebra.FormallyEtale C B]
    [AddCommGroup N] [Module S N] [Module B N] [IsScalarTower S B N]
    (s : ℕ) (G : B →ₗ[S] N) (hG : G.IsDifferentialOperatorOfOrderLE B s)
    (hz : ∀ c : C, G (algebraMap C B c) = 0) : G = 0 := by
  obtain ⟨P, _, _, _, _, D, hD⟩ := ahe342_universal C s
  obtain ⟨P', _, _, _, _, D', hD'⟩ := ahe342_universal B s
  letI : Module C P' := Module.compHom P' (algebraMap C B)
  letI : IsScalarTower C B P' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : Module C N := Module.compHom N (algebraMap C B)
  letI : IsScalarTower C B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower S C P' := IsScalarTower.of_algebraMap_smul fun r p ↦ by
    rw [← IsScalarTower.algebraMap_smul B, ← IsScalarTower.algebraMap_apply S C B]
    exact IsScalarTower.algebraMap_smul B r p
  haveI : IsScalarTower S C N := IsScalarTower.of_algebraMap_smul fun r p ↦ by
    rw [← IsScalarTower.algebraMap_smul B, ← IsScalarTower.algebraMap_apply S C B]
    exact IsScalarTower.algebraMap_smul B r p
  obtain ⟨g, hg, hbase, _⟩ := hD.existsUnique_isBaseChange_of_formallyEtale s hD' (Algebra.linearMap C B)
    (IsBaseChange.linearMap C B)
  obtain ⟨α, hα, _⟩ := hD'.2 G hG
  have hcomp : (α.restrictScalars C) ∘ₗ g = 0 := by
    have hzero : (0 : C →ₗ[S] N).IsDifferentialOperatorOfOrderLE C s := LinearMap.zero_isDifferentialOperatorOfOrderLE s
    have huniq := hD.2 (0 : C →ₗ[S] N) hzero
    apply huniq.unique (fun c ↦ ?_) (fun c ↦ LinearMap.zero_apply _)
    change α (g (D c)) = 0
    rw [hg, hα]
    exact hz c
  have hα0 : α = 0 := by
    apply LinearMap.ext_on hbase.span_range_eq_top
    rintro _ ⟨p, rfl⟩
    exact DFunLike.congr_fun hcomp p
  ext b
  exact (hα b).symm.trans (DFunLike.congr_fun hα0 (D' b))

private theorem ahe342_order_descend {B C N : Type} [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] [Module B C] [IsScalarTower S B C]
    [AddCommGroup N] [Module S N] [Module B N] [IsScalarTower S B N]
    [Module C N] [IsScalarTower S C N]
    (ρ : B →+* C) (hρ : Function.Surjective ρ)
    (hC : ∀ (b : B) (c : C), b • c = ρ b • c)
    (hN : ∀ (b : B) (n : N), b • n = ρ b • n)
    (s : ℕ) (G : C →ₗ[S] N) (hG : G.IsDifferentialOperatorOfOrderLE B s) :
    G.IsDifferentialOperatorOfOrderLE C s := by
  induction s generalizing G with
  | zero =>
    intro c x
    obtain ⟨b, rfl⟩ := hρ c
    rw [← hC, ← hN]
    exact hG b x
  | succ s ih =>
    rw [LinearMap.isDifferentialOperatorOfOrderLE_succ_iff]
    intro c
    obtain ⟨b, rfl⟩ := hρ c
    have he : G.commSMul (ρ b) = G.commSMul b := by
      ext x
      simp only [LinearMap.commSMul_apply, ← hC, ← hN]
    rw [he]
    exact ih _ (hG b)

end Operators

section AffineVal
variable {X : AffineChart} (T : FramedPresentation X.chart)
    {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
local notation "A" => MvPolynomial (Fin T.vars) S
local notation "H" => AdicCompletion T.ordinaryIdeal A
local notation "Q" => T.data.mixedSpan ⧸ T.data.level 1 1
local notation "Q'" => (L.B ⊗[A] T.data.mixedSpan) ⧸ L.levelModule 0

private theorem ahe342_affine_entry_zero
    {a b : ℕ} (f : T.ordinaryComplex.X a ⟶ T.complex.X b)
    (g : L.ordinaryComplex.X a ⟶ (L.complex T.regular).X b)
    (hg : IsAffineOperatorProlongation L f g)
    (hf0 : ∀ x : T.ordinaryComplex.X a, ∀ J, (f x J).val 0 = 0)
    (I : Fin a ↪o Fin T.vars) (J : Fin b ↪o Fin T.vars) (z : L.B) :
    (g (fun K ↦ if K = I then z else 0) J).val 0 = 0 := by
  obtain ⟨r,s,F,G,_,hann,_,hG,hF,hGval,hcompat⟩ := hg I J 0
  let C := A ⧸ T.ordinaryIdeal ^ (r+1)
  let B := L.B ⧸ (T.ordinaryIdeal.map L.polynomial) ^ (r+1)
  have hFzero (p : A) : F (Ideal.Quotient.mk _ p) = 0 := by
    rw [← AdicCompletion.evalₐ_of T.ordinaryIdeal (r+1) p, hF]
    exact hf0 _ J
  have hGzero (p : A) : G (Ideal.Quotient.mk _ (L.polynomial p)) = 0 := by
    have he := hcompat p 0 ((hFzero p).trans (map_zero _).symm)
    rw [TensorProduct.tmul_zero, map_zero] at he
    exact he
  letI : Algebra C B := (L.level r).toAlgebra
  haveI : IsScalarTower S C B := IsScalarTower.of_algebraMap_eq fun q ↦ by
    exact ((L.spec r (algebraMap S A q)).trans (congrArg (Ideal.Quotient.mk _) (L.polynomial.commutes q))).symm
  haveI : Algebra.Etale C B := (RingHom.etale_algebraMap).mp (L.etale r)
  have htor : Module.IsTorsionBySet L.B Q' ((T.ordinaryIdeal.map L.polynomial) ^ (r+1) : Ideal L.B) :=
    fun x q ↦ hann q q.property x
  letI : Module B Q' := htor.module
  letI : IsScalarTower S B Q' := htor.isScalarTower
  have hord : G.IsDifferentialOperatorOfOrderLE B s :=
    ahe342_order_descend (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      (fun b c ↦ rfl) (fun b u ↦ (htor.mk_smul b u).symm) s G hG
  have hG' : G = 0 := ahe342_etale_operator_zero (C := C) (B := B) s G hord fun c ↦ by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := T.ordinaryIdeal ^ (r+1)) c
    rw [← hp]
    change G (L.level r (Ideal.Quotient.mk _ p)) = 0
    rw [L.spec]
    exact hGzero p
  exact (hGval z).symm.trans (DFunLike.congr_fun hG' (Ideal.Quotient.mk _ z))

private theorem ahe342_affine_val_zero
    {a b : ℕ} (f : T.ordinaryComplex.X a ⟶ T.complex.X b)
    (g : L.ordinaryComplex.X a ⟶ (L.complex T.regular).X b)
    (hg : IsAffineOperatorProlongation L f g)
    (hf0 : ∀ x : T.ordinaryComplex.X a, ∀ J, (f x J).val 0 = 0)
    (x : L.ordinaryComplex.X a) (J : Fin b ↪o Fin T.vars) :
    (g x J).val 0 = 0 := by
  let F : (Fin a ↪o Fin T.vars → L.B) →ₗ[S] Q' :=
    { toFun := fun x ↦ (g x J).val 0
      map_add' := fun x y ↦ congrArg (fun z : (L.complex T.regular).X b ↦ (z J).val 0)
        (g.hom.map_add x y)
      map_smul' := fun c x ↦ congrArg (fun z : (L.complex T.regular).X b ↦ (z J).val 0)
        (g.hom.map_smul c x) }
  change F x = 0
  rw [← LinearMap.sum_single_apply (fun _ : Fin a ↪o Fin T.vars ↦ L.B) x, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have h : Pi.single I (x I) = fun K ↦ if K = I then x I else 0 := by
    funext K
    by_cases h : K = I
    · subst K
      rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h, ite_eq_right h]
  rw [h]
  exact ahe342_affine_entry_zero T L f g hg hf0 I J (x I)
end AffineVal

section AffineAug
open scoped Pointwise
variable {X : AffineChart} (T : FramedPresentation X.chart)
    {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
local notation "A" => MvPolynomial (Fin T.vars) S
local notation "M" => L.B ⊗[A] T.data.mixedSpan

private def ahe342_affineToCompleted : M →ₗ[L.B] L.coefficients :=
  LinearMap.codRestrict _ (LinearMap.pi fun n ↦ (L.levelModule n).mkQ) (fun _ _ ↦ rfl)

private theorem ahe342_tensor_level_zero
    {N : Type} [AddCommGroup N] [Module S N] (G : M →ₗ[S] N)
    (hg : ∀ (b : L.B) ν, ν ≠ 0 → G (b ⊗ₜ[A] T.data.generator ν) = 0)
    (hh : ∀ z : N, ADII.h • z = 0)
    (v : M) (hv : v ∈ L.levelModule 0) : G v = 0 := by
  have ht : ∀ v ∈ T.data.tail 1, ∀ b : L.B, G (b ⊗ₜ[A] v) = 0 := by
    intro v hv
    rw [Presentation.tail] at hv
    refine Submodule.span_induction (p := fun v _ ↦ ∀ b : L.B, G (b ⊗ₜ[A] v) = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨ν, hν, rfl⟩ b
      apply hg b ν
      intro h
      subst ν
      have hpos : 1 ≤ ∑ i, (0 : Fin T.data.arity → ℕ) i := hν
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hpos
      omega
    · intro b
      rw [TensorProduct.tmul_zero, map_zero]
    · intro u v _ _ hu hv b
      rw [TensorProduct.tmul_add, map_add, hu, hv, add_zero]
    · intro a v _ hv b
      rw [TensorProduct.tmul_smul]
      exact hv (a • b)
  have hz (b : L.B) (v : T.data.mixedSpan) (hv : v ∈ T.data.level 1 1) :
      G (b ⊗ₜ[A] v) = 0 := by
    rw [Presentation.level, pow_one] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨w', hw', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    rw [TensorProduct.tmul_add, map_add]
    have h1 : G (b ⊗ₜ[A] ((algebraMap S A ADII.h) • u')) = 0 := by
      have he : b ⊗ₜ[A] ((algebraMap S A ADII.h) • u') =
          ADII.h • (b ⊗ₜ[A] u') := by
        exact (congrArg (fun u : T.data.mixedSpan ↦ b ⊗ₜ[A] u)
          (IsScalarTower.algebraMap_smul A ADII.h u')).trans (TensorProduct.tmul_smul ADII.h b u')
      exact (congrArg G he).trans ((map_smul G _ _).trans (hh _))
    have h2 := ht _ (Submodule.smul_mem (T.data.tail 1) (algebraMap S A (ADII.d 1)) hw') b
    rw [h1, h2, add_zero]
  change v ∈ LinearMap.range ((T.data.level 1 1).subtype.baseChange L.B) at hv
  obtain ⟨z, rfl⟩ := hv
  refine TensorProduct.inductionOn
    (motive := fun z ↦ G ((T.data.level 1 1).subtype.baseChange L.B z) = 0) z ?_ ?_
  · intro b v
    exact hz b v v.property
  · intro u v hu hv
    rw [map_add, map_add, hu, hv, add_zero]

private theorem ahe342_affine_aug_density
    (r k : ℕ) {N : Type} [AddCommGroup N] [Module S N]
    (F : (Fin r ↪o Fin T.vars → L.coefficients) →ₗ[S] N)
    (hF : ∀ (J : Fin r ↪o Fin T.vars) (b : L.B) ν, ν ≠ 0 →
      F (Pi.single J (L.elementary b (T.data.generator ν))) = 0)
    (hh : ∀ z : N, ADII.h • z = 0)
    (hc : ∀ x, (∀ J, (x J).val k = 0) → F x = 0)
    (x : Fin r ↪o Fin T.vars → L.coefficients) (hx : ∀ J, (x J).val 0 = 0) :
    F x = 0 := by
  have hs (J : Fin r ↪o Fin T.vars) (v : M) (hv : v ∈ L.levelModule 0) :
      F (Pi.single J (ahe342_affineToCompleted T L v)) = 0 := by
    let G := F.comp ((LinearMap.single S (fun _ : Fin r ↪o Fin T.vars ↦ L.coefficients) J).comp
      ((ahe342_affineToCompleted T L).restrictScalars S))
    exact ahe342_tensor_level_zero T L G (hF J) hh v hv
  choose v hv using fun J : Fin r ↪o Fin T.vars ↦
    (L.levelModule k).mkQ_surjective ((x J).val k)
  let y : Fin r ↪o Fin T.vars → L.coefficients := fun J ↦ ahe342_affineToCompleted T L (v J)
  have hy0 (J : Fin r ↪o Fin T.vars) : v J ∈ L.levelModule 0 := by
    have hrec (m : ℕ) :
        (L.levelModule m).mkQ (v J) = (x J).val m →
          (L.levelModule 0).mkQ (v J) = (x J).val 0 := by
      induction m with
      | zero => exact id
      | succ m ih =>
        intro hm
        apply ih
        exact (congrArg (Submodule.factor (L.level_anti (Nat.le_succ m))) hm).trans ((x J).property m)
    exact (Submodule.Quotient.mk_eq_zero _).mp ((hrec k (hv J)).trans (hx J))
  have hy : F y = 0 := by
    have he := LinearMap.sum_single_apply (fun _ : Fin r ↪o Fin T.vars ↦ L.coefficients) y
    exact (congrArg F he.symm).trans ((map_sum F _ _).trans (Finset.sum_eq_zero fun J _ ↦ hs J (v J) (hy0 J)))
  have hz : F (x - y) = 0 := hc _ fun J ↦ sub_eq_zero.mpr (hv J).symm
  rw [map_sub, hy, sub_zero] at hz
  exact hz

end AffineAug


section Sheaf

variable {X : AffineChart} {Ω : OrdinaryForms (fibre X)} {T : FramedPresentation X.chart}
local notation "SpecEt" => Scheme.AffineEtale.Spec (fibre X)
local notation "Lift[" V "]" =>
  AmbientLift T.toPolynomialPresentation (Functor.obj (Scheme.AffineEtale.Spec (fibre X)) V)

/-- Paper: Complete Lemma A.3.6.6, p. 502. The restriction law for the ordinary
Jackson source on the affine basis. The map of ambient lifts is over the polynomial
ring and induces the given restriction on the marked residue algebras. -/
@[expose] def AgreesOnOrdinaryRestrictions
    {P : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℕ}
    (sourceIso : ∀ (V : (fibre X).AffineEtale) (L : Lift[V]),
      (hat).obj L.ordinaryComplex ≅ (eval ((SpecEt).obj V)).obj P) : Prop :=
  ∀ (V W : (fibre X).AffineEtale) (u : V ⟶ W) (L : Lift[W]) (L' : Lift[V]),
    ∃ φ : L.B →ₐ[S] L'.B,
      (∀ p, φ (L.polynomial p) = L'.polynomial p) ∧
      (∀ z, L'.residue V (φ z) = u.left.unop.hom (L.residue W z)) ∧
      ∀ r (x : L.ordinaryComplex.X r),
        (P.X r).obj.map ((SpecEt).map u).op
            ((sourceIso W L).hom.f r (AdicCompletion.of Ih (L.ordinaryComplex.X r) x)) =
          (sourceIso V L').hom.f r (AdicCompletion.of Ih (L'.ordinaryComplex.X r) (fun J ↦ φ (x J)))

/-- Paper: Complete Lemma A.3.6.6, p. 502. The prolongation on the small étale site,
with affine sections identified with the finite-order extension. The target uses
the same affine isomorphisms as the de Rham augmentation of the sheaf envelope. -/
structure SheafTransposition (K : SheafEnvelope T.toPolynomialPresentation T.regular Ω)
    (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
    (i j : Fin T.vars) (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) where
  source : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℕ
  sourceIso : ∀ (V : (fibre X).AffineEtale) (L : Lift[V]),
    (hat).obj L.ordinaryComplex ≅ (eval ((SpecEt).obj V)).obj source
  source_natural : AgreesOnOrdinaryRestrictions sourceIso
  coefficient : source ⟶ K.object.left
  permuted : source ⟶ K.object.left
  homotopy : Homotopy permuted coefficient
  atAffine : ∀ (V : (fibre X).AffineEtale) (L : Lift[V]), AffineTransposition L l i j hne hs
  coefficient_atAffine : ∀ V L, (sourceIso V L).hom ≫ (eval ((SpecEt).obj V)).map coefficient =
    (hat).map (atAffine V L).coefficient ≫ (K.affine V L).hom
  permuted_atAffine : ∀ V L, (sourceIso V L).hom ≫ (eval ((SpecEt).obj V)).map permuted =
    (hat).map (atAffine V L).permuted ≫ (K.affine V L).hom
  homotopy_atAffine : ∀ V L a b, (sourceIso V L).hom.f a ≫
    ((sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)).obj (op ((SpecEt).obj V))).map
      (homotopy.hom a b) =
    ADII.ToricPresentation.hCompletion.map ((atAffine V L).homotopy.hom a b) ≫ (K.affine V L).hom.f b

variable (K : SheafEnvelope T.toPolynomialPresentation T.regular Ω)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars)

/-- Paper: Complete Lemma A.3.6.6, p. 502. The finite-order prolongations on the
affine basis assemble into the sheaf homotopy. -/
theorem sheafTransposition_nonempty (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k) :
    Nonempty (SheafTransposition K l i j hne hs) := by sorry

section

private theorem ahe342_affine_augmentation_zero (hne : i ≠ j)
    (hs : ∀ k, l.vars k = Equiv.swap i j k) (D : SheafTransposition K l i j hne hs)
    (V : (fibre X).AffineEtale) (L : Lift[V]) (a b : ℕ) :
      ADII.ToricPresentation.hCompletion.map ((D.atAffine V L).homotopy.hom a b) ≫
        ((K.affine V L).hom ≫ (eval ((SpecEt).obj V)).map K.object.hom ≫ (Ω.atAffine V).hom).f b = 0 := by
  let N₀ := (KaehlerDifferential.deRhamComplex ℤ V.left.unop).X b
  let N := (ModuleCat.restrictScalars ADII.completedBaseAug).obj N₀
  let aug := ((K.affine V L).hom ≫ (eval ((SpecEt).obj V)).map K.object.hom ≫ (Ω.atAffine V).hom).f b
  let g := (D.atAffine V L).homotopy.hom a b
  apply ahe342_hat_zero (N := N₀)
  intro x
  change aug (AdicCompletion.map Ih g.hom (AdicCompletion.of Ih (L.ordinaryComplex.X a) x)) = 0
  rw [AdicCompletion.map_of]
  let F := ((ModuleCat.restrictScalars (algebraMap S Sh)).map aug).hom.comp
    (sw332_82_completionUnit ((L.complex T.regular).X b)).hom
  change F (g x) = 0
  obtain ⟨⟨e, he, hval⟩, hc⟩ := K.reduces V L
  obtain ⟨k, hk⟩ := hc b
  apply ahe342_affine_aug_density T L b k F
  · intro J c ν hν
    rw [ahe342_single_eq]
    exact (hval b J c ν).trans (ite_eq_right hν)
  · intro z
    exact (ModuleCat.restrictScalars.smul_def (algebraMap S Sh) ADII.h (M := N) z).trans
      ((ModuleCat.restrictScalars.smul_def ADII.completedBaseAug (algebraMap S Sh ADII.h) (M := N₀) z).trans
        ((congrArg (· • (z : N₀)) ahe342_aug_h).trans (zero_smul _ _)))
  · exact hk
  · exact ahe342_affine_val_zero T L ((T.transpositionHomotopy l i j hne hs).hom a b) g
      ((D.atAffine V L).homotopy_prolongs a b)
      (fun y J ↦ ahe342_transposition_val_zero T l i j hne hs a b y J) x

private theorem ahe342_affine_detect_zero {Z : Scheme.{0}} {A B : Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)}
    (f : A ⟶ B) (hf : ∀ V : Z.AffineEtale, f.hom.app (op ((Scheme.AffineEtale.Spec Z).obj V)) = 0) : f = 0 := by
  let F := (Scheme.AffineEtale.sheafEquiv Z (ModuleCat.{0} Sh)).inverse
  apply F.map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact hf V.unop

private theorem ahe342_extend_affine_vanishing (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (D : SheafTransposition K l i j hne hs)
    (h : ∀ (V : (fibre X).AffineEtale) (L : Lift[V]) a b,
      ADII.ToricPresentation.hCompletion.map ((D.atAffine V L).homotopy.hom a b) ≫
        ((K.affine V L).hom ≫ (eval ((SpecEt).obj V)).map K.object.hom ≫ (Ω.atAffine V).hom).f b = 0) :
    ∀ (W : (fibre X).Etale) a b,
      ((sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)).obj (op W)).map
        (D.homotopy.hom a b) ≫ ((eval W).map K.object.hom).f b = 0 := by
  intro W a b
  have hz : D.homotopy.hom a b ≫ K.object.hom.f b = 0 := by
    apply ahe342_affine_detect_zero
    intro V
    obtain ⟨L⟩ := exists_ambientLift T.toPolynomialPresentation V
    have hV := h V L a b
    simp only [HomologicalComplex.comp_f, ← Category.assoc, ← D.homotopy_atAffine V L a b] at hV
    let F := (sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)).obj (op ((SpecEt).obj V))
    let u := (D.sourceIso V L).hom.f a
    let v := F.map (D.homotopy.hom a b)
    let w := ((eval ((SpecEt).obj V)).map K.object.hom).f b
    let t := (Ω.atAffine V).hom.f b
    have he : ((u ≫ v) ≫ w) ≫ t = 0 := hV
    have ha : u ≫ ((v ≫ w) ≫ t) = ((u ≫ v) ≫ w) ≫ t :=
      (Category.assoc u (v ≫ w) t).symm.trans (congrArg (· ≫ t) (Category.assoc u v w).symm)
    have hV' : (v ≫ w) ≫ t = 0 := by
      apply (cancel_epi u).mp
      exact ha.trans (he.trans Limits.comp_zero.symm)
    have hV'' : v ≫ w = 0 := by
      apply (cancel_mono t).mp
      exact hV'.trans Limits.zero_comp.symm
    change F.map (D.homotopy.hom a b ≫ K.object.hom.f b) = 0
    exact (F.map_comp _ _).trans hV''
  exact (congrArg (((sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)).obj (op W)).map) hz).trans
    (Functor.map_zero _ _ _)

end

/-- Paper: Complete Lemma A.3.6.8, p. 503. Clause c2. The étale prolongation of
the polynomial homotopy is killed by the ordinary de Rham augmentation on every
object of the small étale site. -/
theorem prolongation_augmentation_zero (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (D : SheafTransposition K l i j hne hs) :
    (∀ (V : (fibre X).AffineEtale) (L : Lift[V]) a b,
      ADII.ToricPresentation.hCompletion.map ((D.atAffine V L).homotopy.hom a b) ≫
        ((K.affine V L).hom ≫ (eval ((SpecEt).obj V)).map K.object.hom ≫ (Ω.atAffine V).hom).f b = 0) ∧
    ∀ (W : (fibre X).Etale) a b,
      ((sheafSections (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)).obj (op W)).map
        (D.homotopy.hom a b) ≫ ((eval W).map K.object.hom).f b = 0 := by
  exact ⟨ahe342_affine_augmentation_zero K l i j hne hs D,
    ahe342_extend_affine_vanishing K l i j hne hs D (ahe342_affine_augmentation_zero K l i j hne hs D)⟩

end Sheaf

section WitnessProof

open Limits HomologicalComplex
open scoped Pointwise

section Witness
variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars)
local notation "A" => MvPolynomial (Fin T.vars) S

private theorem ahe342_w_value (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (I : Fin 1 ↪o Fin T.vars) (hI : I 0 = i) (J : Fin 0 ↪o Fin T.vars) :
    (T.transpositionHomotopy l i j hne hs).hom 1 0
      (fun K ↦ @ite _ (K = I) (Classical.propDecidable _) 1 0) J =
      T.coeff (MvPolynomial.X j - MvPolynomial.X i) := by
  have hv : Fin.cons i (J : Fin 0 → Fin T.vars) = I := by
    funext k
    exact Fin.cases (by rw [Fin.cons_zero, hI]) (fun t ↦ Fin.elim0 t) k
  have hvalue := ((T.transpositionHomotopy_spec l i j hne hs).1 0 0).2
    (J : Fin 0 → Fin T.vars) (fun k ↦ Fin.elim0 k) |>.1
  have hq : ADII.qInt 1 = 1 := by
    simp only [ADII.qInt_eq_sum, Finset.range_one, Finset.sum_singleton, pow_zero]
  have hd := T.dividedDifference_spec i j hne (T.aug_eq_of_swap l hs) 0
  simp only [Nat.zero_add, hq, one_smul, pow_one] at hd
  simp only [hv, MvPolynomial.monomial_zero', map_one, wedgeForm_orderEmb,
    Finsupp.erase_zero, Finsupp.zero_apply, pow_zero, mul_one, one_smul] at hvalue
  exact (congrFun hvalue J).trans ((ite_eq_left rfl).trans hd)

private theorem ahe342_w_affine_value {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (D : AffineTransposition L l i j hne hs)
    (I : Fin 1 ↪o Fin T.vars) (hI : I 0 = i) (J : Fin 0 ↪o Fin T.vars) :
    D.homotopy.hom 1 0 (fun K ↦ @ite _ (K = I) (Classical.propDecidable _) 1 0) J =
      L.elementary (L.polynomial (MvPolynomial.X j - MvPolynomial.X i)) (T.data.generator 0) := by
  apply Subtype.ext
  funext n
  obtain ⟨r, s, F, G, -, -, -, -, hF, hD, hG⟩ := D.homotopy_prolongs 1 0 I J n
  let p : A := MvPolynomial.X j - MvPolynomial.X i
  let v := T.data.generator (fun _ ↦ 0)
  have hx : F (Ideal.Quotient.mk _ 1) = (T.data.level (n+1) (n+1)).mkQ (p • v) := by
    have h := (hF 1).trans (congrArg (fun x : T.data.completedModule ↦ x.val n)
      (ahe342_w_value T l i j hne hs I hI J))
    have h' : F 1 = (T.coeff p).val n := by simpa only [map_one] using h
    exact h'.trans (by rfl)
  have he := hG 1 (p • v) hx
  refine (hD 1).symm.trans ?_
  rw [map_one] at he
  refine (show G (Ideal.Quotient.mk _ (1 : L.B)) = (L.levelModule n).mkQ (1 ⊗ₜ[A] (p • v)) from he).trans ?_
  rw [TensorProduct.tmul_smul]
  change (L.levelModule n).mkQ ((p • (1 : L.B)) ⊗ₜ[A] v) = _
  rw [Algebra.smul_def, mul_one]
  rfl

end Witness

section Separated
variable {X : AffineChart} (T : FramedPresentation X.chart) {W : (fibre X).Etale}
    (L : AmbientLift T.toPolynomialPresentation W)
local notation "A" => MvPolynomial (Fin T.vars) S

private theorem ahe342_w_level_zero (n : ℕ) (v : L.B ⊗[A] T.data.mixedSpan) :
    (L.levelModule n).mkQ (ADII.h^(n+1) • v) = 0 := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
  | tmul b v =>
    have hv : (algebraMap S A ADII.h ^ (n+1)) • v ∈ T.data.level (n+1) (n+1) :=
      Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    rw [← IsScalarTower.algebraMap_smul A, map_pow, ← TensorProduct.tmul_smul]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.tmul_mem_baseChange_of_mem b hv)

private theorem ahe342_w_of_zero (r : ℕ) (x : (L.complex T.regular).X r)
    (hx : AdicCompletion.of Ih ((L.complex T.regular).X r) x = 0) : x = 0 := by
  funext J
  apply Subtype.ext
  funext n
  have he := congrArg (fun z : AdicCompletion Ih ((L.complex T.regular).X r) ↦ z.val (n+1)) hx
  have hm : x ∈ (Ih^(n+1) • ⊤ : Submodule S ((L.complex T.regular).X r)) :=
    (Submodule.Quotient.mk_eq_zero _).mp he
  have hI : Ih ^ (n+1) = Ideal.span {ADII.h ^ (n+1)} := Ideal.span_singleton_pow _ _
  rw [hI, Submodule.ideal_span_singleton_smul] at hm
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  have hJ := congrArg (fun z : (L.complex T.regular).X r ↦ (z J).val n) hy.symm
  obtain ⟨v, hv⟩ := (L.levelModule n).mkQ_surjective ((y J).val n)
  have hsmul : ((ADII.h^(n+1) : S) • y J).val n = (L.levelModule n).mkQ (ADII.h^(n+1) • v) := by
    change (ADII.h^(n+1) : S) • (y J).val n = _
    rw [← hv]
    rfl
  exact hJ.trans (hsmul.trans (ahe342_w_level_zero T L n v))

end Separated
section WitnessEndpoints
variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars) {W : (fibre X).Etale} (L : AmbientLift T.toPolynomialPresentation W)
local notation "A" => MvPolynomial (Fin T.vars) S

private theorem ahe342_w_endpoint_value {a b : ℕ} (f : T.ordinaryComplex.X a ⟶ T.complex.X b)
    (g : L.ordinaryComplex.X a ⟶ (L.complex T.regular).X b)
    (hg : IsAffineOperatorProlongation L f g)
    (I : Fin a ↪o Fin T.vars) (J : Fin b ↪o Fin T.vars) (p q : A)
    (hp : f (fun K ↦ if K = I then algebraMap A (AdicCompletion T.ordinaryIdeal A) p else 0) J = T.coeff q) :
    g (fun K ↦ if K = I then L.polynomial p else 0) J = L.elementary (L.polynomial q) (T.data.generator 0) := by
  apply Subtype.ext
  funext n
  obtain ⟨r,s,F,G,-,-,-,-,hF,hD,hG⟩ := hg I J n
  let v := T.data.generator (fun _ ↦ 0)
  have he : F (Ideal.Quotient.mk _ p) = (T.data.level (n+1) (n+1)).mkQ (q • v) :=
    (congrArg F (AdicCompletion.evalₐ_of T.ordinaryIdeal (r+1) p).symm).trans
      ((hF (algebraMap A (AdicCompletion T.ordinaryIdeal A) p)).trans
        ((congrArg (fun x : T.data.completedModule ↦ x.val n) hp).trans (by rfl)))
  refine (hD (L.polynomial p)).symm.trans ((hG p (q • v) he).trans ?_)
  rw [TensorProduct.tmul_smul]
  change (L.levelModule n).mkQ ((q • (1 : L.B)) ⊗ₜ[A] v) = _
  rw [Algebra.smul_def, mul_one]
  rfl

private theorem ahe342_w_poly_endpoints (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (J : Fin 0 ↪o Fin T.vars) :
    let z : T.ordinaryComplex.X 0 := fun _ ↦ algebraMap A (AdicCompletion T.ordinaryIdeal A) (MvPolynomial.X i)
    ((l.map ≫ T.k).f 0 z J = T.coeff (MvPolynomial.X j)) ∧
    (T.k.f 0 z J = T.coeff (MvPolynomial.X i)) := by
  intro z
  have hz : z = fun K ↦ if K = J then algebraMap A (AdicCompletion T.ordinaryIdeal A) (MvPolynomial.X i) else 0 := by
    funext K
    rw [ite_eq_left ((DFunLike.ext _ _ (fun t ↦ Fin.elim0 t) : K = J))]
  constructor
  · rw [HomologicalComplex.comp_f]
    change T.k.f 0 (l.map.f 0 z) J = _
    rw [T.ordinary_maps_spec.2.2, hz, l.map_apply, Matrix.det_fin_zero, one_smul]
    have he : l.ordinaryMap (algebraMap A (AdicCompletion T.ordinaryIdeal A) (MvPolynomial.X i)) =
        algebraMap A (AdicCompletion T.ordinaryIdeal A) (MvPolynomial.X j) := by
      rw [ParameterLift.ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        MvPolynomial.rename_X, hs, Equiv.swap_apply_left]
    rw [he, T.ordinary_maps_spec.1]
  · rw [T.ordinary_maps_spec.2.2, T.ordinary_maps_spec.1]

private theorem ahe342_w_partial_or (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (hvars : T.vars = 2) (D : AffineTransposition L l i j hne hs)
    (hv : L.elementary (L.polynomial (MvPolynomial.X j - MvPolynomial.X i)) (T.data.generator 0) ≠ 0) :
    L.ordinaryPartial i ≠ 0 ∨ L.ordinaryPartial j ≠ 0 := by
  by_contra! h
  have hall (k : Fin T.vars) : L.ordinaryPartial k = 0 := by
    have hk : k = i ∨ k = j := by
      by_contra! hne'
      have hc : ({i, j, k} : Finset (Fin T.vars)).card = 3 := by simp [hne, hne', Ne.symm hne'.1, Ne.symm hne'.2]
      have := Finset.card_le_univ ({i,j,k} : Finset (Fin T.vars))
      rw [hc, Fintype.card_fin, hvars] at this
      omega
    exact hk.elim (fun e ↦ e ▸ h.1) (fun e ↦ e ▸ h.2)
  have hd : L.ordinaryComplex.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    change ADII.jacksonDifferential L.ordinaryPartial 0 = 0
    simp only [ADII.jacksonDifferential, hall, LinearMap.zero_comp, smul_zero, Finset.sum_const_zero, LinearMap.pi_zero]
  let J : Fin 0 ↪o Fin T.vars := Fin.castLEOrderEmb (Nat.zero_le _)
  have hp := ahe342_w_poly_endpoints T l i j hs J
  have hz (p : A) : (fun _ : Fin 0 ↪o Fin T.vars ↦ algebraMap A (AdicCompletion T.ordinaryIdeal A) p) =
      fun K ↦ if K = J then algebraMap A (AdicCompletion T.ordinaryIdeal A) p else 0 := by
    funext K
    rw [ite_eq_left ((DFunLike.ext _ _ (fun t ↦ Fin.elim0 t) : K = J))]
  have hcoeff := ahe342_w_endpoint_value T L (T.k.f 0) (D.coefficient.f 0) (D.coefficient_prolongs 0) J J
    (MvPolynomial.X i) (MvPolynomial.X i) ((congrArg (fun z : T.ordinaryComplex.X 0 ↦ T.k.f 0 z J) (hz _).symm).trans hp.2)
  have hperm := ahe342_w_endpoint_value T L ((l.map ≫ T.k).f 0) (D.permuted.f 0) (D.permuted_prolongs 0) J J
    (MvPolynomial.X i) (MvPolynomial.X j) ((congrArg (fun z : T.ordinaryComplex.X 0 ↦ (l.map ≫ T.k).f 0 z J) (hz _).symm).trans hp.1)
  have hc := D.homotopy.comm 0
  simp only [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, hd, zero_comp, zero_add] at hc
  have he := congrArg (fun f : L.ordinaryComplex.X 0 ⟶ (L.complex T.regular).X 0 ↦ f
    (fun K ↦ if K = J then L.polynomial (MvPolynomial.X i) else 0) J) hc
  have hE := hperm.symm.trans (he.trans hcoeff)
  apply hv
  apply Subtype.ext
  funext n
  have h0 := congrArg (fun z : L.coefficients ↦ z.val n) hE
  change (L.levelModule n).mkQ (L.polynomial (MvPolynomial.X j - MvPolynomial.X i) ⊗ₜ[A] T.data.generator 0) = 0
  rw [map_sub, TensorProduct.sub_tmul, map_sub]
  exact sub_eq_zero.mpr h0

end WitnessEndpoints
section Finish
variable {X : AffineChart} (T : FramedPresentation X.chart)
  (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
  (i j : Fin T.vars) {Ω : OrdinaryForms (fibre X)}
  (K : SheafEnvelope T.toPolynomialPresentation T.regular Ω) (V : (fibre X).AffineEtale)
  (L : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V))
local notation "A" => MvPolynomial (Fin T.vars) S
local notation "R₀" => X.ring ⧸ hIdeal X.ring

private theorem ahe342_w_finish [Nontrivial R₀] [Nontrivial V.left.unop]
    (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
    (D : SheafTransposition K l i j hne hs)
    (hglob : T.coeff (MvPolynomial.X j - MvPolynomial.X i) ≠ 0)
    (hloc : L.elementary (L.polynomial (MvPolynomial.X j - MvPolynomial.X i)) (T.data.generator 0) ≠ 0) :
    (globalEnvelopeAugmentation T).f 0 ≠ 0 ∧
    ADII.ToricPresentation.hCompletion.map ((T.transpositionHomotopy l i j hne hs).hom 1 0) ≠ 0 ∧
    (hat).map (l.map ≫ T.k) ≠ (hat).map T.k ∧
    ADII.ToricPresentation.hCompletion.map ((D.atAffine V L).homotopy.hom 1 0) ≠ 0 ∧
    ((eval ((Scheme.AffineEtale.Spec _).obj V)).map K.object.hom).f 0 ≠ 0 := by
  let J : Fin 0 ↪o Fin T.vars := Fin.castLEOrderEmb (Nat.zero_le _)
  let I : Fin 1 ↪o Fin T.vars := OrderEmbedding.ofStrictMono (fun _ ↦ i)
    (fun a b hab ↦ False.elim ((ne_of_lt hab) (Subsingleton.elim a b)))
  have : IsIso (globalEnvelopeCompletion T) := globalEnvelopeCompletion_isIso T
  have hc : Function.Injective ((globalEnvelopeCompletion T).f 0) :=
    ((ConcreteCategory.isIso_iff_bijective ((globalEnvelopeCompletion T).f 0)).mp inferInstance).1
  have hI : Function.Injective (AdicCompletion.of Ih (T.complex.X 0)) := by
    intro x y hxy
    apply hc
    exact ((globalEnvelopeCompletion_apply T 0 x).trans hxy).trans
      (globalEnvelopeCompletion_apply T 0 y).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hzero
    have hx := (globalEnvelopeAugmentation_spec T).1 0 J 1 0
    rw [hzero] at hx
    change (0 : ⋀[R₀]^0 (KaehlerDifferential ℤ R₀)) =
      (if (0 : Fin T.data.arity → ℕ) = 0 then
        Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε 1) • exteriorPower.ιMulti R₀ 0
          (fun k ↦ KaehlerDifferential.D ℤ R₀ (Ideal.Quotient.mk (hIdeal X.ring)
            (T.data.ε (MvPolynomial.X (J k))))) else 0) at hx
    have he : (0 : ⋀[R₀]^0 (KaehlerDifferential ℤ R₀)) = exteriorPower.ιMulti R₀ 0
        (fun k ↦ KaehlerDifferential.D ℤ R₀ (Ideal.Quotient.mk (hIdeal X.ring) (T.data.ε (MvPolynomial.X (J k))))) := by
      simpa only [ite_eq_left rfl, ite_true, RingHom.comp_apply, map_one, one_smul] using hx
    exact zero_ne_one ((exteriorPower.zeroEquiv R₀ _).map_zero.symm.trans
      ((congrArg (exteriorPower.zeroEquiv R₀ (KaehlerDifferential ℤ R₀)) he).trans
        (exteriorPower.zeroEquiv_ιMulti _)))
  · intro hzero
    let f := (T.transpositionHomotopy l i j hne hs).hom 1 0
    let x : T.ordinaryComplex.X 1 := fun K ↦ if K = I then 1 else 0
    have he := congrArg (fun u ↦ u (AdicCompletion.of Ih (T.ordinaryComplex.X 1) x)) hzero
    have h0 : AdicCompletion.of Ih (T.complex.X 0) (f x) = 0 :=
      (AdicCompletion.map_of Ih f.hom x).symm.trans he
    have h := hI (h0.trans (map_zero _).symm)
    exact hglob ((ahe342_w_value T l i j hne hs I rfl J).symm.trans
      (congrArg (fun z : T.complex.X 0 ↦ z J) h))
  · intro he
    let f := (l.map ≫ T.k).f 0
    let g := T.k.f 0
    let x : T.ordinaryComplex.X 0 := fun _ ↦ algebraMap A (AdicCompletion T.ordinaryIdeal A) (MvPolynomial.X i)
    have he' := congrArg (fun u ↦ u.f 0 (AdicCompletion.of Ih (T.ordinaryComplex.X 0) x)) he
    have h0 := hI ((AdicCompletion.map_of Ih f.hom x).symm.trans (he'.trans (AdicCompletion.map_of Ih g.hom x)))
    have hp := ahe342_w_poly_endpoints T l i j hs J
    have h := hp.1.symm.trans ((congrArg (fun z : T.complex.X 0 ↦ z J) h0).trans hp.2)
    apply hglob
    change T.data.toCompleted ((MvPolynomial.X j - MvPolynomial.X i) • T.data.generator 0) = 0
    rw [sub_smul, map_sub]
    exact sub_eq_zero.mpr h
  · intro hzero
    let f := (D.atAffine V L).homotopy.hom 1 0
    let x : L.ordinaryComplex.X 1 := fun K ↦ if K = I then 1 else 0
    have he := congrArg (fun u ↦ u (AdicCompletion.of Ih (L.ordinaryComplex.X 1) x)) hzero
    have h0 : AdicCompletion.of Ih ((L.complex T.regular).X 0) (f x) = 0 :=
      (AdicCompletion.map_of Ih f.hom x).symm.trans he
    have h := ahe342_w_of_zero T L 0 _ h0
    exact hloc ((ahe342_w_affine_value T l i j L hne hs (D.atAffine V L) I rfl J).symm.trans
      (congrArg (fun z : (L.complex T.regular).X 0 ↦ z J) h))
  · intro hzero
    obtain ⟨⟨e, -, he⟩, -⟩ := K.reduces V L
    have hx := he 0 J 1 0
    have hz : (((K.affine V L).hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map K.object.hom ≫
      (Ω.atAffine V).hom).f 0) = 0 := by simp only [HomologicalComplex.comp_f, hzero, comp_zero, zero_comp]
    dsimp only at hx
    rw [hz] at hx
    have he' : (0 : ⋀[V.left.unop]^0 (KaehlerDifferential ℤ V.left.unop)) = exteriorPower.ιMulti V.left.unop 0
        (fun k ↦ KaehlerDifferential.D ℤ V.left.unop (e (Ideal.Quotient.mk _ (L.polynomial (MvPolynomial.X (J k)))))) := by
      change (0 : ⋀[V.left.unop]^0 (KaehlerDifferential ℤ V.left.unop)) = _ at hx
      simpa only [ite_eq_left rfl, ite_true, map_one, one_smul] using hx
    have h := congrArg (exteriorPower.zeroEquiv V.left.unop (KaehlerDifferential ℤ V.left.unop)) he'
    rw [map_zero, exteriorPower.zeroEquiv_ιMulti] at h
    exact zero_ne_one h

end Finish

section Geometry

private theorem ahe342_line_nontrivial :
    Nontrivial (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S)) := by
  let P := MvPolynomial (Fin 1) S
  let ev : P →+* ℤ := (Polynomial.evalRingHom (1 : ℤ)).comp (MvPolynomial.eval fun _ ↦ (0 : S))
  have he : hIdeal P ≤ RingHom.ker ev := by
    change Ideal.span {algebraMap S P ADII.h} ≤ RingHom.ker ev
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval 1 ((MvPolynomial.eval fun _ : Fin 1 ↦ (0 : S))
      (MvPolynomial.C (Polynomial.X - 1))) = 0
    rw [MvPolynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  exact (Ideal.Quotient.lift (hIdeal P) ev (fun _ hp ↦ RingHom.mem_ker.mp (he hp))).domain_nontrivial

variable (X : AffineChart)
local notation "R₀" => X.ring ⧸ hIdeal X.ring
local notation "diag" => RingHom.prod (RingHom.id R₀) (RingHom.id R₀)
local notation "cover" => Spec.map (CommRingCat.ofHom diag)

private theorem ahe342_cover_etale : Etale cover := by
  have : Algebra.Etale R₀ (R₀ × R₀) := inferInstance
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr this)

private def ahe342_to_cover (V : (fibre X).AffineEtale) (he : Etale cover) :
    V ⟶ @Scheme.AffineEtale.mk (fibre X) (CommRingCat.of (R₀ × R₀)) cover he := by
  let f : CommRingCat.of R₀ ⟶ V.left.unop := Spec.preimage V.hom
  let p : (R₀ × R₀) →+* V.left.unop := f.hom.comp (RingHom.fst R₀ R₀)
  refine MorphismProperty.CostructuredArrow.homMk (CommRingCat.ofHom p).op trivial ?_
  change Spec.map (CommRingCat.ofHom p) ≫ cover = V.hom
  rw [← Spec.map_comp]
  have heq : CommRingCat.ofHom diag ≫ CommRingCat.ofHom p = f := by
    ext x
    rfl
  rw [heq]
  exact Spec.map_preimage V.hom

end Geometry

section Residues
variable {X : AffineChart} (T : FramedPresentation X.chart)
local notation "A" => MvPolynomial (Fin T.vars) S

private theorem ahe342_coeff_nonzero {W : (fibre X).Etale}
    (L : AmbientLift T.toPolynomialPresentation W) (p : A)
    (h : (L.elementary (L.polynomial p) (T.data.generator 0)).val 1 ≠ 0) :
    T.coeff p ≠ 0 := by
  intro hz
  have hq := congrArg (fun z : T.data.completedModule ↦ z.val 1) hz
  have hmem : p • T.data.generator 0 ∈ T.data.level 2 2 :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  have hv := Submodule.tmul_mem_baseChange_of_mem (1 : L.B) hmem
  have he : (1 : L.B) ⊗ₜ[A] (p • T.data.generator 0) =
      L.polynomial p ⊗ₜ[A] T.data.generator 0 := by
    rw [TensorProduct.tmul_smul]
    change (p • (1 : L.B)) ⊗ₜ[A] T.data.generator 0 = _
    rw [Algebra.smul_def, mul_one]
    rfl
  apply h
  exact (Submodule.Quotient.mk_eq_zero _).mpr (he ▸ hv)

private theorem ahe342_affine_nonzero {Ω : OrdinaryForms (fibre X)}
    (K : SheafEnvelope T.toPolynomialPresentation T.regular Ω)
    {V V' : (fibre X).AffineEtale} (u : V ⟶ V')
    (L : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V))
    (L' : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V'))
    (p : A) (h : L.elementary (L.polynomial p) (T.data.generator 0) ≠ 0) :
    L'.elementary (L'.polynomial p) (T.data.generator 0) ≠ 0 := by
  obtain ⟨φ, Φ, hφ, _, hΦ, _⟩ := K.natural V V' u L' L
  intro hz
  apply h
  exact (congrArg (fun z ↦ L.elementary z (T.data.generator 0)) (hφ p)).symm.trans
    ((hΦ.1 (L'.polynomial p) (T.data.generator 0)).symm.trans
      ((congrArg Φ hz).trans (map_zero Φ)))

private theorem ahe342_coeff_neg (p : A) : T.coeff (-p) = -T.coeff p := by
  change T.data.toCompleted ((-p) • T.data.generator 0) =
    -T.data.toCompleted (p • T.data.generator 0)
  rw [neg_smul, map_neg]

private theorem ahe342_elementary_neg {W : (fibre X).Etale}
    (L : AmbientLift T.toPolynomialPresentation W) (p : L.B) (v : T.data.mixedSpan) :
    L.elementary (-p) v = -L.elementary p v := by
  apply Subtype.ext
  funext n
  change (L.levelModule n).mkQ ((-p) ⊗ₜ[A] v) = -((L.levelModule n).mkQ (p ⊗ₜ[A] v))
  rw [TensorProduct.neg_tmul, map_neg]

end Residues

end WitnessProof

/-- Paper: Complete Lemma A.3.6.8, p. 503. Joint witness on the affine line
with two variables over its coordinate and with the étale neighbourhood given by
two copies of the line. Both endpoint maps are distinct before localization.
The homotopies and the augmented maps are nonzero on the indicated charts. -/
theorem augmentation_homotopy_witness :
    let R := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S R, 1, Graph.identityChart 1⟩
    let R₀ := X.ring ⧸ hIdeal X.ring
    let diag := (RingHom.id R₀).prod (RingHom.id R₀)
    let cover : Spec (CommRingCat.of (R₀ × R₀)) ⟶ fibre X :=
      Spec.map (CommRingCat.ofHom diag)
    ∃ hEt : Etale cover,
      let V := @Scheme.AffineEtale.mk (fibre X) (CommRingCat.of (R₀ × R₀)) cover hEt
      ∃ (T : FramedPresentation X.chart) (i j : Fin T.vars)
        (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
        (hne : i ≠ j) (hs : ∀ k, l.vars k = Equiv.swap i j k)
        (Ω : OrdinaryForms (fibre X)) (K : SheafEnvelope T.toPolynomialPresentation T.regular Ω)
        (D : SheafTransposition K l i j hne hs)
        (L : AmbientLift T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V)),
        T.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧
        IsGlobalEnvelopeAugmentation T (globalEnvelopeAugmentation T) ∧
        (globalEnvelopeAugmentation T).f 0 ≠ 0 ∧
        ADII.ToricPresentation.hCompletion.map ((T.transpositionHomotopy l i j hne hs).hom 1 0) ≠ 0 ∧
        (hat).map (l.map ≫ T.k) ≠ (hat).map T.k ∧
        L.ordinaryPartial i ≠ 0 ∧
        ADII.ToricPresentation.hCompletion.map ((D.atAffine V L).homotopy.hom 1 0) ≠ 0 ∧
        ((eval ((Scheme.AffineEtale.Spec _).obj V)).map K.object.hom).f 0 ≠ 0 := by
  intro R X R₀ diag cover
  have hEt : Etale cover := ahe342_cover_etale X
  refine ⟨hEt, ?_⟩
  let V := @Scheme.AffineEtale.mk (fibre X) (CommRingCat.of (R₀ × R₀)) cover hEt
  have : Nontrivial R₀ := ahe342_line_nontrivial
  have : Nontrivial (V.left.unop) := inferInstanceAs (Nontrivial (R₀ × R₀))
  obtain ⟨T, i, j, l, hne, hs, E, W, L₀, I, J, hvars, harity, haug, heq, hunit, hi, hvalue, hnonzero⟩ :=
    sheaf_transposition_prolongation_witness
  let p : MvPolynomial (Fin T.vars) S := MvPolynomial.X j - MvPolynomial.X i
  obtain ⟨Ω⟩ := ordinaryForms_nonempty (fibre X)
  obtain ⟨K⟩ := sheafEnvelope_nonempty T.toPolynomialPresentation T.regular Ω
  obtain ⟨L⟩ := exists_ambientLift T.toPolynomialPresentation V
  obtain ⟨D⟩ := sheafTransposition_nonempty K l i j hne hs
  have hglob := ahe342_coeff_nonzero T L₀ p hnonzero
  have hloc := ahe342_affine_nonzero T K (ahe342_to_cover X W hEt) L₀ L p
    (fun hz ↦ hnonzero (congrArg (fun z : L₀.coefficients ↦ z.val 1) hz))
  rcases ahe342_w_partial_or T l i j L hne hs hvars (D.atAffine V L) hloc with hp | hp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ahe342_w_finish T l i j K V L hne hs D hglob hloc
    exact ⟨T, i, j, l, hne, hs, Ω, K, D, L, haug, globalEnvelopeAugmentation_spec T, h1, h2, h3, hp, h4, h5⟩
  · have hs' : ∀ k, l.vars k = Equiv.swap j i k := fun k ↦ (hs k).trans (congrArg (fun e : Equiv.Perm (Fin T.vars) ↦ e k) (Equiv.swap_comm i j))
    obtain ⟨D'⟩ := sheafTransposition_nonempty K l j i hne.symm hs'
    have hglob' : T.coeff (MvPolynomial.X i - MvPolynomial.X j) ≠ 0 := by
      rw [← neg_sub, ahe342_coeff_neg]
      exact neg_ne_zero.mpr hglob
    have hloc' : L.elementary (L.polynomial (MvPolynomial.X i - MvPolynomial.X j)) (T.data.generator 0) ≠ 0 := by
      rw [← neg_sub, map_neg, ahe342_elementary_neg]
      exact neg_ne_zero.mpr hloc
    obtain ⟨h1, h2, h3, h4, h5⟩ := ahe342_w_finish T l j i K V L hne.symm hs' D' hglob' hloc'
    exact ⟨T, j, i, l, hne.symm, hs', Ω, K, D', L, (T.aug_eq_of_swap l hs).symm.trans haug,
      globalEnvelopeAugmentation_spec T, h1, h2, h3, hp, h4, h5⟩

end Masullo.ADI.EtaleSite
