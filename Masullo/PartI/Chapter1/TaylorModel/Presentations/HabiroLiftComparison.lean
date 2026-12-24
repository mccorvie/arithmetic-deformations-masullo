module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.IndependenceExact
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
import Masullo.PartI.Chapter1.TaylorModel.Presentations.HabiroLiftComparison_Imports

/-! Complete, Lemma I.1.6.4.2, p. 45 (`1:lem:choices`, TeX 3202–3226).

For a polynomial presentation of a smooth lift, the identity on each polynomial
block preserves the enlarged ideal `(h, J)`. This suffices for the Habiro envelope
maps. We pass from positions to values only after comparing with the constant lift.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => (R ⧸ Ideal.span {algebraMap S R h})
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "NormH" => Scholze.RelativeAlgebra.cochains Habiro

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] {A : SmoothZ}

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. Reduce each generator of the lift modulo
`h`, keeping one position for every polynomial variable, including repeated values. -/
@[expose] def liftValues (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) : Fin e → A.obj :=
  fun i => φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))

section SpecialFiber

private def reduceLift (φ : red(R) ≃+* A.obj) : R →+* A.obj :=
  φ.toRingHom.comp (Ideal.Quotient.mk _)

private theorem reduceLift_scalar (φ : red(R) ≃+* A.obj) :
    (reduceLift φ).comp (algebraMap S R) =
      (algebraMap ℤ A.obj).comp (Polynomial.evalRingHom 1) := by
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · have hq : Ideal.Quotient.mk (Ideal.span {algebraMap S R h})
        (algebraMap S R Polynomial.X) = 1 := by
      apply sub_eq_zero.mp
      rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_one (algebraMap S R), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simp only [reduceLift, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      hq, map_one]

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The reduced values generate `A` over ℤ
since the presentation surjects and its coefficients specialize at `q = 1`. -/
theorem liftValues_generate (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) :
    Algebra.adjoin ℤ (Set.range (liftValues U φ)) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ.symm a)
  obtain ⟨p, rfl⟩ := U.onto r
  rw [← φ.apply_symm_apply a, ← hr]
  change reduceLift φ (U.ε p) ∈ _
  clear hr
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← RingHom.comp_apply, reduceLift_scalar,
      RingHom.comp_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem reduceLift_ker (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) :
    RingHom.ker ((reduceLift φ).comp U.ε.toRingHom) =
      U.J ⊔ Ideal.span {algebraMap S P[e] h} := by
  rw [reduceLift, RingHom.comp_assoc, RingHom.ker_comp_of_injective _ φ.injective,
    ← RingHom.comap_ker, Ideal.mk_ker]
  have hm : (Ideal.span {algebraMap S P[e] h}).map U.ε.toRingHom =
      Ideal.span {algebraMap S R h} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : R => Ideal.span ({x} : Set R)) (U.ε.commutes h)
  rw [← hm, Ideal.comap_map_of_surjective U.ε.toRingHom U.onto, sup_comm]
  rfl

private theorem reduceLift_blocks {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e R) (V : ToricPresentation e T)
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* A.obj)
    (hv : ∀ i, liftValues U φ i = liftValues V ψ i) (a : ℕ) :
    (reduceLift φ).comp (U.blocks a).ε.toRingHom =
      (reduceLift ψ).comp (V.blocks a).ε.toRingHom := by
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact RingHom.congr_fun ((reduceLift_scalar φ).trans (reduceLift_scalar ψ).symm) c
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X]
    exact hv (finProdFinEquiv.symm i).2

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. In every degree both enlarged ideals
are the kernel of the same polynomial evaluation in `A`. -/
theorem lift_blocks_ideal (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) (a : ℕ) :
    let V := listPresentation A (liftValues U φ) (liftValues_generate U φ)
    (U.blocks a).J ⊔ Ideal.span {algebraMap S P[(a + 1) * e] h} =
      (V.blocks a).J ⊔ Ideal.span {algebraMap S P[(a + 1) * e] h} := by
  let ψ := (exists_fiberEquiv A).exists.choose
  intro V
  rw [← reduceLift_ker (U.blocks a) φ, ← reduceLift_ker (V.blocks a) ψ]
  apply congrArg RingHom.ker
  apply reduceLift_blocks
  intro i
  change liftValues U φ i = ψ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i)))
  rw [show V.ε = _ from listPresentation_eval A _ (liftValues_generate U φ), MvPolynomial.aeval_X]
  symm
  simpa only [Polynomial.eval_one, one_zsmul] using
    (exists_fiberEquiv A).exists.choose_spec (1 : S) (liftValues U φ i)

end SpecialFiber

section Comparison

open ToricPresentation TauCeti

variable {T : Type} [CommRing T] [Algebra S T]

-- Keep U's evaluation while changing only the toric structure. The identity rename
-- then supplies the Λ-map, and the enlarged ideal equality gives its actual target.
private theorem existsIdentityMap (U : ToricPresentation e R) (V : ToricPresentation e T)
    (he : U.J ⊔ Ideal.span {algebraMap S P[e] h} = V.J ⊔ Ideal.span {algebraMap S P[e] h}) :
    ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J, ∀ x, g.toRingHom x = x := by
  let W : ToricPresentation e R := { U with toAmbient := V.toAmbient, toric := V.toric }
  obtain ⟨g, hg⟩ := U.exists_rename W id (fun _ => rfl)
  have hid (x) : g.toRingHom x = x := by
    rw [hg, MvPolynomial.rename_id]
    rfl
  refine ⟨{ toPreLambdaHom := g.toPreLambdaHom, over := g.over, carries := ?_ }, hid⟩
  intro x hx
  change g.toRingHom x ∈ V.J ⊔ Ideal.span {algebraMap S P[e] h}
  rwa [hid, ← he]

private theorem liftMap_ext {k : ℕ} {U : ToricPresentation e R} {V : ToricPresentation k T}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : ∀ x, f.toRingHom x = g.toRingHom x) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have hf : f = g := PreLambdaHom.ext he
      subst g
      rfl

private theorem liftMap_comp_apply {k l : ℕ} {B : Type} [CommRing B] [Algebra S B]
    {U : ToricPresentation e R} {V : ToricPresentation k T} {W : ToricPresentation l B}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P[e]) :
    (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

private theorem liftMap_inverse {U : ToricPresentation e R} {V : ToricPresentation e T}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J U.toAmbient U.J)
    (hf : ∀ x, f.toRingHom x = x) (hg : ∀ x, g.toRingHom x = x) :
    habiroEnvelopeMap f ≫ habiroEnvelopeMap g = 𝟙 U.habiroEnvelope := by
  rw [← habiroEnvelopeMap_comp, ← habiroEnvelopeMap_id U]
  apply congrArg habiroEnvelopeMap
  apply liftMap_ext
  intro x
  rw [liftMap_comp_apply, hg, hf]
  change x = PreLambdaHom.id _ x
  rw [PreLambdaHom.coe_id, id_eq]

private def envelopeIsoOfIdealEq (U : ToricPresentation e R) (V : ToricPresentation e T)
    (he : U.J ⊔ Ideal.span {algebraMap S P[e] h} = V.J ⊔ Ideal.span {algebraMap S P[e] h}) :
    U.habiroEnvelope ≅ V.habiroEnvelope :=
  let f := existsIdentityMap U V he
  let g := existsIdentityMap V U he.symm
  { hom := habiroEnvelopeMap f.choose
    inv := habiroEnvelopeMap g.choose
    hom_inv_id := liftMap_inverse _ _ f.choose_spec g.choose_spec
    inv_hom_id := liftMap_inverse _ _ g.choose_spec f.choose_spec }

private theorem liftMap_natural (U : ToricPresentation e R) (V : ToricPresentation e T)
    {a b : SimplexCategory} (u : a ⟶ b)
    (f : PresentationMap (U.blocks a.len).toAmbient (U.blocks a.len).J
      (V.blocks a.len).toAmbient (V.blocks a.len).J)
    (g : PresentationMap (U.blocks b.len).toAmbient (U.blocks b.len).J
      (V.blocks b.len).toAmbient (V.blocks b.len).J)
    (hf : ∀ x, f.toRingHom x = x) (hg : ∀ x, g.toRingHom x = x) :
    (cech habiroData U).map u ≫ habiroEnvelopeMap g =
      habiroEnvelopeMap f ≫ (cech habiroData V).map u := by
  change habiroEnvelopeMap (blockPresentationMap U u.toOrderHom) ≫ habiroEnvelopeMap g =
    habiroEnvelopeMap f ≫ habiroEnvelopeMap (blockPresentationMap V u.toOrderHom)
  rw [← habiroEnvelopeMap_comp, ← habiroEnvelopeMap_comp]
  apply congrArg habiroEnvelopeMap
  apply liftMap_ext
  intro x
  rw [liftMap_comp_apply, liftMap_comp_apply, hg, hf, blockPresentationMap_toRingHom,
    blockPresentationMap_toRingHom]

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. Identity maps of the polynomial blocks
identify the Habiro nerve of the lift with that of its list of reduced values.
Proposition I.1.2.4.3 applies to the enlarged ideals in both directions. -/
def liftNerveIso (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) :
    cech habiroData U ≅
      cech habiroData (listPresentation A (liftValues U φ) (liftValues_generate U φ)) :=
  let V := listPresentation A (liftValues U φ) (liftValues_generate U φ)
  NatIso.ofComponents
    (fun a => envelopeIsoOfIdealEq (U.blocks a.len) (V.blocks a.len) (lift_blocks_ideal U φ a.len))
    (fun {a b} u => liftMap_natural U V u _ _
      (existsIdentityMap _ _ (lift_blocks_ideal U φ a.len)).choose_spec
      (existsIdentityMap _ _ (lift_blocks_ideal U φ b.len)).choose_spec)

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. In each degree the comparison is induced
on factorial completions by the identity on the common polynomial ring. -/
theorem liftNerveIso_hom_app (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj)
    (a : SimplexCategory) :
    let V := listPresentation A (liftValues U φ) (liftValues_generate U φ)
    ∃ g : PresentationMap (U.blocks a.len).toAmbient (U.blocks a.len).J
        (V.blocks a.len).toAmbient (V.blocks a.len).J,
      (∀ x, g.toRingHom x = x) ∧ (liftNerveIso U φ).hom.app a = habiroEnvelopeMap g := by
  intro V
  let hg := existsIdentityMap (U.blocks a.len) (V.blocks a.len) (lift_blocks_ideal U φ a.len)
  exact ⟨hg.choose, hg.choose_spec, rfl⟩

end Comparison

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The map to the common cosimplicial
algebra first changes lifts, then identifies equal labels and enters the colimit. -/
@[expose] def liftToCommon (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) :
    cech habiroData U ⟶ common habiroData A :=
  let V := liftValues U φ
  let hV := liftValues_generate U φ
  (liftNerveIso U φ).hom ≫ listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)

section Normalization

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "ModH" => ModuleCat Habiro
local notation "Qℕ" => ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q
local notation "M" => Scholze.RelativeAlgebra.modules Habiro
local notation "TotN" => M ⋙ Scholze.RelNormalization.functor Habiro ⋙ Qℕ

-- Transport completeness along the normalized comparison to C_ℋ(A).
private theorem commonUnit_iso (A : SmoothZ) :
    IsIso (cyclotomicCompletionUnit.app ((TotN).obj (common habiroData A))) := by
  have hi : IsIso (normalizedCommonInclusion A) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (Scholze.RelNormalization.inclusion_quasiIso (cosimplicialModule habiroData A)))
  have hu := isIso_habiroCohomologyUnit
  apply isIso_cyclotomicCompletionUnit_app
  exact ((habiroCohomology_isCyclotomicCompletion A).of_iso
    (asIso (normalizedCommonInclusion A) ≪≫ asIso (habiroCohomologyUnit.app A))).complete

private theorem listToCommon_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    IsIso ((TotN).map (listToValues A V hV ≫
      colimit.ι (stages habiroData A) (listValues A V hV))) := by
  have ht := IsIso.comp_isIso' (commonUnit_iso A) (isIso_completedNormalizedCommonInclusion A)
  apply (@isIso_comp_right_iff _ _ _ _ _ _ _ ht).mp
  exact isIso_listToHabiro A V hV

-- The list theorem uses the inclusion of normalized cochains. The cochains
-- defining E(A) use the projection from the same alternating complex.
private theorem normH_quasiIso {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro}
    (f : X ⟶ Y) (hf : IsIso ((TotN).map f)) : QuasiIso ((NormH).map f) := by
  let g := (M).map f
  have hn : QuasiIso (Scholze.RelNormalization.map g) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hf)
  have hi := Scholze.RelNormalization.inclusion_quasiIso ((M).obj X)
  have ha : QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex ModH).map g) := by
    rw [← quasiIso_iff_comp_left (Scholze.RelNormalization.inclusion ((M).obj X)),
      ← Scholze.RelNormalization.map_inclusion]
    exact quasiIso_comp _ _ (hφ := hn) (hφ' := Scholze.RelNormalization.inclusion_quasiIso _)
  have hp := Scholze.RelativeTotal.projection_quasiIso ((M).obj X)
  change QuasiIso ((Scholze.RelativeTotal.normalization Habiro).map g)
  rw [← quasiIso_iff_comp_left ((Scholze.RelativeTotal.projection Habiro).app ((M).obj X)),
    ← (Scholze.RelativeTotal.projection Habiro).naturality]
  exact quasiIso_comp _ _ (hφ := ha) (hφ' := Scholze.RelativeTotal.projection_quasiIso _)

/-- Paper: Complete Lemma I.1.6.4.2, p. 45, clause c3. For a finite polynomial
presentation of a smooth lift, the map from the normalized Habiro nerve to
`E(A)` indexed by the generators modulo `h` is a quasi-isomorphism. -/
theorem liftToCommon_qi (U : ToricPresentation e R) (φ : red(R) ≃+* A.obj) :
    QuasiIso ((NormH).map (liftToCommon U φ)) := by
  apply normH_quasiIso
  rw [liftToCommon, Functor.map_comp]
  exact IsIso.comp_isIso' ((TotN).map_isIso (liftNerveIso U φ).hom)
    (listToCommon_iso A (liftValues U φ) (liftValues_generate U φ))

end Normalization

end Masullo.ADII.Hab
