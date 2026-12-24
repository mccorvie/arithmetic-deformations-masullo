module

public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
import Masullo.PartI.Chapter3.QDeRham.HabiroNormalizedTieExact_Imports

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits Pretriangulated _root_.Masullo.ADII.Affine
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "ModH" => ModuleCat Habiro
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor ModH
local notation "Qℕ" => extZ ⋙ DerivedCategory.Q
local notation "SmoothZ" => smoothRings.FullSubcategory

section Stages

local notation "M" => Scholze.RelativeAlgebra.modules Habiro
local notation "N" => M ⋙ Scholze.RelNormalization.functor Habiro ⋙ Qℕ
local notation "Alt" => M ⋙ AlgebraicTopology.alternatingCofaceMapComplex ModH

-- A choice of one occurrence per value splits the relabelling, even for repeated labels.
private theorem split_listToValues (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : IsSplitEpi (listToValues A V hV) := by
  classical
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have hs : Function.Surjective v := by
    intro j
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, (congrArg W.val.equivFin (Subtype.ext hi)).trans (W.val.equivFin.apply_symm_apply j)⟩
  choose w hw using hs
  let P := listPresentation A V hV
  let T := stage A W
  have he (j) : (AlgHom.id S _) (T.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (w j)) :=
    (congrArg (fun k => T.ε (MvPolynomial.X k)) (hw j).symm).trans
      (listValueIndex_eval A V hV (w j)).symm
  refine IsSplitEpi.mk' ⟨substitution habiroData T P (AlgHom.id S _) w he,
    NatTrans.ext (funext fun a => ?_)⟩
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData T P _ w he a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData P T _ v (listValueIndex_eval A V hV) a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (T.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply (PresentationMap.mk.injEq ..).mpr
  apply TauCeti.PreLambdaHom.ext
  intro x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, TauCeti.PreLambdaHom.comp_apply]
  change x = g.toRingHom (f.toRingHom x)
  rw [ef, eg]
  erw [MvPolynomial.rename_rename]
  refine (MvPolynomial.rename_id_apply x).symm.trans ?_
  apply congrArg (fun u : Fin ((a.len + 1) * W.val.card) → _ => MvPolynomial.rename u x)
  funext i
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hw, Prod.mk.eta,
    Equiv.apply_symm_apply, id_eq]

private theorem cancel_split {C : Type*} [Category* C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsSplitEpi f] (h : IsIso (f ≫ g)) : IsIso g := by
  have := mono_of_mono f g
  have := isIso_of_mono_of_isSplitEpi f
  exact IsIso.of_isIso_comp_left f g

private theorem stage_completion (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((N).map (colimit.ι (stages habiroData A) W) ≫
      normalizedCommonInclusion A ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
  classical
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := hr.symm ▸ W.property
  have he : listValues A V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  erw [← he, normalizedCommonInclusion_unit A]
  have := split_listToValues A V hV
  apply cancel_split ((N).map (listToValues A V hV))
  erw [← Category.assoc, ← (N).map_comp]
  exact isIso_listToHabiro A V hV

private theorem normalized_isIso_iff {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro} (f : X ⟶ Y) :
    IsIso ((N).map f) ↔ QuasiIso ((Alt).map f) := by
  let g := (M).map f
  have := Scholze.RelNormalization.inclusion_quasiIso ((M).obj X)
  have := Scholze.RelNormalization.inclusion_quasiIso ((M).obj Y)
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    ((HomologicalComplex.quasiIso_extendMap_iff (Scholze.RelNormalization.map g)
      ComplexShape.embeddingUpNat).trans ?_)
  rw [← quasiIso_iff_comp_right _ (Scholze.RelNormalization.inclusion ((M).obj Y)),
    Scholze.RelNormalization.map_inclusion, quasiIso_iff_comp_left]
  rfl

-- Each transition is invertible on homology since the two maps to the completion agree.
private theorem stage_transition (A : SmoothZ) {i j : generatingSets A.obj} (u : i ⟶ j) :
    QuasiIso ((Alt).map ((stages habiroData A).map u)) := by
  apply (normalized_isIso_iff _).mp
  have hj := stage_completion A j
  apply (@isIso_comp_right_iff _ _ _ _ _ _ _ hj).mp
  erw [← Category.assoc, ← (N).map_comp, colimit.w]
  exact stage_completion A i

private theorem stage_colimit (A : SmoothZ) (i : generatingSets A.obj) :
    IsIso ((N).map (colimit.ι (stages habiroData A) i)) := by
  let := generatingSets_filtered A
  let F := stages habiroData A
  have hc : IsColimit ((Alt).mapCocone (colimit.cocone F)) := by
    apply HomologicalComplex.isColimitOfEval
    intro n
    apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌)
        (colimit.isColimit F))
  rw [normalized_isIso_iff, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape (generatingSets A.obj) H := inferInstanceAs
    (PreservesColimitsOfShape (generatingSets A.obj)
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have he : ((F ⋙ (Alt)) ⋙ H).IsEventuallyConstantFrom i := fun j u =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (stage_transition A u) n)
  exact he.isIso_ι_of_isColimit (isColimitOfPreserves H hc)

-- The alternating total is isomorphic to its cyclotomic completion.
private theorem total_complete (A : SmoothZ) :
    IsCyclotomicallyComplete ((derivedTotalFunctor habiroData).obj A) := by
  obtain ⟨i⟩ := (generatingSets_filtered A).nonempty
  have h := stage_completion A i
  have hs := stage_colimit A i
  have hi : IsIso (normalizedCommonInclusion A) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (Scholze.RelNormalization.inclusion_quasiIso (cosimplicialModule habiroData A)))
  have hu := (@isIso_comp_left_iff _ _ _ _ _ _ _ hi).mp
    ((@isIso_comp_left_iff _ _ _ _ _ _ _ hs).mp h)
  exact ((habiroCohomology_isCyclotomicCompletion A).of_iso
    (@asIso _ _ _ _ _ hu)).complete

-- On the integral line a finite stage already has a nonzero unit in degree zero.
private theorem total_line :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* S), ¬ IsZero ((derivedTotalFunctor habiroData).obj A) := by
  obtain ⟨A, e, V, i, -, hz⟩ := common_line_witness
  have nt : Nontrivial ((Affine.common A).obj ⦋0⦌) :=
    nontrivial_of_ne _ _ (fun he => hz.1 (Subtype.ext he))
  let P := (stage A V).blocks 0
  have hc : Nontrivial P.coeff :=
    @RingHom.domain_nontrivial _ _ _ _
      ((colimit.ι (Affine.stages A) V).app ⦋0⦌).hom.toRingHom nt
  let c := Scholze.RelativeNerve.coefficientEquiv P
  have hn : Nontrivial P.habiroEnvelope :=
    (c.symm.toRingHom.comp (algebraMap P.habiroEnvelope _)).domain_nontrivial
  let X := (stages habiroData A).obj V
  let f := (Scholze.RelativeAlgebra.toAlternating Habiro).app X
  have hf : QuasiIso f := Scholze.RelativeAlgebra.quasiIso_toAlternating_app Habiro X
  let g := (Alt).map (colimit.ι (stages habiroData A) V)
  have hg : QuasiIso g := (normalized_isIso_iff _).mp (stage_colimit A V)
  have hi : IsIso ((Qℕ).map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hg)
  refine ⟨A, e, fun h => habiroAlgebra_homology_zero_ne X hn ?_⟩
  have h₀ := h.of_iso (asIso (DerivedCategory.Q.map f) ≪≫ @asIso _ _ _ _ _ hi)
  exact ((DerivedCategory.homologyFunctor ModH 0).map_isZero h₀).of_iso
    ((DerivedCategory.homologyFunctorFactors ModH 0).app _).symm

end Stages

section Completion

local notation "ι" => algebraMap S Habiro

-- The named unit is opaque here. Its reduction theorem makes every cyclotomic
-- factor of aᵣ invertible on the cone, so the same holds for aᵣ itself.
private theorem unit_reduction_factorial (A : SmoothZ) (r : ℕ) :
    IsIso ((derivedReduction (ι (a r))).map (habiroCohomologyUnit.app A)) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle (habiroCohomologyUnit.app A)
  apply (isIso_derivedReduction_map_iff hd (a_isRegular r).left).mpr
  let ρ := (algebraMap Habiro (End W)).comp (algebraMap S Habiro)
  let P : S → Prop := fun t => IsUnit (ρ t)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) :=
    (congrArg IsUnit (map_mul ρ x y)).mpr (hx.mul hy)
  have one : P 1 := isUnit_one.map ρ
  apply (isUnit_iff_isIso (ρ (a r))).mp
  refine Finset.prod_induction _ P mul one fun j _ => ?_
  rw [← neg_sub, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos j) ℤ,
    ← neg_one_mul]
  refine mul _ _ (isUnit_one.neg.map ρ) (Finset.prod_induction _ P mul one fun m hm => ?_)
  have ht : IsTaylorOrCyclotomic (Polynomial.cyclotomic m ℤ) := by
    have hpos : 1 ≤ m := Nat.pos_of_mem_divisors hm
    rcases hpos.eq_or_lt with h1 | h1
    · subst m
      exact Or.inl (Polynomial.cyclotomic_one ℤ)
    · exact Or.inr ⟨m, h1, rfl⟩
  apply (isUnit_iff_isIso (ρ _)).mpr
  apply (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
  have hu := isIso_habiroCohomologyUnit_reduction ht (s := 1) le_rfl
  rw [pow_one] at hu
  exact NatIso.isIso_app_of_isIso (Functor.whiskerRight habiroCohomologyUnit
    (derivedReduction (ι (Polynomial.cyclotomic m ℤ)))) A

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The canonical unit from the alternating
cochains of the common nerve to Habiro cohomology is a natural isomorphism. -/
theorem isIso_habiroCohomologyUnit : IsIso habiroCohomologyUnit := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro A
  have h := unit_reduction_factorial A
  obtain ⟨g, hg⟩ := (bijective_precomp_of_cyclotomic_reduction h (total_complete A)).surjective
    (𝟙 _)
  change habiroCohomologyUnit.app A ≫ g = 𝟙 _ at hg
  refine ⟨g, hg, (bijective_precomp_of_cyclotomic_reduction h
    (habiroCohomology_isCyclotomicCompletion A).complete).injective ?_⟩
  simp only [← Category.assoc, hg, Category.id_comp, Category.comp_id]

end Completion

local notation "πN" => Functor.whiskerRight habiroTotalToNormalized (Qℕ)

/-- The projection to normalized cochains is invertible after extension by zero
and localization in the derived category. -/
theorem isIso_habiroNormalizationProjection : IsIso (πN) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro A
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
      (quasiIso_habiroTotalToNormalized A))

/-- Paper: Complete Theorem I.1.6.4.3, p. 45, clause c3.
The normalized cochains `E(A)`, extended by zero and localized in `D(ℋ)`, represent
`C_ℋ(A)` naturally for every homomorphism of smooth ℤ-algebras. The theorem is printed
on p. 46, using the comparison (I.1.6.4.1) on p. 45. -/
@[expose] def habiroNormalizedToCohomology :
    habiroNormalized ⋙ extZ ⋙ DerivedCategory.Q ≅ habiroCohomology :=
  (@asIso _ _ _ _ _ isIso_habiroNormalizationProjection).symm ≪≫
    @asIso _ _ _ _ _ isIso_habiroCohomologyUnit

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The comparison after the projection
from the alternating cochains is precisely the cyclotomic completion unit. -/
theorem habiroNormalizedToCohomology_fac :
    (πN) ≫ habiroNormalizedToCohomology.hom = habiroCohomologyUnit :=
  Iso.hom_inv_id_assoc (@asIso _ _ _ _ _ isIso_habiroNormalizationProjection) habiroCohomologyUnit

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. On the integral affine line the
comparison is an isomorphism between nonzero objects of `D(ℋ)`. -/
theorem habiroNormalizedToCohomology_line :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* S),
      ¬ IsZero ((habiroNormalized ⋙ Qℕ).obj A) ∧ ¬ IsZero (habiroCohomology.obj A) := by
  obtain ⟨A, e, h⟩ := total_line
  have hn := isIso_habiroNormalizationProjection
  have hs : ¬ IsZero ((habiroNormalized ⋙ Qℕ).obj A) :=
    fun hz => h (hz.of_iso ((asIso (πN)).app A))
  exact ⟨A, e, hs, fun hz => hs (hz.of_iso (habiroNormalizedToCohomology.app A))⟩

section Realization

open Masullo.ADII.Higher Masullo.ADII.Scholze

/-- Paper: Complete Theorem I.1.6.4.3, p. 46 (AD-II Theorem 7.2.1, pp. 14–15). Clauses c1–c2
(unconditional underlying-complex realization in the commutative `ℐ`-chain algebra model):
the underlying complex of `habiroAlgebraFunctor` on smooth `ℤ`-algebras is canonically and
naturally isomorphic in `D(ℋ)` to `habiroCohomology`, via the cyclotomic completion unit
`habiroCohomologyUnit` (complementing `habiroAlgebraFunctor_limit`). -/
@[expose] def realizesAffine :
    habiroAlgebraFunctor ⋙ ChainAlgebra.evaluation (CommRingCat.of Habiro) ⋙ DerivedCategory.Q ≅
      habiroCohomology :=
  habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The underlying comparison `realizesAffine.hom`
factors through `habiroAlgebraToAlternating` and the cyclotomic completion unit. -/
theorem realizesAffine_hom :
    realizesAffine.hom =
      Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q ≫ habiroCohomologyUnit :=
  habiroAlgebraCohomologyIso_hom isIso_habiroCohomologyUnit

/-- Paper: Complete Theorem I.1.6.4.3, p. 46 (AD-II Theorem 7.2.1, pp. 14–15). Unconditional
bundled statement of all three clauses (c1–c3) together with `habiroAlgebra_witness` (the
2-variable toric presentation of `Polynomial ℤ` over the origin; direct non-degeneracy of
`habiroCohomology` is witnessed above by `habiroNormalizedToCohomology_line`), discharging
`habiroAlgebra_spec` via `isIso_habiroCohomologyUnit`. -/
theorem habiroAlgebra_spec_unconditional :
    (∃ e : habiroAlgebraFunctor ⋙ ChainAlgebra.evaluation (CommRingCat.of Habiro) ⋙
        DerivedCategory.Q ≅ habiroCohomology,
      e.hom = Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q ≫
        habiroCohomologyUnit) ∧
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences Habiro) SmoothZ)
      (commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete Habiro).embed).flip
      habiroAlgebraFunctor ∧
    (∀ A : SmoothZ, QuasiIso (habiroAlgebraToNormalized.app A)) ∧
    (∃ U : ToricPresentation 2 (Polynomial ℤ),
      ¬ IsZero (((ChainAlgebra.evaluation (CommRingCat.of Habiro)).obj
        ((RelativeAlgebra.functor Habiro).obj (cech habiroData U))).homology 0)) :=
  habiroAlgebra_spec isIso_habiroCohomologyUnit

end Realization

end Masullo.ADII.Hab
