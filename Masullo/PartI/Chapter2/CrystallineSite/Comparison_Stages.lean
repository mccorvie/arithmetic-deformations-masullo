module

public import Masullo.PartI.Chapter2.CrystallineSite.Site
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Stages_Imports

/-!
# The three inner limits of Complete I.2.1.2.1, pp. 55–56

We retain the algebra structure in the precision limit and in the comparison
with the common nerve. At the filtered colimit we test weak equivalences on
alternating cochains. The same argument identifies the strict completion unit.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher
  Masullo.ADII.Site.ChartLabels Masullo.Foundations Masullo.Complete.Crystals
open scoped Classical TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "AlgH" => (CommAlgCat Habiro : Type 1)
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Wq" => RelativeAlgebra.weakEquivalences Habiro
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Aq" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro)
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)
local notation "Qℕ" => ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q
local notation "AltTot" => (Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀ ⋙
   AlgebraicTopology.alternatingCofaceMapComplex ModH)

section Independence

open Pretriangulated
local notation "S" => Polynomial ℤ
local notation "M" => ModH
local notation "DerH" => DerivedCategory M
local notation "ι" => algebraMap S Habiro
local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙ Qℕ)

-- Enumerate a generating set without repetitions, as in the module comparison.
private theorem presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T]
    [Algebra (Polynomial ℤ) T] [CommRing T'] [Algebra (Polynomial ℤ) T'] {D : ToricPresentation n T}
    {E : ToricPresentation m T'} {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem subst_inverse {n m : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (P : ToricPresentation n T) (Q : ToricPresentation m T)
    (v : Fin n → Fin m) (w : Fin m → Fin n)
    (hv : ∀ i, (AlgHom.id S T) (P.ε (MvPolynomial.X i)) = Q.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, (AlgHom.id S T) (Q.ε (MvPolynomial.X i)) = P.ε (MvPolynomial.X (w i)))
    (h : ∀ i, w (v i) = i) :
    substitution habiroData P Q (AlgHom.id S T) v hv ≫
      substitution habiroData Q P (AlgHom.id S T) w hw = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ?_)
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData P Q _ v hv a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData Q P _ w hw a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (P.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply presentationMap_ext
  refine RingHom.ext fun x => ?_
  have hc : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [hc, ef, eg]
  let u : Fin ((a.len+1)*n) → Fin ((a.len+1)*m) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  let u' : Fin ((a.len+1)*m) → Fin ((a.len+1)*n) := fun t =>
    finProdFinEquiv ((finProdFinEquiv.symm t).1, w (finProdFinEquiv.symm t).2)
  have he : u' ∘ u = id := by
    funext t
    simp only [Function.comp_apply, u, u', Equiv.symm_apply_apply, h, Prod.mk.eta,
      Equiv.apply_symm_apply, id_eq]
  change TauCeti.PreLambdaHom.id _ x = MvPolynomial.rename u' (MvPolynomial.rename u x)
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, MvPolynomial.rename_rename, he, MvPolynomial.rename_id_apply]

private theorem subst_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (hi : Function.Injective V) :
    IsIso (listToValues A V hV) := by
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have val (i : Fin n) : (W.val.equivFin.symm (v i)).val = V i :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  have bij : Function.Bijective v := by
    refine ⟨fun i j e => hi ((val i).symm.trans
      ((congrArg (fun k => (W.val.equivFin.symm k).val) e).trans (val j))), fun j => ?_⟩
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, W.val.equivFin.symm.injective (Subtype.ext ((val i).trans he))⟩
  let e := Equiv.ofBijective v bij
  let P := listPresentation A V hV
  let Q := stage A W
  have hv := listValueIndex_eval A V hV
  have hw (j) : (AlgHom.id S _) (Q.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (e.symm j)) :=
    (congrArg (fun k => Q.ε (MvPolynomial.X k)) (e.apply_symm_apply j).symm).trans
      (hv (e.symm j)).symm
  exact ⟨substitution habiroData Q P (AlgHom.id S _) e.symm hw,
    subst_inverse P Q v e.symm hv hw e.symm_apply_apply,
    subst_inverse Q P e.symm v hw hv e.apply_symm_apply⟩

private theorem stage_independent (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      cyclotomicCompletionUnit.app ((Tot).obj (cosimplicialModule habiroData A)) ≫
      cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)) := by
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by rw [hr]; exact W.property
  have he : listValues A V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  have hi := subst_iso A V hV (Subtype.val_injective.comp W.val.equivFin.symm.injective)
  have h := isIso_listToHabiro A V hV
  rw [listToHabiro, Functor.whiskerRight_comp, Functor.map_comp] at h
  have hi' : IsIso ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀)) :=
    (Tot).map_isIso _
  have h' := (isIso_comp_left_iff ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀))
    (_ ≫ _)).mp ((congrArg IsIso (Category.assoc _ _ _)).mp h)
  rw [← he]
  exact h'

private theorem filtered {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), QuasiIso ((AltTot).map (F.map u))) (j : J) :
    QuasiIso ((AltTot).map (colimit.ι F j)) := by
  have hcol : IsColimit ((AltTot).mapCocone (colimit.cocone F)) := by
    apply HomologicalComplex.isColimitOfEval
    intro n
    apply isColimitOfReflects (forget M)
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌)
        (colimit.isColimit F))
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor M (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have hev : ((F ⋙ (AltTot)) ⋙ H).IsEventuallyConstantFrom j := fun k u =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hF u) n)
  exact hev.isIso_ι_of_isColimit (isColimitOfPreserves H hcol)

private theorem alt_stage (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Qℕ).map ((AltTot).map (colimit.ι (stages habiroData A) W)) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
  let x := Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀
  let i := Scholze.RelNormalization.inclusion ((stages habiroData A).obj W ⋙ U₀)
  have hi : IsIso ((Qℕ).map i) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (Scholze.RelNormalization.inclusion_quasiIso _))
  have hn := Scholze.RelNormalization.map_inclusion x
  have h := stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  apply (isIso_comp_left_iff ((Qℕ).map i) _).mp
  erw [← Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp, Category.assoc]
  exact h

-- The invertible composites into the completion force every transition
-- to be a quasi-isomorphism, hence also each filtered colimit inclusion.
private theorem stage_colimit (A : SmoothZ) (V : generatingSets A.obj) :
    QuasiIso ((AltTot).map (colimit.ι (stages habiroData A) V)) := by
  let F := stages habiroData A
  have := generatingSets_filtered A
  let u := cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)
  have ht ⦃V W : generatingSets A.obj⦄ (f : V ⟶ W) :
      QuasiIso ((AltTot).map (F.map f)) := by
    have hV := alt_stage A V
    have hW := alt_stage A W
    have he : (Qℕ).map ((AltTot).map (F.map f)) ≫
        ((Qℕ).map ((AltTot).map (colimit.ι F W)) ≫ u) =
        (Qℕ).map ((AltTot).map (colimit.ι F V)) ≫ u := by
      let G := (AltTot) ⋙ (Qℕ)
      have hw := congrArg G.map (colimit.w F f)
      rw [G.map_comp] at hw
      exact (Category.assoc (G.map (F.map f)) (G.map (colimit.ι F W)) u).symm.trans
        (congrArg (· ≫ u) hw)
    have h : IsIso ((Qℕ).map ((AltTot).map (F.map f))) :=
      (isIso_comp_right_iff _ _).mp ((congrArg IsIso he).mpr hV)
    exact (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp h)
  exact filtered F ht V

private theorem completion_unit (A : SmoothZ) :
    IsCyclotomicallyComplete ((derivedTotalFunctor habiroData).obj A) := by
  have := generatingSets_filtered A
  let V := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  let u := cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)
  have h := stage_colimit A V
  have hv : IsIso ((Qℕ).map ((AltTot).map (colimit.ι (stages habiroData A) V))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr h)
  have hu : IsIso u := (isIso_comp_left_iff
    ((Qℕ).map ((AltTot).map (colimit.ι (stages habiroData A) V))) u).mp (alt_stage A V)
  intro W hw f
  apply (cancel_mono u).mp
  exact ((habiroCohomology_isCyclotomicCompletion A).complete W hw (f ≫ u)).trans
    (zero_comp : (0 : W ⟶ _) ≫ u = 0).symm

private theorem invertible_a (W : DerH)
    (hw : ∀ {t : S}, IsTaylorOrCyclotomic t → IsIso (ι t • 𝟙 W)) (n : ℕ) :
    IsIso (ι (a n) • 𝟙 W) := by
  let P : S → Prop := fun x => IsIso (ι x • 𝟙 W)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) := by
    have e : ι (x * y) • 𝟙 W = (ι x • 𝟙 W) ≫ (ι y • 𝟙 W) := by
      rw [map_mul, mul_smul, Linear.smul_comp, Category.id_comp]
    dsimp only [P] at *
    rw [e]
    infer_instance
  have one : P 1 := by
    dsimp only [P]
    rw [map_one, one_smul]
    infer_instance
  have minus : P (-1) := by
    dsimp only [P]
    rw [map_neg, map_one, neg_smul, one_smul]
    exact ⟨-𝟙 W, by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg], by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg]⟩
  refine Finset.prod_induction _ P mul one fun j _ => ?_
  rw [← neg_sub, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos j) ℤ,
    ← neg_one_mul]
  refine mul _ _ minus (Finset.prod_induction _ P mul one fun m hm => ?_)
  have hm' : 1 ≤ m := Nat.pos_of_mem_divisors hm
  apply hw
  rcases hm'.eq_or_lt with h1 | h1
  · subst m
    exact Or.inl (Polynomial.cyclotomic_one ℤ)
  · exact Or.inr ⟨_, h1, rfl⟩

private theorem iso_of_reduction {X Y : DerH} (u : X ⟶ Y)
    (hr : ∀ n, IsIso ((Hab.derivedReduction (ι (a n))).map u))
    (hc : IsCyclotomicallyComplete X) (hy : IsCyclotomicallyComplete Y) : IsIso u := by
  obtain ⟨g, hg⟩ := (bijective_precomp_of_cyclotomic_reduction hr hc).surjective (𝟙 X)
  change u ≫ g = 𝟙 X at hg
  refine ⟨g, hg, (bijective_precomp_of_cyclotomic_reduction hr hy).injective ?_⟩
  simp only [← Category.assoc, hg, Category.id_comp, Category.comp_id]

private theorem of_complete (A : SmoothZ)
    (hc : IsCyclotomicallyComplete (derivedTotal habiroData A)) :
    IsIso (habiroCohomologyUnit.app A) := by
  let u := habiroCohomologyUnit.app A
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle u
  have hr (n : ℕ) : IsIso ((Hab.derivedReduction (ι (a n))).map u) := by
    refine (isIso_derivedReduction_map_iff hd (a_isRegular n).left).mpr
      (invertible_a W (fun {t} ht => ?_) n)
    apply (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
    have hi := isIso_habiroCohomologyUnit_reduction ht (le_refl 1)
    rw [pow_one] at hi
    exact NatIso.isIso_app_of_isIso
      (Functor.whiskerRight habiroCohomologyUnit (Hab.derivedReduction (ι t))) A
  exact iso_of_reduction u hr hc (habiroCohomology_isCyclotomicCompletion A).complete

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The strict completion unit is
a quasi-isomorphism, using independence for generating lists. -/
theorem actual_unit (A : SmoothZ) :
    QuasiIso (habiroCohomologyComplexUnit.app A) := by
  have h := of_complete A (completion_unit A)
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have hu := congr_app he A
  rw [NatTrans.comp_app, Functor.whiskerRight_app] at hu
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((congrArg IsIso hu).mp (IsIso.comp_isIso' h inferInstance))

private theorem stage_weak (A : SmoothZ) (V : generatingSets A.obj) :
    (Wq) ((RelativeAlgebra.functor Habiro).map (colimit.ι (stages habiroData A) V)) := by
  let f := colimit.ι (stages habiroData A) V
  have h := (RelativeAlgebra.toAlternating Habiro).naturality f
  have h₁ := RelativeAlgebra.quasiIso_toAlternating_app Habiro ((stages habiroData A).obj V)
  have h₂ := RelativeAlgebra.quasiIso_toAlternating_app Habiro (colimit (stages habiroData A))
  have hf := (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (stage_colimit A V)
  change QuasiIso ((RelativeAlgebra.functor Habiro ⋙ Ev).map f)
  apply (quasiIso_iff_comp_right _ ((RelativeAlgebra.toAlternating Habiro).app _) (hφ' := h₂)).mp
  rw [h]
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := hf)

end Independence

section Stages

local instance forgetLimits : PreservesLimits (forget AlgH) :=
  inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
    Under.forget _ ⋙ forget CommRingCat))

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ)

private def completed : Label R ⥤ SimplexCategory ⥤ AlgH :=
  Functor.curry.obj (Functor.curry.obj (chartAlgebras R) ⋙ lim)

private def nerve : SmoothZ ⥤ SimplexCategory ⥤ AlgH := Hab.commonFunctor habiroData

section Stage

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

/-- The index `(V, a, r)` of the site with `r = n + 1`, for a chart with generators `ℓ`. -/
private def towerAt (a : SimplexCategory) (n : ℕ) : Index R := ⟨⟨ℓ, n.succPNat⟩, a⟩

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra `𝒟_ℋ(P_V(•), J_V(•))`
of the single generating set of `ℓ`. -/
private def labelNerve : CosimplicialObject AlgH :=
  (stages habiroData (R.obj ℓ.chart)).obj ℓ.generators

/-- The residue map `B/G_{n+1} → B/H_n`. The first ring is the one on the site, and the second one
occurs in the factorial completion `𝒟_ℋ = lim_n B/H_n` of equation (I.1.4.2.1). -/
private def levelResidue (a : SimplexCategory) (n : ℕ) : (towerAt R ℓ a n).ring →+*
    (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J ⧸
      (towerAt R ℓ a n).presentation.fractional.H n :=
  Ideal.Quotient.factor (((towerAt R ℓ a n).presentation.fractional.G_le_H (n + 1)).trans
    ((towerAt R ℓ a n).presentation.fractional.HSystem.anti n.le_succ))

/-- The component in `B^a_{V,n+1}` of an element of `lim_r B^a_{V,r}`. -/
private def levelCoordinate (a : SimplexCategory) (n : ℕ)
    (x : ((completed R).obj ℓ).obj a) : (towerAt R ℓ a n).ring :=
  limit.π ((Functor.curry.obj (chartAlgebras R)).obj (ℓ, a))
    (OrderDual.toDual n.succPNat) x

private theorem levelCoordinate_succ (a : SimplexCategory) (n : ℕ)
    (x : ((completed R).obj ℓ).obj a) :
    (Index.ringMap (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1))
      ⟨⟨𝟙 ℓ, Nat.succPNat_le_succPNat.mpr n.le_succ⟩, 𝟙 a⟩).hom (levelCoordinate R ℓ a (n + 1) x) =
      levelCoordinate R ℓ a n x := by
  let F := (Functor.curry.obj (chartAlgebras R)).obj (ℓ, a)
  exact ConcreteCategory.congr_hom (limit.w F
    (homOfLE (Nat.succPNat_le_succPNat.mpr n.le_succ) :
      OrderDual.toDual (n + 1).succPNat ⟶ OrderDual.toDual n.succPNat)) x

private theorem levelResidue_scalar (a : SimplexCategory) (n : ℕ) (c : Habiro) :
    levelResidue R ℓ a n ((towerAt R ℓ a n).scalar c) =
      (algebraMap Habiro (towerAt R ℓ a n).presentation.habiroEnvelope c).val n := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj (n + 1) c)
  have h1 : (towerAt R ℓ a n).scalar c = (towerAt R ℓ a n).scalarS s :=
    (towerAt R ℓ a n).scalar_of_proj hs.symm
  have h2 : c.val n = Ideal.Quotient.mk (habiroSystem.level n) s :=
    (proj_apply n c).symm.trans ((proj_compat c n.le_succ).symm.trans
      ((congrArg (Ideal.Quotient.factor (habiroSystem.anti n.le_succ)) hs.symm).trans
        (Ideal.Quotient.factor_mk _ _)))
  refine (congrArg (levelResidue R ℓ a n) h1).trans ?_
  exact (congrArg (Ideal.quotientMap _ _ _) h2).symm

/-- The map `lim_r B/G_r → lim_n B/H_n` on elements: the component in `B/H_n` is the residue of the
component in `B/G_{n+1}`. -/
private def stageValue (a : SimplexCategory)
    (x : ((completed R).obj ℓ).obj a) :
    ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.HSystem.limit :=
  ⟨fun n => levelResidue R ℓ a n (levelCoordinate R ℓ a n x),
    TauCeti.mem_ringTowerLimit.mpr fun n => by
      obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a (n + 1) x)
      have h1 := (levelCoordinate_succ R ℓ a n x).symm.trans ((congrArg (Index.ringMap
        (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1)) ⟨⟨𝟙 ℓ, _⟩, 𝟙 a⟩).hom hy.symm).trans
          (Index.ringMap_precision ℓ a (Nat.succPNat_le_succPNat.mpr n.le_succ) y))
      exact (congrArg (((stage (R.obj ℓ.chart) ℓ.generators).blocks
        a.len).fractional.HSystem.step n) (congrArg (levelResidue R ℓ a (n + 1))
        hy.symm)).trans (congrArg (levelResidue R ℓ a n) h1).symm⟩

/-- The residue maps give a map of algebras to the factorial completion. -/
private def stageComponent (a : SimplexCategory) :
    ((completed R).obj ℓ).obj a ⟶ (labelNerve R ℓ).obj a :=
  let π (n : ℕ) := limit.π ((Functor.curry.obj (chartAlgebras R)).obj (ℓ, a))
    (OrderDual.toDual n.succPNat)
  CommAlgCat.ofHom (X := ((completed R).obj ℓ).obj a) (Y := (labelNerve R ℓ).obj a) {
    toFun := stageValue R ℓ a
    map_zero' := Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) (map_zero (π n).hom)).trans (map_zero _))
    map_one' := Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) (map_one (π n).hom)).trans (map_one _))
    map_add' := fun x y => Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) (map_add (π n).hom x y)).trans (map_add _ _ _))
    map_mul' := fun x y => Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) (map_mul (π n).hom x y)).trans (map_mul _ _ _))
    commutes' := fun c => Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) ((π n).hom.commutes c)).trans
        (levelResidue_scalar R ℓ a n c)) }

private theorem labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

private def towerDegree {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ) :
    towerAt R ℓ b n ⟶ towerAt R ℓ a n := ⟨𝟙 _, θ⟩

private theorem towerDegree_spec {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J) :
    (Index.ringMap (towerDegree R ℓ θ n)).hom ((towerAt R ℓ a n).res y) =
      (towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y) := by
  obtain ⟨g, hg, hr⟩ := Index.ringMap_spec (towerDegree R ℓ θ n)
  have hl : Index.Hom.labels (towerDegree R ℓ θ n) =
      ToricPresentation.blockIndex θ.toOrderHom := by
    funext t
    exact congrArg (fun i => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm t).1, i))
      (labelMap_id R ℓ.chart ℓ.generators _ _)
  have he : g = blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom :=
    presentationMap_ext ((hg.trans (congrArg (fun l =>
      (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) hl)).trans
        (blockPresentationMap_toRingHom _ _).symm)
  exact (hr y).trans (congrArg (fun g => (towerAt R ℓ b n).res
    (ToricPresentation.fractionalMap g y)) he)

private theorem levelCoordinate_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((completed R).obj ℓ).obj a) :
    levelCoordinate R ℓ b n (((completed R).obj ℓ).map θ x) =
      (Index.ringMap (towerDegree R ℓ θ n)).hom (levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (chartAlgebras R)
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ, b)) (𝟙 ℓ, θ)) ≫
      limit.π (F.obj (ℓ, b)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (chartAlgebras R).map
          (Index.toTowerMap (towerDegree R ℓ θ n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (towerDegree R ℓ θ n) (levelCoordinate R ℓ a n x))

private theorem stageComponent_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((completed R).obj ℓ).obj a)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J)
    (hy : (towerAt R ℓ a n).res y = levelCoordinate R ℓ a n x) :
    ((ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
      (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x)).val n) =
      levelResidue R ℓ b n ((towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y)) :=
  congrArg (Ideal.quotientMap _ _ _) (congrArg (levelResidue R ℓ a n) hy.symm)

private theorem stageValue_map {a b : SimplexCategory} (θ : a ⟶ b)
    (x : ((completed R).obj ℓ).obj a) :
    stageValue R ℓ b (((completed R).obj ℓ).map θ x) =
      ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
        (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x) := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  refine Eq.trans ?_ (stageComponent_map R ℓ θ n x y hy).symm
  exact congrArg (levelResidue R ℓ b n) ((levelCoordinate_map R ℓ θ n x).trans
    ((congrArg (Index.ringMap (towerDegree R ℓ θ n)).hom hy.symm).trans
      (towerDegree_spec R ℓ θ n y)))

/-- The maps `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` are compatible with the cosimplicial operators.
-/
private def chartStageMap :
    (completed R).obj ℓ ⟶ labelNerve R ℓ where
  app := stageComponent R ℓ
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact stageValue_map R ℓ θ x

/-- The map from the cosimplicial algebra `a ↦ lim_r B^a_{V,r}` of a chart with generators `ℓ` to the
common nerve `E^•(A_V)` of equation (I.1.6.1.2): `stageComponent` followed by the inclusion of the
generating set into the filtered colimit. -/
private def chartNerveMap : (completed R).obj ℓ ⟶
    nerve.obj (R.obj ℓ.chart) :=
  chartStageMap R ℓ ≫ colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators

end Stage

section Values

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private def towerLabel (a : SimplexCategory) (n : ℕ) :
    towerAt R ℓ' a n ⟶ towerAt R ℓ a n := ⟨⟨g, le_refl _⟩, 𝟙 a⟩

private theorem levelCoordinate_label (a : SimplexCategory) (n : ℕ)
    (x : ((completed R).obj ℓ).obj a) :
    levelCoordinate R ℓ' a n (((completed R).map g).app a x) =
      (Index.ringMap (towerLabel R g a n)).hom (levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (chartAlgebras R)
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ', a)) (g, 𝟙 a)) ≫
      limit.π (F.obj (ℓ', a)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (chartAlgebras R).map
          (Index.toTowerMap (towerLabel R g a n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (towerLabel R g a n) (levelCoordinate R ℓ a n x))

private theorem stageValue_label (a : SimplexCategory)
    (x : ((completed R).obj ℓ).obj a) :
    stageValue R ℓ' a (((completed R).map g).app a x) =
      ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
        (stageValue R ℓ a x) := by
  obtain ⟨p, hp, hl, he⟩ := substitution_app habiroData (stage (R.obj ℓ.chart) ℓ.generators)
    (stage (R.obj ℓ'.chart) ℓ'.generators) _ (labelMap (R.map g.base) ℓ.generators ℓ'.generators
      g.labels) (stage_eval_labelMap (R.map g.base) ℓ.generators ℓ'.generators g.labels) a
  have he' : ((stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels).app a).hom
      (stageValue R ℓ a x) = ToricPresentation.habiroEnvelopeRingHom p (stageValue R ℓ a x) :=
    congrArg (fun t : (cech habiroData (stage (R.obj ℓ.chart) ℓ.generators)).obj a ⟶
      (cech habiroData (stage (R.obj ℓ'.chart) ℓ'.generators)).obj a =>
        t.hom (stageValue R ℓ a x)) he
  refine Eq.trans (Subtype.ext (funext fun n => ?_)) he'.symm
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  obtain ⟨q, hq, hr⟩ := Index.ringMap_spec (towerLabel R g a n)
  have hqp : q = p := presentationMap_ext (hq.trans hl.symm)
  have h1 : (ToricPresentation.habiroEnvelopeRingHom p (stageValue R ℓ a x)).val n =
      levelResidue R ℓ' a n ((towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) :=
    congrArg (Ideal.quotientMap _ _ _) (congrArg (levelResidue R ℓ a n) hy.symm)
  refine Eq.trans ?_ h1.symm
  refine congrArg (levelResidue R ℓ' a n) ((levelCoordinate_label R g a n x).trans ?_)
  refine (congrArg (Index.ringMap (towerLabel R g a n)).hom hy.symm).trans
    ((hr y).trans ?_)
  exact congrArg (fun p => (towerAt R ℓ' a n).res (ToricPresentation.fractionalMap p y)) hqp

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, and (I.1.6.1.2), p. 42. The maps `chartNerveMap` are
natural: an arrow `u : U' → U` of charts with `u^*V ⊆ V'` acts by the substitution `X_v ↦ X_{u^*v}`
on both sides. -/
private theorem chartNerveMap_natural :
    (completed R).map g ≫ chartNerveMap R ℓ' =
      chartNerveMap R ℓ ≫ nerve.map (R.map g.base) := by
  have h1 : (completed R).map g ≫ chartStageMap R ℓ' =
      chartStageMap R ℓ ≫ stageMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels := by
    ext a x
    exact stageValue_label R g a x
  have h2 := ι_commonMap habiroData (R.map g.base) ℓ.generators ℓ'.generators g.labels
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (chartStageMap R ℓ ≫ ·) h2.symm

end Values

-- The inverse is determined at precision r by the H-coordinate at 3r.
-- Surjectivity uses the positive coordinates of the inverse of GHEquiv.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem coord (x : ((completed R).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (chartAlgebras R)).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (chartAlgebras R)).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor
    (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
    (levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((completed R).obj ℓ).obj a, stageValue R ℓ a x =
      ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (chartAlgebras R)).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget AlgH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget AlgH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti
            (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
  refine ⟨e.symm s, Subtype.ext (funext fun n => ?_)⟩
  have h : levelCoordinate R ℓ a n (e.symm s) = z.val (n+1) :=
    congrArg (fun t => t.val (OrderDual.toDual n.succPNat)) (e.apply_symm_apply s)
  refine (congrArg (levelResidue R ℓ a n) h).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have hz := (congrArg (Ideal.Quotient.factor (B.GSystem.anti n.le_succ)) hy).trans
    (B.GSystem.compat z n.le_succ)
  exact (congrArg (levelResidue R ℓ a n) hy.symm).trans
    (congrArg (Ideal.quotientMap _ (RingHom.id _)
      (B.G_le_H n)) hz)

private theorem stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (chartAlgebras R)).obj (ℓ, b)) x y fun r => ?_
    exact (coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit =>
          Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

private def comparison : completed R ⟶ projection R ⋙ R ⋙ Hab.commonFunctor habiroData where
  app := chartNerveMap R
  naturality _ _ g := chartNerveMap_natural R g

private theorem comparison_weak (ℓ : Label R) :
    (Wq) ((RelativeAlgebra.functor Habiro).map ((comparison R).app ℓ)) := by
  have := stage_iso R ℓ
  change QuasiIso ((RelativeAlgebra.functor Habiro ⋙ Ev).map (chartStageMap R ℓ ≫ _))
  erw [Functor.map_comp]
  exact quasiIso_comp _ _
    (hφ := quasiIso_of_isIso ((RelativeAlgebra.functor Habiro ⋙ Ev).map (chartStageMap R ℓ)))
    (hφ' := stage_weak (R.obj ℓ.chart) ℓ.generators)

end Stages

section Precision

open IAlgebra
local notation "E" => DiscreteAlgebras.embed (RelativeAlgebra.discrete Habiro)

-- Pass from the positive precisions to an ordinary inverse sequence.
private theorem positive :
    ∃ (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (m : ℕ+ᵒᵈ ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) ∧
      ∀ k, d.obj k = k.unop.succPNat := by
  let l (n : ℕᵒᵈ) : ℕ+ᵒᵈ := (OrderDual.ofDual n).succPNat
  let r (p : ℕ+ᵒᵈ) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩, fun _ => rfl⟩

private theorem preserves : PreservesLimitsOfShape ℕᵒᵖ ((E) ⋙ Ev) := by
  let : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let : PreservesLimitsOfShape ℕᵒᵖ ((U₀) ⋙ forget ModH) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ (forget AlgH))
  let : PreservesLimitsOfShape ℕᵒᵖ (U₀) :=
    preservesLimitsOfShape_of_reflects_of_preserves (U₀) (forget ModH)
  rw [RelativeAlgebra.discrete_evaluation]
  unfold RelativeAlgebra.underlying
  infer_instance

private theorem epi_map {X Y : AlgH} (f : X ⟶ Y) (hf : Function.Surjective f) :
    Epi ((Ev).map ((E).map f)) := by
  change Epi (((E) ⋙ Ev).map f)
  rw [RelativeAlgebra.discrete_evaluation, Functor.comp_map]
  have : Epi ((RelativeAlgebra.underlying Habiro).map f) :=
    (ModuleCat.epi_iff_surjective _).mpr hf
  infer_instance

variable {J : Type} [SmallCategory J]

private def precisionCone (F : J × ℕ+ᵒᵈ ⥤ AlgH) :
    Cone (Functor.curry.obj (F ⋙ E)).flip where
  pt := (Functor.curry.obj F ⋙ lim) ⋙ E
  π := {
    app r := {
      app j := (E).map (limit.π ((Functor.curry.obj F).obj j) r)
      naturality i j f := by
        exact ((E).map_comp _ _).symm.trans ((congrArg (E).map
          (limMap_π ((Functor.curry.obj F).map f) r)).trans ((E).map_comp _ _)) }
    naturality i j f := by
      refine NatTrans.ext (funext fun k => ?_)
      exact (Category.id_comp _).trans ((congrArg (E).map
        (limit.w ((Functor.curry.obj F).obj k) f)).symm.trans ((E).map_comp _ _)) }

private theorem precision (F : J × ℕ+ᵒᵈ ⥤ AlgH)
    (hF : ∀ j (r : ℕ+), Function.Surjective (((Functor.curry.obj F).obj j).map
      (homOfLE (PNat.lt_add_right r 1).le : OrderDual.toDual (r+1) ⟶ OrderDual.toDual r))) :
    IsHomotopyLimit (diagramEquivalences Wq J) (Functor.curry.obj (F ⋙ E)).flip
      ((Functor.curry.obj F ⋙ lim) ⋙ E) := by
  let V := diagramEquivalences Wq J
  let c := precisionCone F
  refine ⟨eqToHom (Functor.congr_obj (Localization.Construction.fac _
    (const_inverts V ℕ+ᵒᵈ)) c.pt) ≫ (diagramEquivalences V ℕ+ᵒᵈ).Q.map c.π, ?_⟩
  change IsHomotopyLimitCone V c.π
  obtain ⟨d, m, ⟨adj⟩, hd⟩ := positive
  have := Functor.initial_of_adjunction adj
  have := preserves
  apply Precision.of_restriction _ adj
  apply tower_family Habiro
  · intro i
    exact isLimitOfPreserves ((E) ⋙ Ev) ((Functor.Initial.isLimitWhiskerEquiv d _).symm
      (limit.isLimit ((Functor.curry.obj F).obj i)))
  · intro i n
    apply epi_map
    change Function.Surjective (((Functor.curry.obj F).obj i).map
      (d.map (homOfLE (Nat.le_succ n)).op))
    generalize d.map (homOfLE (Nat.le_succ n)).op = f
    revert f
    rw [hd, hd]
    intro f
    exact hF i n.succPNat

private theorem transfer {C : Type*} [Category* C] {V : MorphismProperty C}
    {A B : C} {X : J ⥤ C} (h : IsHomotopyLimit V X A) (f : A ⟶ B) (hf : V f) :
    IsHomotopyLimit V X B := by
  obtain ⟨c, h⟩ := h
  have := V.Q_inverts f hf
  let e := asIso (V.Q.map f)
  refine ⟨(derivedConst V J).map e.inv ≫ c, fun T => ?_⟩
  have key (g : V.Q.obj T ⟶ V.Q.obj B) :
      (derivedConst V J).map g ≫ (derivedConst V J).map e.inv ≫ c =
        (derivedConst V J).map (g ≫ e.inv) ≫ c := by
    rw [Functor.map_comp, Category.assoc]
  rw [funext key]
  exact (h T).comp e.symm.homToEquiv.bijective

private theorem simplex (R : J ⥤ SmoothZ) :
    IsHomotopyLimit (diagramEquivalences Wq (Label R))
      (Functor.curry.obj ((Functor.curry.obj (chartAlgebras R) ⋙ lim) ⋙ E)).flip
      (projection R ⋙ R ⋙ Aq) :=
  transfer (RelativeAlgebra.limit_family Habiro (completed R))
    (Functor.whiskerRight (comparison R) (RelativeAlgebra.functor Habiro))
    (comparison_weak R)

private theorem remove_labels (R : J ⥤ SmoothZ) (A : CA) :
    IsHomotopyLimit Wq (projection R ⋙ R ⋙ Aq) A ↔ IsHomotopyLimit Wq (R ⋙ Aq) A := by
  have : ∀ i, IsFiltered (CostructuredArrow (projection R) i) := Site.ChartLabels.filtered R
  have := ChainAlgebra.hasFilteredColimits (CommRingCat.of Habiro)
  have := ChainAlgebra.evaluation_preservesFilteredColimits (CommRingCat.of Habiro)
  have : (Wq).IsStableUnderFilteredColimits.{0,0} := by
    constructor
    intro I _ _
    have := ChainAlgebra.FilteredColimit.quasiIso_stable (CommRingCat.of Habiro) I
    unfold RelativeAlgebra.weakEquivalences
    infer_instance
  exact IsHomotopyLimit.filteredRestriction_iff (projection R) Wq (R ⋙ Aq) A

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. A representative of the chart
limit also represents the original diagram with all four indices. -/
theorem finite_limit (X : SmSch) (A : CA)
    (h : IsHomotopyLimit Wq (Descent.chartRings X ⋙ Aq) A) :
    IsHomotopyLimit Wq (diagram X ⋙ E) A := by
  let R := etaleRings X
  have hr : IsHomotopyLimit Wq (R ⋙ Aq) A :=
    (Site.OpenRestriction.homotopyLimit_iff Wq
      (equivSmallModel.{0} X.obj.AffineEtaleᵒᵖ).symm _ (R ⋙ Aq) (Iso.refl _) A).mp h
  have hp := precision (chartAlgebras R) (fun i => chartAlgebras_surjectivePrecision R i.1 i.2)
  refine (Precision.product_limit_iff Wq _ hp A).mpr ?_
  exact (Precision.product_limit_iff Wq _ (simplex R) A).mpr ((remove_labels R A).mpr hr)

end Precision

end Masullo.Complete.CrystallineSite.Comparison
