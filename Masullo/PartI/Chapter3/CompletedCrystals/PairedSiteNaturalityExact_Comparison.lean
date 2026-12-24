module

public import Masullo.PartI.Chapter2.Globalisation.Topologies
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Models
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Comparison_Imports

/-!
# Comparison with étale models and naturality on the joint diagram
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "scalar[" t "]" => algebraMap (Polynomial ℤ) Habiro t

section

-- As in CrystallineSite.Cohomology, compare the precision limit with a single
-- presentation, then the normalized cochains with the common alternating nerve.
-- Here we need the comparison for the specified chain map labelToRule.
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex ModH

-- The inverse is determined at precision r by the H-coordinate at 3r.
-- Surjectivity uses the positive coordinates of the inverse of GHEquiv.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem psn1967_coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
    (levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem psn1967_stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a, stageValue R ℓ a x = ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget ModH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget ModH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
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

private theorem psn1967_stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (psn1967_coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit => Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (psn1967_coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := psn1967_stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

-- Enumerating a generating set gives a list without repetitions. Its substitution
-- to the set of values is invertible even before totalization.
section Independence

local notation "S" => Polynomial ℤ
local notation "NormH" => Scholze.RelNormalization.functor Habiro
local notation "Tot" => ((NormH) ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
open scoped Classical

private theorem psn1967_subst_inverse {n m : ℕ} {T : Type} [CommRing T] [Algebra S T]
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

private theorem psn1967_subst_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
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
    psn1967_subst_inverse P Q v e.symm hv hw e.symm_apply_apply,
    psn1967_subst_inverse Q P e.symm v hw hv e.apply_symm_apply⟩

private theorem psn1967_stage_independent (A : SmoothZ) (W : generatingSets A.obj) :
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
  have hi := psn1967_subst_iso A V hV (Subtype.val_injective.comp W.val.equivFin.symm.injective)
  have h := isIso_listToHabiro A V hV
  rw [listToHabiro, Functor.whiskerRight_comp, Functor.map_comp] at h
  have hi' : IsIso ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀)) :=
    (Tot).map_isIso _
  have h' := (isIso_comp_left_iff ((Tot).map (Functor.whiskerRight (listToValues A V hV) U₀))
    (_ ≫ _)).mp ((congrArg IsIso (Category.assoc _ _ _)).mp h)
  rw [← he]
  exact h'

end Independence

private theorem psn1967_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

section Normalization

open Scholze.RelNormalization

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

private def psn1967_term (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ≅ (complex M).X a := by
  cases a <;> exact Iso.refl _

private theorem psn1967_term_spec (M : CosimplicialObject ModH) (a : ℕ) :
    (psn1967_term M a).hom ≫ (inclusion M).f a = normalizedIncl M a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (inclusion_apply M a ((psn1967_term M a).hom x)).trans ?_
  cases a <;> rfl

private theorem psn1967_norm_iso :
    let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
    let K := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    ∃ k : ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ≅
        (complex M).extend upNat, ∀ a : ℕ,
      k.hom.f a ≫ ((complex M).extendXIso upNat (i := a) rfl).hom =
        (K.extendXIso upNat (i := a) rfl).hom.app ℓ ≫ (psn1967_term M a).hom := by
  intro M K
  refine psn1967_extend ((evaluation _ ModH).obj ℓ) K (complex M) (psn1967_term M) ?_
  intro a
  have hm : Mono ((inclusion M).f (a+1)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => Subtype.ext ((inclusion_apply M _ x).symm.trans (e.trans (inclusion_apply M _ y))))
  apply (cancel_mono ((inclusion M).f (a+1))).mp
  erw [Category.assoc, Category.assoc, ← (inclusion M).comm, ← Category.assoc,
    psn1967_term_spec, psn1967_term_spec]
  exact (normalizedIncl_d R ℓ a).symm

private def psn1967_chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (psn1967_norm_iso R ℓ).choose.hom ≫ HomologicalComplex.extendMap
    (Scholze.RelNormalization.map (chartNerveMap R ℓ) ≫
      inclusion (habiroNerve.obj (R.obj ℓ.chart))) upNat

private theorem psn1967_chartCochainMap_f (a : ℕ) :
    (psn1967_chartCochainMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
  have h := (psn1967_norm_iso R ℓ).choose_spec a
  erw [psn1967_chartCochainMap, map_inclusion, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ upNat (i := a) (i' := (a : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (psn1967_term M a).hom,
    psn1967_term_spec]
  rfl

private theorem psn1967_comparison_eq :
    chartCochainMap R ℓ = psn1967_chartCochainMap R ℓ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact (cancel_mono (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso
      upNat (i := a) rfl).hom).mp
        ((chartCochainMap_f R ℓ a).trans (psn1967_chartCochainMap_f R ℓ a).symm)
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

end Normalization

section LabelIso

local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)

private theorem psn1967_stage_unit (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      normalizedCommonInclusion A ≫
        cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
  have h := psn1967_stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  exact h

private theorem psn1967_chart_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map (chartCochainMap R ℓ) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj (R.obj ℓ.chart))) := by
  let A := R.obj ℓ.chart
  let k := (psn1967_norm_iso R ℓ).choose
  let t := chartStageMap R ℓ
  let u := Functor.whiskerRight (colimit.ι (stages habiroData A) ℓ.generators) U₀
  let i := Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A)
  have ht : IsIso t := psn1967_stage_iso R ℓ
  have hh : IsIso (DerivedCategory.Q.map k.hom ≫ (Tot).map t ≫ (Tot).map u ≫
      (Qℕ).map i ≫ cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) :=
    IsIso.comp_isIso' (DerivedCategory.Q.map_isIso k.hom)
      (IsIso.comp_isIso' ((Tot).map_isIso t) (psn1967_stage_unit A ℓ.generators))
  have he : chartCochainMap R ℓ =
      k.hom ≫ ((upNat).extendFunctor ModH).map
        ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i) :=
    psn1967_comparison_eq R ℓ
  erw [he, DerivedCategory.Q.map_comp]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Qℕ).map
      ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Qℕ)]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Tot).map (t ≫ u) ≫ (Qℕ).map i) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Tot), Category.assoc, Category.assoc, Category.assoc]
  exact hh

-- Both completion units are inverted modulo the same divisor. This avoids identifying
-- the two chain-level representatives of completion by definitional equality.
private theorem psn1967_label_reduction_at {t : Polynomial ℤ} (ht : IsTaylorOrCyclotomic t)
    {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso ((derivedReduction scalar[t]).map (DerivedCategory.Q.map ((labelToRule R).app ℓ))) := by
  let A := R.obj ℓ.chart
  let K := (derivedTotalFunctor habiroData).obj A
  let F := derivedReduction scalar[t]
  have hi := isIso_cyclotomicCompletionUnit_reduction ht (s := 1) le_rfl
  have hj := isIso_habiroCohomologyComplexUnit_reduction ht (s := 1) le_rfl
  rw [pow_one] at hi hj
  have hu : IsIso (F.map (cyclotomicCompletionUnit.app K)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight cyclotomicCompletionUnit F) K
  have hv : IsIso (F.map (DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight
      (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) F) A
  let a := DerivedCategory.Q.map (chartCochainMap R ℓ)
  have h : IsIso (a ≫ cyclotomicCompletionUnit.app K) := psn1967_chart_iso R ℓ
  have ha : IsIso (F.map a) :=
    (@isIso_comp_right_iff _ _ _ _ _ (F.map a) (F.map (cyclotomicCompletionUnit.app K)) hu).mp
      ((congrArg IsIso (F.map_comp a (cyclotomicCompletionUnit.app K))).mp
        (@Functor.map_isIso _ _ _ _ _ _ F _ h))
  exact (congrArg IsIso ((DerivedCategory.Q ⋙ F).map_comp (chartCochainMap R ℓ)
    (habiroCohomologyComplexUnit.app A))).mpr (IsIso.comp_isIso' ha hv)

private theorem psn1967_label_reduction {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso ((derivedReduction H).map (DerivedCategory.Q.map ((labelToRule R).app ℓ))) :=
  psn1967_label_reduction_at isTaylorOrCyclotomic_h R ℓ

end LabelIso

end

section Comparison

local notation "Cx" => CochainComplex (ModuleCat Habiro) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro)

variable (N : NaturalComparison) (M : HabiroModel) (X : SmSch)

section

open CochainComplex CochainComplex.mappingCone Pretriangulated

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Q₊" => DerivedCategory.Plus.Q
variable {t : Polynomial ℤ}
local notation "redH" => derivedReduction scalar[t]

variable {C : Type} [SmallCategory C]

-- Test multiplication by the divisor on the cone by evaluating the diagram at each object.
private theorem psn1967_cone_scalar_at (ht : IsTaylorOrCyclotomic t)
    {K L : CochainComplex (C ⥤ ModH) ℤ} (v : K ⟶ L)
    (hv : ∀ c : C, IsIso ((redH).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v)))) :
    QuasiIso (scalar[t] • 𝟙 (mappingCone v)) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_
  let E := ((evaluation C ModH).obj c).mapHomologicalComplex upZ
  let e := mappingCone.mapHomologicalComplexIso v ((evaluation C ModH).obj c)
  have he : E.map (scalar[t] • 𝟙 (mappingCone v)) = scalar[t] • 𝟙 (E.obj (mappingCone v)) :=
    HomologicalComplex.hom_ext _ _ fun _ => rfl
  have hc : (scalar[t] • 𝟙 (E.obj (mappingCone v))) ≫ e.hom =
      e.hom ≫ (scalar[t] • 𝟙 (mappingCone (E.map v))) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  erw [he, ← quasiIso_iff_comp_right _ e.hom, hc, quasiIso_iff_comp_left]
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _)
    ((isRegular_of_isTaylorOrCyclotomic ht).left)).mp (hv c)

private theorem psn1967_cone_scalar {K L : CochainComplex (C ⥤ ModH) ℤ} (v : K ⟶ L)
    (hv : ∀ c : C, IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v)))) :
    QuasiIso (H • 𝟙 (mappingCone v)) :=
  psn1967_cone_scalar_at isTaylorOrCyclotomic_h v hv

-- On K-injectives this scalar quasi-isomorphism is a homotopy equivalence,
-- so taking ordinary limits still inverts the scalar on the cone.
private theorem psn1967_limit_reduction_at (ht : IsTaylorOrCyclotomic t)
    {K L : CochainComplex (C ⥤ ModH) ℤ} (v : K ⟶ L)
    (hK : K.IsKInjective) (hL : L.IsKInjective)
    (hv : ∀ c : C, IsIso ((redH).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v)))) :
    IsIso ((redH).map (DerivedCategory.Q.map
      (((lim : (C ⥤ ModH) ⥤ ModH).mapHomologicalComplex upZ).map v))) := by
  have hcone : (mappingCone v).IsKInjective := by
    rw [isKInjective_iff_rightOrthogonal] at hK hL ⊢
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished v) hK hL
  let F : (C ⥤ ModH) ⥤ ModH := lim
  let : F.Linear Habiro := ⟨fun f r => by
    apply limit.hom_ext
    intro c
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  let E := F.mapHomologicalComplex upZ
  let a := scalar[t] • 𝟙 (mappingCone v)
  have ha : QuasiIso a := psn1967_cone_scalar_at ht v hv
  obtain ⟨h, hh⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp ha
  have hscalar : QuasiIso (scalar[t] • 𝟙 (E.obj (mappingCone v))) := by
    rw [← E.map_id, ← Functor.map_smul]
    change QuasiIso (E.map a)
    rw [← hh]
    exact (F.mapHomotopyEquiv h).quasiIso_hom
  let e := mappingCone.mapHomologicalComplexIso v F
  have hc : QuasiIso (scalar[t] • 𝟙 (mappingCone (E.map v))) := by
    apply (quasiIso_iff_comp_left e.hom _).mp
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp]
    exact (quasiIso_iff_comp_right _ e.hom).mpr hscalar
  apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _)
    ((isRegular_of_isTaylorOrCyclotomic ht).left)).mpr
  rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hc

private theorem psn1967_limit_reduction {K L : CochainComplex (C ⥤ ModH) ℤ} (v : K ⟶ L)
    (hK : K.IsKInjective) (hL : L.IsKInjective)
    (hv : ∀ c : C, IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v)))) :
    IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      (((lim : (C ⥤ ModH) ⥤ ModH).mapHomologicalComplex upZ).map v))) :=
  psn1967_limit_reduction_at isTaylorOrCyclotomic_h v hK hL hv

private theorem psn1967_inj_reduction_at (ht : IsTaylorOrCyclotomic t)
    {K L : CochainComplex.Plus (C ⥤ ModH)} (v : K ⟶ L)
    (hK : ∀ n, Injective (K.obj.X n)) (hL : ∀ n, Injective (L.obj.X n))
    (hv : ∀ c : C, IsIso ((redH).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v.hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ redH).map
      ((ChartSite.derivedLimit Habiro C).map ((Q₊).map v))) := by
  obtain ⟨m, hm⟩ := K.property
  obtain ⟨n, hn⟩ := L.property
  let F : (C ⥤ ModH) ⥤ ModH := lim
  let B : DerivedCategory.Plus ModH ⥤ D := DerivedCategory.Plus.ι ⋙ redH
  have h := psn1967_limit_reduction_at ht v.hom (isKInjective_of_injective K.obj m)
    (isKInjective_of_injective L.obj n) hv
  have hk := limit_unit_isIso F K hK
  have hl := limit_unit_isIso F L hL
  have hs := F.rightDerivedFunctorPlusUnit.naturality v
  apply (isIso_comp_left_iff (B.map (F.rightDerivedFunctorPlusUnit.app K)) _).mp
  erw [← B.map_comp, ← hs, B.map_comp]
  exact IsIso.comp_isIso' h (B.map_isIso (F.rightDerivedFunctorPlusUnit.app L))

private theorem psn1967_inj_reduction {K L : CochainComplex.Plus (C ⥤ ModH)} (v : K ⟶ L)
    (hK : ∀ n, Injective (K.obj.X n)) (hL : ∀ n, Injective (L.obj.X n))
    (hv : ∀ c : C, IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v.hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ derivedReduction H).map
      ((ChartSite.derivedLimit Habiro C).map ((Q₊).map v))) :=
  psn1967_inj_reduction_at isTaylorOrCyclotomic_h v hK hL hv

-- Resolve the source by a degreewise monic quasi-isomorphism. This allows
-- strict factorization into the existing injective diagram on labels.
private theorem psn1967_derived_reduction_at (hdiv : IsTaylorOrCyclotomic t)
    {K L : CochainComplex.Plus (C ⥤ ModH)} (v : K ⟶ L)
    (hL : ∀ n, Injective (L.obj.X n))
    (hv : ∀ c : C, IsIso ((redH).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v.hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ redH).map
      ((ChartSite.derivedLimit Habiro C).map ((Q₊).map v))) := by
  obtain ⟨m, hm⟩ := K.property
  obtain ⟨n, hn⟩ := L.property
  obtain ⟨I, hi, hb⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE m K.obj
  have : L.obj.IsKInjective := isKInjective_of_injective L.obj n
  have : ∀ j, Mono (I.ι.f j) := hi hm
  have hiq := I.quasiIso
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso I.ι v.hom).2
  let J : CochainComplex.Plus (C ⥤ ModH) := ⟨I.cocomplex, m, hb⟩
  let i : K ⟶ J := ObjectProperty.homMk I.ι
  let t : J ⟶ L := ObjectProperty.homMk g
  have hcomponents : ∀ c : C, IsIso ((redH).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map g))) := by
    intro c
    let T := (((evaluation C ModH).obj c).mapHomologicalComplex upZ) ⋙ DerivedCategory.Q ⋙ redH
    have hq := (HomologicalComplex.quasiIso_iff_evaluation I.ι).mp hiq c
    have : IsIso (T.map I.ι) :=
      (redH).map_isIso (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map I.ι))
    exact (isIso_comp_left_iff (T.map I.ι) (T.map g)).mp
      ((congrArg IsIso ((T.map_comp _ _).symm.trans (congrArg T.map hg))).mpr (hv c))
  have he : i ≫ t = v := ObjectProperty.hom_ext _ hg
  have : IsIso ((Q₊).map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hiq
  let P := DerivedCategory.Plus.ι ⋙ redH
  let R := ChartSite.derivedLimit Habiro C
  rw [← he, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' (P.map_isIso (R.map ((Q₊).map i)))
    (psn1967_inj_reduction_at hdiv t I.injective hL hcomponents)

private theorem psn1967_derived_reduction {K L : CochainComplex.Plus (C ⥤ ModH)} (v : K ⟶ L)
    (hL : ∀ n, Injective (L.obj.X n))
    (hv : ∀ c : C, IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      ((((evaluation C ModH).obj c).mapHomologicalComplex upZ).map v.hom)))) :
    IsIso ((DerivedCategory.Plus.ι ⋙ derivedReduction H).map
      ((ChartSite.derivedLimit Habiro C).map ((Q₊).map v))) :=
  psn1967_derived_reduction_at isTaylorOrCyclotomic_h v hL hv

end

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The labelled comparison
to étale sections is invertible after reduction at a prime-power divisor. -/
theorem siteToEtale_reduction_at {t : Polynomial ℤ} (ht : IsTaylorOrCyclotomic t)
    (hm : t ∈ primePowerScalars) :
    IsIso ((derivedReduction scalar[t]).map (siteToEtale N M X)) := by
  let p := projection (etaleRings X)
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  have hp := filtered_lan_mono p (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))
  have hinj (n : ℤ) : Injective ((diagramPlus (M.onLabels X) (M.onLabels_bounded X)).obj.X n) :=
    (p.lanAdjunction (ModuleCat.{0} Habiro)).map_injective _
      ((e.symm.toAdjunction.whiskerLeft (ModuleCat.{0} Habiro)).map_injective _
        ((sheafificationAdjunction (Scheme.AffineEtale.topology X.obj)
          (ModuleCat.{0} Habiro)).map_injective _ ((M.model X).injective n)))
  have hred := psn1967_derived_reduction_at ht (M.labelMap X) hinj (fun ℓ => by
    let R := DerivedCategory.Q ⋙ derivedReduction scalar[t]
    let a := (labelToRule (etaleRings X)).app ℓ
    let b := (M.model X).unit.app ((forgetGenerators X).obj ℓ)
    have ha := psn1967_label_reduction_at ht (etaleRings X) ℓ
    have hb := affine_unit_reduction hm (M.model X) ((forgetGenerators X).obj ℓ)
    exact (congrArg IsIso (R.map_comp a b)).mpr
      (IsIso.comp_isIso' ha hb))
  have := M.sectionsToLabels_isIso X
  let F := DerivedCategory.Plus.ι ⋙ derivedReduction scalar[t]
  let i := (N.iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))).hom
  let g := (ChartSite.derivedLimit Habiro (Label (etaleRings X))).map
    (DerivedCategory.Plus.Q.map (M.labelMap X))
  exact (congrArg IsIso ((derivedReduction scalar[t]).map_comp (DerivedCategory.Plus.ι.map (i ≫ g))
    (inv (M.sectionsToLabels X)))).mpr
    (IsIso.comp_isIso' ((congrArg IsIso (F.map_comp i g)).mpr
      (IsIso.comp_isIso' (F.map_isIso i) hred))
        ((derivedReduction scalar[t]).map_isIso (inv (M.sectionsToLabels X))))

/-- Paper: Complete Theorem I.3.2.1.4 (proof), p. 85. Étale sheafification of the affine rule does
not change the cohomology modulo `h`, where the affine rule is the de Rham complex, which satisfies
étale descent. -/
theorem siteToEtale_reduction :
    IsIso ((derivedReduction H).map (siteToEtale N M X)) :=
  siteToEtale_reduction_at N M X isTaylorOrCyclotomic_h h_mem_primePowerScalars

end Comparison

end Masullo.Complete.CrystallineSite.PairedSite
end
end

noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "scalar[" t "]" => algebraMap (Polynomial ℤ) Habiro t

/-! ### Naturality for a change of the chart category -/

-- Adapted from TaylorComparisonSite for the exact functor of PairedSite.
section
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : A ⥤ E} {G' : B ⥤ E} [G.Additive] [G'.Additive] (α : G ⟶ F ⋙ G')

private def exactComparison (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) :=
  (derivedRestriction α).app _ ≫ G'.rightDerivedFunctorPlus.map ((exactDerivedFac F).hom.app K)

private theorem exactComparison_unit (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app K ≫ exactComparison α K =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
        G'.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) := by
  rw [exactComparison, ← Category.assoc, derivedRestriction_unit, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [G'.rightDerivedFunctorPlus.map_id, Category.comp_id]

private theorem psn2080_site_id (X : A) :
    exactComparison α (ChartSite.inDegreeZero X) ≫ G'.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) :
        F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero X) ⟶ ChartSite.inDegreeZero (F.obj X))) =
      derivedValue α (F := X) (𝟙 (F.obj X)) := by
  rw [exactComparison, derivedValue, Category.assoc, ← Functor.map_comp]
  dsimp only [restrictDegreeZero]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem tcs349_natural {K L : CochainComplex.Plus A} (i : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫ exactComparison α L =
      exactComparison α K ≫ G'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have h := (exactDerivedFac F).hom.naturality i
  dsimp only [Functor.comp_map] at h
  rw [exactComparison, exactComparison, ← Category.assoc, (derivedRestriction α).naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end

section
universe u v
section
open ChartSite
universe w w'
variable {A₀ : Type u} [CommRing A₀]
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A₀) (P' : E ⥤ T ⥤ ModuleCat.{u} A₀)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

variable (α : P ⋙ lim ⟶ F ⋙ P' ⋙ lim)

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem tcs349_resolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

private theorem tcs349_whisker {X Y : B} {X' Y' : E} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : F.obj X ⟶ X') (j : F.obj Y ⟶ Y') (h : F.map f ≫ j = i ≫ g) :
    Functor.whiskerLeft v (P.map f) ≫ η.app Y ≫ P'.map j =
      (η.app X ≫ P'.map i) ≫ P'.map g := by
  have nat : Functor.whiskerLeft v (P.map f) ≫ η.app Y = η.app X ≫ P'.map (F.map f) :=
    η.naturality f
  rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp, h]

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem tcs349_lift
    (ha : ∀ X t, α.app X ≫ limit.π (P'.obj (F.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t) (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, t.pull = exactComparison α K ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk k.hom)) ∧ ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := tcs349_resolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    α.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => tcs349_whisker P P' v F η (K.obj.d m n) (L.obj.d m n)
      (k.hom.f m) (k.hom.f n) (k.hom.comm m n).symm
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => tcs349_whisker P P' v F η (I.obj.d m n) (J.obj.d m n)
      (l.hom.f m) (l.hom.f n) (l.hom.comm m n).symm
    square := fun n => tcs349_whisker P P' v F η (i.hom.f n) (j.hom.f n)
      (k.hom.f n) (l.hom.f n) (congrArg (fun g => g.f n) h.symm)
    sections := a
    projections := fun n t => ?_
    pull := exactComparison α K ≫ (P' ⋙ lim).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom))
    invertible := inferInstance
    computes := ?_ }, rfl, fun _ => rfl⟩
  · suffices (α.app (I.obj.X n) ≫ lim.map (P'.map (l.hom.f n))) ≫
        limit.π (P'.obj (J.obj.X n)) t = limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app _ ≫ P'.map (l.hom.f n)).app t from this
    rw [Category.assoc, limit.map_π, ← Category.assoc, ha, Category.assoc, NatTrans.comp_app]
    rfl
  · have hsq : (ObjectProperty.homMk k.hom : F.mapCochainComplexPlus.obj K ⟶ L) ≫ j =
        F.mapCochainComplexPlus.map i ≫ l := ObjectProperty.hom_ext _ h
    have hn := (P' ⋙ lim).rightDerivedFunctorPlusUnit.naturality l
    dsimp only [Functor.comp_map] at hn
    dsimp only [a]
    rw [Category.assoc (exactComparison α K), ← Functor.map_comp, ← Functor.map_comp,
      hsq, DerivedCategory.Plus.Q.map_comp, Functor.map_comp, ← Category.assoc (exactComparison α K),
      ← tcs349_natural, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      exactComparison_unit, Category.assoc, ← hn, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section
open ChartSite
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "W" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "ModT" => (ModuleCat Habiro : Type 1)

private def tcs349_pre : (lim : (C ⥤ ModT) ⥤ ModT) ⟶
    (Functor.whiskeringLeft C' C ModT).obj U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private theorem tcs349_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

private def tcs349_curry {B E G H₀ : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H₀] (V : B ⥤ E) {P : E × G ⥤ H₀} {Q : B × G ⥤ H₀}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

section
variable {A : Type u} [CommRing A]
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def tcs349_norm (n : ℕ) :
    U ⋙ (ChartSite.normalizedCochains M).X n ≅ (ChartSite.normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem tcs349_norm_d (n : ℕ) :
    (tcs349_norm U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (tcs349_norm U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end

/-- Reindexing commutes with completion in precision, normalization and extension by
zero. The resulting cochain isomorphism respects projection to every finite level. -/
private theorem tcs349_reindexCochains :
    ∃ k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj, ∀ c (a : ℕ) r,
      (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let F := (Functor.whiskeringLeft C' C ModT).obj U
  let b : U ⋙ completedLevels D ≅ completedLevels (W ⋙ D) :=
    tcs349_curry (P := Functor.curry.obj (levelModules D) ⋙ lim) U (Functor.isoWhiskerRight
      (tcs349_curry (P := levelModules D) (U.prod (𝟭 SimplexCategory)) (Iso.refl (levelModules (W ⋙ D)))) lim)
  obtain ⟨k, hk⟩ := tcs349_extend F (ChartSite.normalizedCochains (completedLevels D))
    (ChartSite.normalizedCochains (completedLevels (W ⋙ D))) (tcs349_norm U _ _ b)
    (tcs349_norm_d U _ _ b)
  refine ⟨k, fun c a r => ?_⟩
  let x := (ChartSite.normalizedCochains (completedLevels D)).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  let y := (ChartSite.normalizedCochains (completedLevels (W ⋙ D))).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  have ha : (k.hom.f a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (tcs349_norm U _ _ b a).hom.app c :=
    congrArg (fun z => z.app c) (hk a)
  let l := (tcs349_curry (P := levelModules D) (U.prod (𝟭 SimplexCategory))
    (Iso.refl (levelModules (W ⋙ D)))).hom.app (c, .mk a)
  let q : ((ChartSite.normalizedCochains (completedLevels D)).X a).obj (U.obj c) ⟶
      ((completedLevels D).obj (U.obj c)).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  let q' : ((ChartSite.normalizedCochains (completedLevels (W ⋙ D))).X a).obj c ⟶
      ((completedLevels (W ⋙ D)).obj c).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  have hb : (tcs349_norm U _ _ b a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (W ⋙ D))).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p := (limit.map_π l r).trans (Category.comp_id _)
  suffices (k.hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' = x.hom.app (U.obj c) ≫ q ≫ p from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((tcs349_norm U _ _ b a).hom.app c), hb, Category.assoc, hl]
  rfl

private theorem tcs349_site :
    ∃ (t : PresentationRestriction D (W ⋙ D))
      (k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj),
      t.site.pull = siteRestriction W D ∧
      t.cech.pull = exactComparison (tcs349_pre U) (cechDiagram D) ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom)) ∧
      ∀ c (a : ℕ) r, (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let V := reindex W D
  let P := sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{0} Habiro)
  let P' := sheafToPresheaf (EtaleChart.topology (W ⋙ D)) (ModuleCat.{0} Habiro)
  let F := restrictSheaf Habiro W D
  let X := EtaleChart.structureSheaf D
  obtain ⟨s, hs, hb⟩ := tcs349_lift P P' V.op F (𝟙 _) (sectionsRestriction (A := Habiro) W D)
    (fun Z t => (limit.pre_π Z.obj V.op t).trans (Category.comp_id _).symm)
    (structureComplex D) (structureComplex (W ⋙ D))
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

  obtain ⟨k, hk⟩ := tcs349_reindexCochains U D
  obtain ⟨q, hq, hq'⟩ := tcs349_lift (𝟭 (C ⥤ ModT)) (𝟭 (C' ⥤ ModT)) U
    ((Functor.whiskeringLeft C' C ModT).obj U) (𝟙 _) (tcs349_pre U)
    (fun Z t => (limit.pre_π Z U t).trans (Category.comp_id _).symm)
    (cechDiagram D) (cechDiagram (W ⋙ D)) k

  have heq : s.pull = siteRestriction W D := by
    exact hs.trans (psn2080_site_id (sectionsRestriction (A := Habiro) W D) X)
  refine ⟨{
    U := U, V := V, site := s, cech := q
    w := fun _ => 𝟙 _
    coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := fun c a r => ?_ }, k, heq, hq, hk⟩
  · have he := hb 0
    dsimp only [Iso.app_hom, NatTrans.id_app] at he
    erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.id_comp] at he
    erw [he, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · erw [hq', NatTrans.id_app, Category.id_comp]
    exact (hk c a r).trans (Category.comp_id _).symm

end

end
section
open ChartSite
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)
variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
local notation "V₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

/-- The finite-level projections determine the chart map, by taking the residue at each
positive precision and then passing to the colimit over generating sets. -/
private theorem ccp_component (x : Label (φ ⋙ R))
    (v : ((complexAt Habiro ((V₀).obj x)).obj (cechDiagram D₀)).obj ⟶
      ((complexAt Habiro x).obj (cechDiagram D₁)).obj)
    (hv : ∀ (a : ℕ) r, v.f a ≫ projectDegree D₁ x a r =
      projectDegree D₀ ((V₀).obj x) a r) :
    v ≫ chartCochainMap (φ ⋙ R) x = chartCochainMap R ((V₀).obj x) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    let e := ((AltH).obj (habiroNerve.obj ((φ ⋙ R).obj x.chart))).extendXIso upNat (i := a) rfl
    apply (cancel_mono e.hom).mp
    have h := (Category.assoc (v.f a) ((chartCochainMap (φ ⋙ R) x).f a) e.hom).trans
      (congrArg (v.f a ≫ ·) (chartCochainMap_f (φ ⋙ R) x a))
    refine h.trans (Eq.trans ?_ (chartCochainMap_f R ((V₀).obj x) a).symm)
    let i := Functor.whiskerRight (colimit.ι (stages habiroData ((φ ⋙ R).obj x.chart)) x.generators)
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    refine congrArg (fun z => i.app (.mk a) z) ?_
    refine Subtype.ext (funext fun m => ?_)
    exact congrArg (levelResidue (φ ⋙ R) x (.mk a) m)
      (ConcreteCategory.congr_hom (hv a (OrderDual.toDual m.succPNat)) w)
  · have h0 : IsZero (((ChartSite.normalizedCochains (completedLevels D₀)).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ((V₀).obj x)).eq_of_src _ _

local notation "ModH" => (ModuleCat Habiro : Type 1)

local notation "Q₊" => DerivedCategory.Plus.Q

private theorem psn2080_compare_gen (N : NaturalComparison)
    {I J : Type} [SmallCategory I] [SmallCategory J] (U : J ⥤ I)
    (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (E : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (eq : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D = E)
    (h : SurjectivePrecision D) (h' : SurjectivePrecision E) :
    ∃ k : ((Functor.whiskeringLeft J I ModH).obj U).mapCochainComplexPlus.obj
        (cechDiagram D) ⟶ cechDiagram E,
      (siteRestriction ((U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) D ≫
        eqToHom (congrArg (fun T => siteCohomology T) eq)) ≫ (N.iso E h').hom =
        (N.iso D h).hom ≫ exactComparison (tcs349_pre U) (cechDiagram D) ≫
          (derivedLimit Habiro J).map ((Q₊).map k) ∧
      ∀ c (a : ℕ) r, HEq ((k.hom.f a).app c ≫ projectDegree E c a r)
        (projectDegree D (U.obj c) a r) := by
  subst E
  obtain ⟨t, k, hs, hq, hk⟩ := tcs349_site U D
  refine ⟨ObjectProperty.homMk k.hom, ?_, fun c a r => heq_of_eq (hk c a r)⟩
  rw [eqToHom_refl, Category.comp_id, ← hs]
  exact (N.natural D _ h h' t).symm.trans (congrArg (_ ≫ ·) hq)

private theorem psn2080_compare (N : NaturalComparison) :
    ∃ k : ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.obj (cechDiagram D₀) ⟶ cechDiagram D₁,
      siteLabelRestriction φ R rfl ≫ (N.iso D₁ (chartAlgebras_surjectivePrecision _)).hom =
        (N.iso D₀ (chartAlgebras_surjectivePrecision _)).hom ≫
          exactComparison (tcs349_pre (V₀)) (cechDiagram D₀) ≫
            (derivedLimit Habiro _).map ((Q₊).map k) ∧
      ∀ x, ((complexAt Habiro x).map k).hom ≫ (labelToRule (φ ⋙ R)).app x =
        (labelToRule R).app ((V₀).obj x) := by
  obtain ⟨k, he, hk⟩ := psn2080_compare_gen N (V₀) D₀ D₁ (towerReindex_chartAlgebras φ R)
    (chartAlgebras_surjectivePrecision _) (chartAlgebras_surjectivePrecision _)
  refine ⟨k, ?_, fun x => ?_⟩
  · simp only [siteLabelRestriction, eqToHom_refl, Category.comp_id] at he ⊢
    exact he
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (ccp_component φ R x _ (fun a r => eq_of_heq (hk x a r))))

end

section
open ChartSite
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "P₊" => DerivedCategory.Plus.ι
local notation "Cx" => CochainComplex ModH ℤ
local notation "L" C => (lim : (C ⥤ ModH) ⥤ ModH)

variable {C B : Type} [SmallCategory C] [SmallCategory B] (U : B ⥤ C)

private theorem psn2080_paste {K I : CochainComplex.Plus (C ⥤ ModH)}
    {T J : CochainComplex.Plus (B ⥤ ModH)}
    (k : ((Functor.whiskeringLeft _ _ ModH).obj U).mapCochainComplexPlus.obj K ⟶ T)
    (g : ((Functor.whiskeringLeft _ _ ModH).obj U).mapCochainComplexPlus.obj I ⟶ J)
    (a : K ⟶ I) (b : T ⟶ J)
    (h : k ≫ b = ((Functor.whiskeringLeft _ _ ModH).obj U).mapCochainComplexPlus.map a ≫ g) :
    exactComparison (tcs349_pre U) K ≫ (derivedLimit Habiro B).map ((Q₊).map k) ≫
      (derivedLimit Habiro B).map ((Q₊).map b) =
    (derivedLimit Habiro C).map ((Q₊).map a) ≫ exactComparison (tcs349_pre U) I ≫
      (derivedLimit Habiro B).map ((Q₊).map g) := by
  have hn := tcs349_natural (tcs349_pre U) a
  let F := (Q₊) ⋙ derivedLimit Habiro B
  have hh := (F.map_comp k b).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))
  exact (congrArg (exactComparison (tcs349_pre U) K ≫ ·) hh).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (derivedLimit Habiro B).map
      ((Q₊).map g)) hn.symm).trans (Category.assoc _ _ _)))

private theorem psn2080_unit {I : CochainComplex.Plus (C ⥤ ModH)}
    {J : CochainComplex.Plus (B ⥤ ModH)}
    (g : ((Functor.whiskeringLeft _ _ ModH).obj U).mapCochainComplexPlus.obj I ⟶ J) :
    (L C).rightDerivedFunctorPlusUnit.app I ≫ exactComparison (tcs349_pre U) I ≫
      (derivedLimit Habiro B).map ((Q₊).map g) =
    (Q₊).map ((tcs349_pre U).mapCochainComplexPlus.app I ≫ (L B).mapCochainComplexPlus.map g) ≫
      (L B).rightDerivedFunctorPlusUnit.app J := by
  erw [← Category.assoc, exactComparison_unit, (Q₊).map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((L B).rightDerivedFunctorPlusUnit.naturality g).symm

end

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "D" => DerivedCategory ModH

section
open ChartSite
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "P₊" => DerivedCategory.Plus.ι
local notation "L" C => (lim : (C ⥤ ModH) ⥤ ModH)

private theorem psn2080_chain {B : Type*} [Category* B] {X Y T U V W Z A : B}
    {r : X ⟶ Y} {e : X ⟶ T} {e' : Y ⟶ U} {a : T ⟶ V} {b : U ⟶ Z}
    {p : T ⟶ W} {k : W ⟶ U} {g : V ⟶ Z} {u : A ⟶ V} {w : V ⟶ A} (hw : w ≫ u = 𝟙 _)
    {v : A ⟶ Z}
    (h : r ≫ e' = e ≫ p ≫ k) (h' : p ≫ k ≫ b = a ≫ g) (h'' : u ≫ g = v) :
    r ≫ e' ≫ b = (e ≫ a ≫ w) ≫ v := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, h', ← h'', Category.assoc,
    Category.assoc, ← Category.assoc w, hw, Category.id_comp]

variable {C B : Type} [SmallCategory C] [SmallCategory B] (φ : B ⥤ C) (R : C ⥤ SmoothZ)
local notation "V₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

private theorem psn2080_transfer (N : NaturalComparison)
    {I : CochainComplex.Plus (Label R ⥤ ModH)}
    {J : CochainComplex.Plus (Label (φ ⋙ R) ⥤ ModH)}
    (a : cechDiagram D₀ ⟶ I) (b : cechDiagram D₁ ⟶ J)
    (g : ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.obj I ⟶ J)
    (z : ∀ x : Label (φ ⋙ R), habiroCohomologyComplex.obj ((φ ⋙ R).obj x.chart) ⟶
      J.obj.asFunctor.obj x)
    (hb : ∀ x, ((complexAt Habiro x).map b).hom = (labelToRule (φ ⋙ R)).app x ≫ z x)
    (ha : ∀ x, ((complexAt Habiro ((V₀).obj x)).map a).hom ≫
        ((complexAt Habiro x).map g).hom = (labelToRule R).app ((V₀).obj x) ≫ z x)
    (w : (derivedLimit Habiro _).obj ((Q₊).obj I) ⟶
      (Q₊).obj ((L (Label R)).mapCochainComplexPlus.obj I))
    (hw : w ≫ (L (Label R)).rightDerivedFunctorPlusUnit.app I = 𝟙 _) :
    siteLabelRestriction φ R rfl ≫ (N.iso D₁ (chartAlgebras_surjectivePrecision _)).hom ≫
      (derivedLimit Habiro _).map ((Q₊).map b) =
    ((N.iso D₀ (chartAlgebras_surjectivePrecision _)).hom ≫
      (derivedLimit Habiro _).map ((Q₊).map a) ≫ w) ≫
      (Q₊).map ((tcs349_pre (V₀)).mapCochainComplexPlus.app I ≫
        (L (Label (φ ⋙ R))).mapCochainComplexPlus.map g) ≫
        (L (Label (φ ⋙ R))).rightDerivedFunctorPlusUnit.app J := by
  obtain ⟨k, he, hk⟩ := psn2080_compare φ R N
  have h : k ≫ b = ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.map a ≫ g := by
    apply ObjectProperty.hom_ext
    refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun x => ?_)
    have hx := (congrArg (((complexAt Habiro x).map k).hom ≫ ·) (hb x)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z x) (hk x)).trans (ha x).symm))
    exact HomologicalComplex.congr_hom hx n
  exact psn2080_chain (g := exactComparison (tcs349_pre (V₀)) I ≫
    (derivedLimit Habiro _).map ((Q₊).map g)) hw he (psn2080_paste (V₀) k g a b h)
    (psn2080_unit (V₀) g)

end
local notation "L" C => (lim : (C ⥤ ModH) ⥤ ModH)
section
variable {C B T : Type} [SmallCategory C] [SmallCategory B] [SmallCategory T]
  {J : Type*} [Category.{0} J] [HasLimitsOfShape J Cx]
  (P : C ⥤ Cx) (E : J ⥤ Cx) (p : T ⥤ C) (V : B ⥤ T) (q : B ⥤ J)

private theorem psn2080_bridge
    (d : V ⋙ p ⋙ P ⟶ q ⋙ E)
    (s : limit P ⟶ limit E)
    (hs : ∀ x, s ≫ limit.π E (q.obj x) = limit.π P (p.obj (V.obj x)) ≫ d.app x) :
    ∀ (h : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((p ⋙ P).obj c).X n))
      (h' : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((q ⋙ E).obj c).X n))
      (g : ((Functor.whiskeringLeft _ _ ModH).obj V).mapCochainComplexPlus.obj
        (diagramPlus (p ⋙ P) h) ⟶ diagramPlus (q ⋙ E) h'),
      (∀ n x, (g.hom.f n).app x = (d.app x).f n) →
      (limit.pre P p ≫ limitToLim (p ⋙ P)) ≫
        ((tcs349_pre V).mapCochainComplexPlus.app (diagramPlus (p ⋙ P) h) ≫
         (L B).mapCochainComplexPlus.map g).hom =
        s ≫ limit.pre E q ≫ limitToLim (q ⋙ E) := by
  intro h h' g hg
  refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun x => ?_
  let e := HomologicalComplex.eval ModH (.up ℤ) n
  let F := (p ⋙ P) ⋙ e
  let G := (q ⋙ E) ⋙ e
  let u : V ⋙ F ⟶ G := g.hom.f n
  have a : ((limit.pre P p).f n ≫ limit.post (p ⋙ P) e) ≫
      (limit.pre F V ≫ limMap u) ≫ limit.π G x =
      (limit.π P (p.obj (V.obj x))).f n ≫ (d.app x).f n := by
    have he := HomologicalComplex.congr_hom (limit.pre_π P p (V.obj x)) n
    have hu : u.app x = (d.app x).f n := hg n x
    dsimp only [G, F]
    rw [Category.assoc (limit.pre ((p ⋙ P) ⋙ e) V), limMap_π, limit.pre_π_assoc, hu,
      ← Category.assoc, Category.assoc ((limit.pre P p).f n), limit.post_π]
    exact congrArg (· ≫ _) he
  have b : (s.f n ≫ (limit.pre E q).f n ≫ limit.post (q ⋙ E) e) ≫ limit.π G x =
      s.f n ≫ (limit.π E (q.obj x)).f n := by
    dsimp only [G]
    rw [Category.assoc, Category.assoc, limit.post_π]
    exact congrArg (s.f n ≫ ·) (HomologicalComplex.congr_hom (limit.pre_π E q x) n)
  exact (Category.assoc _ _ _).trans (a.trans
    ((HomologicalComplex.congr_hom (hs x) n).symm.trans b.symm))
end

/-! ### Comparing the limits before and after reindexing

Resolve the diagram of complexes on charts. Pull it back to labelled charts using the
projection that forgets generators. The projection is initial and restriction along it
preserves injectives, so this gives a comparison map to the ordinary limit of the
resolution. The lemma `transfer` describes its composite with a map of limits using
only the components at labels. We apply it both to a restriction of the same model
and to maps into independently chosen étale models.
-/

namespace DiagramMap
open ChartSite
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "P₊" => DerivedCategory.Plus.ι
local notation "Q" => DerivedCategory.Q
variable {C B : Type} [SmallCategory C] [SmallCategory B] (R : C ⥤ SmoothZ)
  (P : C ⥤ Cx) (u : R ⋙ habiroCohomologyComplex ⟶ P)

local notation "p" => projection R
private def onLabels (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) :=
  diagramPlus ((p) ⋙ P) (hb.imp fun _ h n hn c => h n hn c.chart)

private def label
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) :
    cechDiagram (chartAlgebras R) ⟶ onLabels R P hb :=
  ObjectProperty.homMk (toDiagramComplex (labelToRule R ≫ Functor.whiskerLeft (p) u))

private theorem inj
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n)) (n : ℤ) : Injective ((onLabels R P hb).obj.X n) := by
  have hp := filtered_lan_mono (p) (Masullo.ADII.Site.ChartLabels.filtered R)
  exact ((p).lanAdjunction ModH).map_injective _ (hi n)

private theorem initial : (p).Initial := by
  constructor
  intro c
  have := Masullo.ADII.Site.ChartLabels.filtered R c
  exact IsFiltered.isConnected _

private def toLim := limit.pre P (p) ≫ limitToLim ((p) ⋙ P)
private theorem toLim_iso : IsIso (toLim R P) := by
  have := initial R
  exact IsIso.comp_isIso' (Functor.Initial.limit_pre_isIso (p))
    (limitToLim_isIso ((p) ⋙ P))

private theorem unit_iso
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n)) :
    IsIso ((L (Label R)).rightDerivedFunctorPlusUnit.app (onLabels R P hb)) :=
  limit_unit_isIso _ _ (inj R P hb hi)

variable (N : NaturalComparison)

private def toDerived
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) :
    (P₊).obj (siteCohomology (chartAlgebras R)) ⟶
    (P₊).obj ((derivedLimit Habiro (Label R)).obj ((Q₊).obj (onLabels R P hb))) :=
  (P₊).map ((N.iso (chartAlgebras R) (chartAlgebras_surjectivePrecision R)).hom ≫
     (derivedLimit Habiro _).map ((Q₊).map (label R P u hb)))

private def compare
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n)) :
    (P₊).obj (siteCohomology (chartAlgebras R)) ⟶ (Q).obj (limit P) :=
  toDerived R P u N hb ≫
    (P₊).map (@inv _ _ _ _ _ (unit_iso R P hb hi)) ≫
      @inv _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ (Q) _ (toLim_iso R P))

section
variable {A E F : Type*} [Category* A] [Category* E] [Category* F]
private theorem mapped (i : A ⥤ F) {X Y Z Z' W W' V V' : A}
    {r : X ⟶ Y} {a : X ⟶ Z} {b : Z ⟶ Z'} {w : Z' ⟶ W} {l : W ⟶ W'}
    {e : Y ⟶ V} {e' : V ⟶ V'} {v : W' ⟶ V'}
    (h : r ≫ e ≫ e' = (a ≫ b ≫ w) ≫ l ≫ v) :
    i.map r ≫ i.map (e ≫ e') = i.map (a ≫ b) ≫ i.map w ≫ i.map l ≫ i.map v := by
  rw [← i.map_comp, h, i.map_comp, i.map_comp l, ← Category.assoc a, i.map_comp (a ≫ b),
    Category.assoc]

private theorem align (q : E ⥤ F) {D₁ D₂ D₃ D₄ D₅ : E}
    {s : D₁ ⟶ D₂} {t : D₁ ⟶ D₃} {l : D₃ ⟶ D₅} {k : D₂ ⟶ D₄} {k' : D₄ ⟶ D₅}
    (ht : t ≫ l = s ≫ k ≫ k') [IsIso (q.map t)]
    {X Y Z W : F} {r : X ⟶ Y} {a : X ⟶ Z} {w : Z ⟶ q.obj D₃} {e : Y ⟶ W} {v : q.obj D₅ ⟶ W}
    (h : r ≫ e = a ≫ w ≫ q.map l ≫ v) :
    r ≫ e = (a ≫ w ≫ inv (q.map t)) ≫ q.map s ≫ q.map k ≫ q.map k' ≫ v := by
  have hh : q.map s ≫ q.map k ≫ q.map k' = q.map t ≫ q.map l := by
    rw [← q.map_comp, ← q.map_comp, ← ht, q.map_comp]
  rw [h, ← Category.assoc (q.map k), ← Category.assoc (q.map s),
    hh, Category.assoc a, Category.assoc w, Category.assoc (q.map t), IsIso.inv_hom_id_assoc]
end

variable (φ : B ⥤ C)
local notation "V₀" => labelReindex φ R
local notation "D₁" => chartAlgebras (φ ⋙ R)

private theorem transfer
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    {J : Type*} [Category.{0} J] [HasLimitsOfShape J Cx]
    (E : J ⥤ Cx) (q : Label (φ ⋙ R) ⥤ J)
    (hE : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((q ⋙ E).obj c).X n))
    (d : (V₀) ⋙ (p) ⋙ P ⟶ q ⋙ E) (s : limit P ⟶ limit E)
    (hs : ∀ x, s ≫ limit.π E (q.obj x) = limit.π P (φ.obj x.chart) ≫ d.app x)
    (b : cechDiagram D₁ ⟶ diagramPlus (q ⋙ E) hE)
    (hb' : ∀ x, ((complexAt Habiro x).map b).hom =
      (labelToRule (φ ⋙ R)).app x ≫ u.app (φ.obj x.chart) ≫ d.app x) :
    (P₊).map (siteLabelRestriction φ R rfl) ≫
      (P₊).map ((N.iso D₁ (chartAlgebras_surjectivePrecision _)).hom ≫
        (derivedLimit Habiro _).map ((Q₊).map b)) =
      compare R P u N hb hi ≫ (Q).map s ≫
        (Q).map (limit.pre E q) ≫ limitToDerivedLimit (q ⋙ E) hE := by
  let g : ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.obj (onLabels R P hb) ⟶
      diagramPlus (q ⋙ E) hE :=
    ObjectProperty.homMk (toDiagramComplex (K := diagramComplex ((V₀) ⋙ (p) ⋙ P)) d)
  have hu := unit_iso R P hb hi
  have hr := toLim_iso R P
  have he := psn2080_transfer φ R N (label R P u hb) b g
    (fun x => u.app (φ.obj x.chart) ≫ d.app x) hb'
    (fun x => Category.assoc ((labelToRule R).app ((V₀).obj x)) _ _)
    (@inv _ _ _ _ _ hu) (@IsIso.inv_hom_id _ _ _ _ _ hu)
  have ht := psn2080_bridge P E (p) (V₀) q d s hs
    (hb.imp fun _ h n hn c => h n hn c.chart) hE g (fun _ _ => rfl)
  have hh : IsIso ((Q).map (limit.pre P (p) ≫ limitToLim ((p) ⋙ P))) :=
    @Functor.map_isIso _ _ _ _ _ _ (Q) _ hr
  exact align (Q) ht (mapped (P₊) he)

private theorem transfer_pre
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n)) :
    (P₊).map (siteLabelRestriction φ R rfl) ≫
      toDerived (φ ⋙ R) (φ ⋙ P) (Functor.whiskerLeft φ u) N
        (hb.imp fun _ h n hn c => h n hn (φ.obj c)) =
      compare R P u N hb hi ≫ (Q).map (limit.pre P φ) ≫
      (Q).map (limit.pre (φ ⋙ P) (projection (φ ⋙ R))) ≫
        limitToDerivedLimit (projection (φ ⋙ R) ⋙ φ ⋙ P)
          (hb.imp fun _ h n hn c => h n hn (φ.obj c.chart)) := by
  let hB : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((φ ⋙ P).obj c).X n) :=
    hb.imp fun _ h n hn c => h n hn (φ.obj c)
  exact transfer R P u N φ hb hi (φ ⋙ P) (projection (φ ⋙ R))
    (hB.imp fun _ h n hn c => h n hn c.chart)
    (𝟙 _) (limit.pre P φ)
    (fun x => (limit.pre_π P φ x.chart).trans (Category.comp_id _).symm)
    (label (φ ⋙ R) (φ ⋙ P) (Functor.whiskerLeft φ u) hB)
    (fun x => congrArg ((labelToRule (φ ⋙ R)).app x ≫ ·) (Category.comp_id _).symm)

variable {t : Polynomial ℤ}
local notation "redH" => derivedReduction scalar[t]

private theorem toDerived_reduction_at (ht : IsTaylorOrCyclotomic t)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((redH).map ((Q).map (u.app c)))) :
    IsIso ((redH).map (toDerived R P u N hb)) := by
  have hred := psn1967_derived_reduction_at ht (label R P u hb) (inj R P hb hi) (fun ℓ => by
    let F := (Q) ⋙ redH
    exact (congrArg IsIso (F.map_comp ((labelToRule R).app ℓ) (u.app ℓ.chart))).mpr
      (IsIso.comp_isIso' (psn1967_label_reduction_at ht R ℓ) (hu ℓ.chart)))
  let F := (P₊) ⋙ redH
  let a := (N.iso (chartAlgebras R) (chartAlgebras_surjectivePrecision R)).hom
  let b := (derivedLimit Habiro _).map ((Q₊).map (label R P u hb))
  exact (congrArg IsIso (F.map_comp a b)).mpr (IsIso.comp_isIso' (F.map_isIso a) hred)

private theorem toDerived_reduction
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((derivedReduction H).map ((Q).map (u.app c)))) :
    IsIso ((derivedReduction H).map (toDerived R P u N hb)) :=
  toDerived_reduction_at R P u N isTaylorOrCyclotomic_h hb hi hu

private theorem compare_reduction_at (ht : IsTaylorOrCyclotomic t)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((redH).map ((Q).map (u.app c)))) :
    IsIso ((redH).map (compare R P u N hb hi)) := by
  have h₁ := unit_iso R P hb hi
  have h₂ := toLim_iso R P
  have hv := toDerived_reduction_at R P u N ht hb hi hu
  let w := @inv _ _ _ _ _ h₁
  let t := @inv _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ (Q) _ h₂)
  have hw : IsIso w := by dsimp only [w]; infer_instance
  have ht : IsIso t := by dsimp only [t]; infer_instance
  have hwt : IsIso ((P₊).map w ≫ t) := IsIso.comp_isIso' ((P₊).map_isIso w) ht
  exact (congrArg IsIso ((redH).map_comp (toDerived R P u N hb) ((P₊).map w ≫ t))).mpr
    (IsIso.comp_isIso' hv (@Functor.map_isIso _ _ _ _ _ _ (redH) _ hwt))

private theorem compare_reduction
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((derivedReduction H).map ((Q).map (u.app c)))) :
    IsIso ((derivedReduction H).map (compare R P u N hb hi)) :=
  compare_reduction_at R P u N isTaylorOrCyclotomic_h hb hi hu

private theorem sections_iso
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n)) :
    IsIso ((Q).map (limit.pre P (p)) ≫
      limitToDerivedLimit ((p) ⋙ P) (hb.imp fun _ h n hn c => h n hn c.chart)) := by
  have := initial R
  have hp : IsIso (limit.pre P (p)) := Functor.Initial.limit_pre_isIso (p)
  have hl := limitToLim_isIso ((p) ⋙ P)
  have hv := unit_iso R P hb hi
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ (Q) _ hp)
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ (Q) _ hl)
      (@Functor.map_isIso _ _ _ _ _ _ (P₊) _ hv))

include u N in
private theorem restriction_reduction_at (ht : IsTaylorOrCyclotomic t)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((redH).map ((Q).map (u.app c))))
    (htarget : ∀ n, Injective ((diagramComplex (φ ⋙ P)).X n)) (hs : IsIso (limit.pre P φ)) :
    IsIso ((redH).map ((P₊).map (siteLabelRestriction φ R rfl))) := by
  let hB : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((φ ⋙ P).obj c).X n) :=
    hb.imp fun _ h n hn c => h n hn (φ.obj c)
  let b := toDerived (φ ⋙ R) (φ ⋙ P) (Functor.whiskerLeft φ u) N hB
  have hb' : IsIso ((redH).map b) :=
    toDerived_reduction_at (φ ⋙ R) (φ ⋙ P) (Functor.whiskerLeft φ u) N ht hB htarget (fun c => hu (φ.obj c))
  have he := transfer_pre R P u N φ hb hi
  let a := (P₊).map (siteLabelRestriction φ R rfl)
  let c := compare R P u N hb hi
  have hc : IsIso ((redH).map c) := compare_reduction_at R P u N ht hb hi hu
  have hq := sections_iso (φ ⋙ R) (φ ⋙ P) hB htarget
  have hs' := (Q).map_isIso (limit.pre P φ)
  have h : IsIso ((redH).map a ≫ (redH).map b) := by
    have hcomp := ((redH).map_comp a b).symm.trans
      ((congrArg (redH).map he).trans ((redH).map_comp c _))
    exact (congrArg IsIso hcomp).mpr (IsIso.comp_isIso' hc
      (@Functor.map_isIso _ _ _ _ _ _ (redH) _ (IsIso.comp_isIso' hs' hq)))
  exact IsIso.of_isIso_comp_right ((redH).map a) ((redH).map b)

include u N in
private theorem restriction_reduction
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (hu : ∀ c, IsIso ((derivedReduction H).map ((Q).map (u.app c))))
    (ht : ∀ n, Injective ((diagramComplex (φ ⋙ P)).X n)) (hs : IsIso (limit.pre P φ)) :
    IsIso ((derivedReduction H).map ((P₊).map (siteLabelRestriction φ R rfl))) :=
  restriction_reduction_at R P u N φ isTaylorOrCyclotomic_h hb hi hu ht hs

end DiagramMap

section
variable {X Y : SmSch} (f : X ⟶ Y) (N : NaturalComparison) (M : HabiroModel)
local notation "P₊" => DerivedCategory.Plus.ι
local notation "Q" => DerivedCategory.Q
local notation "R₀" => jointRings f

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Apply the joint
restriction comparison at any cyclotomic or Taylor divisor for which the
unit on each chart is inverted. -/
public theorem targetRestrictionO_reduction_at {t : Polynomial ℤ} (ht : IsTaylorOrCyclotomic t)
    (P : JointChart f ⥤ Cx) (u : (R₀) ⋙ habiroCohomologyComplex ⟶ P)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (htarget : ∀ n, Injective ((diagramComplex (targetCharts f ⋙ P)).X n))
    (hu : ∀ c, IsIso ((derivedReduction scalar[t]).map ((Q).map (u.app c))))
    (hs : IsIso (limit.pre P (targetCharts f))) :
    IsIso ((derivedReduction scalar[t]).map ((P₊).map (targetRestrictionO f))) := by
  obtain ⟨N⟩ := nonempty_naturalComparison
  exact DiagramMap.restriction_reduction_at (R₀) P u N (targetCharts f) ht hb hi hu htarget hs

/-- Restriction from the joint diagram to the target is an isomorphism after
derived reduction when computed on a model satisfying étale descent. -/
public theorem targetRestrictionO_reduction
    (P : JointChart f ⥤ Cx) (u : (R₀) ⋙ habiroCohomologyComplex ⟶ P)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (ht : ∀ n, Injective ((diagramComplex (targetCharts f ⋙ P)).X n))
    (hu : ∀ c, IsIso ((derivedReduction H).map ((Q).map (u.app c))))
    (hs : IsIso (limit.pre P (targetCharts f))) :
    IsIso ((derivedReduction H).map ((P₊).map (targetRestrictionO f))) :=
  targetRestrictionO_reduction_at f isTaylorOrCyclotomic_h P u hb hi ht hu hs

private theorem cancel_labels (Z : SmSch) {T : DerivedCategory.Plus ModH}
    (a : T ⟶ cohomology Z) (b : (P₊).obj T ⟶ M.sections Z)
    (h : (P₊).map a ≫ (P₊).map
      ((N.iso (diagram Z) (chartAlgebras_surjectivePrecision (etaleRings Z))).hom ≫
        (ChartSite.derivedLimit Habiro (Label (etaleRings Z))).map
          (DerivedCategory.Plus.Q.map (M.labelMap Z))) =
      b ≫ M.sectionsToLabels Z) :
    (P₊).map a ≫ siteToEtale N M Z = b := by
  have := M.sectionsToLabels_isIso Z
  rw [siteToEtale, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem source_square
    (P : JointChart f ⥤ Cx) (u : (R₀) ⋙ habiroCohomologyComplex ⟶ P)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (d : sourceCharts f ⋙ P ⟶ chartScheme X ⋙ (M.model X).val)
    (s : limit P ⟶ limit (M.model X).val)
    (h : ∀ i, u.app ((sourceCharts f).obj i) ≫ d.app i =
      (M.model X).unit.app ((chartScheme X).obj i))
    (hs : ∀ i, s ≫ limit.π (M.model X).val ((chartScheme X).obj i) =
      limit.π P ((sourceCharts f).obj i) ≫ d.app i) :
    (P₊).map (sourceRestrictionO f) ≫ siteToEtale N M X =
      DiagramMap.compare (R₀) P u N hb hi ≫ (Q).map s := by
  apply cancel_labels N M X
  refine Eq.trans ?_ (Category.assoc (DiagramMap.compare (R₀) P u N hb hi)
    ((Q).map s) (M.sectionsToLabels X)).symm
  exact DiagramMap.transfer (R₀) P u N (sourceCharts f) hb hi
    (M.model X).val (forgetGenerators X) (M.onLabels_bounded X)
    (Functor.whiskerLeft (projection (etaleRings X)) d) s (fun x => hs x.chart) (M.labelMap X)
    (fun x => congrArg ((labelToRule (etaleRings X)).app x ≫ ·) (h x.chart).symm)

private theorem target_square
    (P : JointChart f ⥤ Cx) (u : (R₀) ⋙ habiroCohomologyComplex ⟶ P)
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n))
    (hi : ∀ n, Injective ((diagramComplex P).X n))
    (d : targetCharts f ⋙ P ⟶ chartScheme Y ⋙ (M.model Y).val)
    (s : limit P ⟶ limit (M.model Y).val)
    (h : ∀ i, u.app ((targetCharts f).obj i) ≫ d.app i =
      (M.model Y).unit.app ((chartScheme Y).obj i))
    (hs : ∀ i, s ≫ limit.π (M.model Y).val ((chartScheme Y).obj i) =
      limit.π P ((targetCharts f).obj i) ≫ d.app i) :
    (P₊).map (targetRestrictionO f) ≫ siteToEtale N M Y =
      DiagramMap.compare (R₀) P u N hb hi ≫ (Q).map s := by
  apply cancel_labels N M Y
  refine Eq.trans ?_ (Category.assoc (DiagramMap.compare (R₀) P u N hb hi)
    ((Q).map s) (M.sectionsToLabels Y)).symm
  exact DiagramMap.transfer (R₀) P u N (targetCharts f) hb hi
    (M.model Y).val (forgetGenerators Y) (M.onLabels_bounded Y)
    (Functor.whiskerLeft (projection (etaleRings Y)) d) s (fun x => hs x.chart) (M.labelMap Y)
    (fun x => congrArg ((labelToRule (etaleRings Y)).app x ≫ ·) (h x.chart).symm)

/-- The site maps agree with the pullback over ℋ on sections from the joint diagram.
Both factorizations use the same resolution of the unlabelled diagram. -/
public theorem siteToEtale_joint :
    (P₊).map (sourceRestrictionO f) ≫ siteToEtale N M X =
      (P₊).map (targetRestrictionO f) ≫ siteToEtale N M Y ≫ M.pullback f := by
  obtain ⟨P, u, dx, dy, sx, sy, hb, hi, hx, hy, hsx, hsy, he⟩ := jointResolution_branches f M
  rw [source_square f N M P u hb hi dx sx hx hsx, ← Category.assoc,
    target_square f N M P u hb hi dy sy hy hsy]
  exact (congrArg (DiagramMap.compare (R₀) P u N hb hi ≫ ·) he).trans
    (Category.assoc _ ((Q).map sy) (M.pullback f)).symm

end

end Masullo.Complete.CrystallineSite.PairedSite
