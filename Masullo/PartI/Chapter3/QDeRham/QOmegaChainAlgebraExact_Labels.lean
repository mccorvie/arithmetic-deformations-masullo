module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
public import Masullo.PartI.Chapter2.CrystallineSite.ComparisonExact
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Paired_Imports

/-!
# The specified map on labelled presentations

Complete I.2.1.2.1 and (I.2.3.1.3). The isomorphism on sections must
be induced by the same map on labels as the map to the étale model.
We use the calculation of PairedSiteNaturalityExact_Comparison through
the stage isomorphism, then identify the completion units before reduction.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired
open Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory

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

private theorem coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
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

private theorem stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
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

private theorem stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit => Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

-- Enumerating a generating set gives a list without repetitions. Its substitution
-- to the set of values is invertible even before totalization.
section Independence

local notation "S" => Polynomial ℤ
local notation "NormH" => Scholze.RelNormalization.functor Habiro
local notation "Tot" => ((NormH) ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
open scoped Classical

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

end Independence

private theorem extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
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

private def term (M : CosimplicialObject ModH) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ≅ (complex M).X a := by
  cases a <;> exact Iso.refl _

private theorem term_spec (M : CosimplicialObject ModH) (a : ℕ) :
    (term M a).hom ≫ (inclusion M).f a = normalizedIncl M a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (inclusion_apply M a ((term M a).hom x)).trans ?_
  cases a <;> rfl

private theorem norm_iso :
    let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
    let K := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    ∃ k : ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ≅
        (complex M).extend upNat, ∀ a : ℕ,
      k.hom.f a ≫ ((complex M).extendXIso upNat (i := a) rfl).hom =
        (K.extendXIso upNat (i := a) rfl).hom.app ℓ ≫ (term M a).hom := by
  intro M K
  refine extend ((evaluation _ ModH).obj ℓ) K (complex M) (term M) ?_
  intro a
  have hm : Mono ((inclusion M).f (a+1)) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y e => Subtype.ext ((inclusion_apply M _ x).symm.trans (e.trans (inclusion_apply M _ y))))
  apply (cancel_mono ((inclusion M).f (a+1))).mp
  erw [Category.assoc, Category.assoc, ← (inclusion M).comm, ← Category.assoc,
    term_spec, term_spec]
  exact (normalizedIncl_d R ℓ a).symm

private def normalizedMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (norm_iso R ℓ).choose.hom ≫ HomologicalComplex.extendMap
    (Scholze.RelNormalization.map (chartNerveMap R ℓ) ≫
      inclusion (habiroNerve.obj (R.obj ℓ.chart))) upNat

private theorem normalizedMap_f (a : ℕ) :
    (normalizedMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  let M := (ChartSite.completedLevels (chartAlgebras R)).obj ℓ
  have h := (norm_iso R ℓ).choose_spec a
  erw [normalizedMap, map_inclusion, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ upNat (i := a) (i' := (a : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (term M a).hom,
    term_spec]
  rfl

private theorem comparison_eq :
    chartCochainMap R ℓ = normalizedMap R ℓ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact (cancel_mono (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso
      upNat (i := a) rfl).hom).mp
        ((chartCochainMap_f R ℓ a).trans (normalizedMap_f R ℓ a).symm)
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

end Normalization

section LabelIso

local notation "Tot" => (Scholze.RelNormalization.functor Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q)

private theorem stage_unit (A : SmoothZ) (W : generatingSets A.obj) :
    IsIso ((Tot).map (Functor.whiskerRight (colimit.ι (stages habiroData A) W) U₀) ≫
      normalizedCommonInclusion A ≫
        cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
  have h := stage_independent A W
  erw [← normalizedCommonInclusion_unit A] at h
  exact h

private theorem chart_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map (chartCochainMap R ℓ) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj (R.obj ℓ.chart))) := by
  let A := R.obj ℓ.chart
  let k := (norm_iso R ℓ).choose
  let t := chartStageMap R ℓ
  let u := Functor.whiskerRight (colimit.ι (stages habiroData A) ℓ.generators) U₀
  let i := Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A)
  have ht : IsIso t := stage_iso R ℓ
  have hh : IsIso (DerivedCategory.Q.map k.hom ≫ (Tot).map t ≫ (Tot).map u ≫
      (Qℕ).map i ≫ cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) :=
    IsIso.comp_isIso' (DerivedCategory.Q.map_isIso k.hom)
      (IsIso.comp_isIso' ((Tot).map_isIso t) (stage_unit A ℓ.generators))
  have he : chartCochainMap R ℓ =
      k.hom ≫ ((upNat).extendFunctor ModH).map
        ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i) :=
    comparison_eq R ℓ
  erw [he, DerivedCategory.Q.map_comp]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Qℕ).map
      ((Scholze.RelNormalization.functor Habiro).map (t ≫ u) ≫ i)) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Qℕ)]
  suffices IsIso ((DerivedCategory.Q.map k.hom ≫ (Tot).map (t ≫ u) ≫ (Qℕ).map i) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) from this
  erw [Functor.map_comp (Tot), Category.assoc, Category.assoc, Category.assoc]
  exact hh

private theorem label_iso {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    IsIso (DerivedCategory.Q.map ((labelToRule R).app ℓ)) := by
  let A := R.obj ℓ.chart
  let K := (derivedTotalFunctor habiroData).obj A
  let u := DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A)
  have hu : IsIso u := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (Comparison.actual_unit A)
  have hc : IsCyclotomicallyComplete K := by
    intro W hw f
    apply (cancel_mono u).mp
    exact ((habiroCohomologyComplex_isCyclotomicCompletion A).complete W hw (f ≫ u)).trans
      (zero_comp : (0 : W ⟶ _) ≫ u = 0).symm
  have := isIso_cyclotomicCompletionUnit_app hc
  have hi := (isIso_comp_right_iff _ (cyclotomicCompletionUnit.app K)).mp (chart_iso R ℓ)
  exact (congrArg IsIso (DerivedCategory.Q.map_comp (chartCochainMap R ℓ)
    (habiroCohomologyComplexUnit.app A))).mpr (IsIso.comp_isIso' hi hu)

end LabelIso
end

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "Q" => DerivedCategory.Q (C := ModH)
local notation "ι" => DerivedCategory.Plus.ι

section
variable {C : Type} [SmallCategory C]

private theorem natural {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    ChartSite.derivedLimitAt Habiro K c ≫
      DerivedCategory.Plus.Q.map ((ChartSite.complexAt Habiro c).map f) =
      (ChartSite.derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map f) ≫
        ChartSite.derivedLimitAt Habiro L c := by
  erw [ChartSite.derivedLimitAt_def, ChartSite.derivedLimitAt_def, Category.assoc,
    ← Category.assoc ((ChartSite.derivedLimit Habiro C).map _)]
  refine Eq.trans ?_ (congrArg (· ≫ (ChartSite.derivedEvaluationIso Habiro L c).inv)
    ((NatTrans.rightDerivedFunctorPlus (ChartSite.limProjection Habiro c)).naturality
      (DerivedCategory.Plus.Q.map f))).symm
  erw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (Iso.inv_comp_eq (ChartSite.derivedEvaluationIso Habiro K c)).mpr
  erw [← Category.assoc]
  exact (Iso.eq_comp_inv (ChartSite.derivedEvaluationIso Habiro L c)).mpr
    (((evaluation C ModH).obj c).rightDerivedFunctorPlusUnit.naturality f)

private theorem proj (G : C ⥤ Cx) (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (c : C) :
    limitToDerivedLimit G hb ≫ DerivedCategory.Plus.ι.map
      (ChartSite.derivedLimitAt Habiro (diagramPlus G hb) c) =
        DerivedCategory.Q.map (limit.π G c) := by
  erw [limitToDerivedLimit, Category.assoc, ← Functor.map_comp, ChartSite.derivedLimitAt_unit]
  let u := ((NatTrans.mapCochainComplexPlus (ChartSite.limProjection Habiro c)).app
    (diagramPlus G hb)).hom
  have hu : limitToLim G ≫ u = limit.π G c :=
    HomologicalComplex.hom_ext _ _ fun n => limit.post_π G (HomologicalComplex.eval _ _ n) c
  exact (DerivedCategory.Q.map_comp (limitToLim G) u).symm.trans
    (congrArg DerivedCategory.Q.map hu)

/-- On a bounded below diagram of complexes, the map from ordinary to
derived limit is natural in every strict morphism of diagrams. -/
public theorem limit_natural {G H : C ⥤ Cx} (d : G ⟶ H)
    (hg : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (hh : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((H.obj c).X n)) :
    let v : diagramPlus G hg ⟶ diagramPlus H hh := ObjectProperty.homMk (toDiagramComplex d)
    (Q).map (limMap d) ≫ limitToDerivedLimit H hh =
      limitToDerivedLimit G hg ≫ (ι).map ((ChartSite.derivedLimit Habiro C).map
        (DerivedCategory.Plus.Q.map v)) := by
  intro v
  let L := (lim : (C ⥤ ModH) ⥤ ModH)
  have h : limMap d ≫ limitToLim H =
      limitToLim G ≫ (L.mapCochainComplexPlus.map v).hom := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH (.up ℤ) n)).hom.naturality d
  have e := congrArg (ι).map (L.rightDerivedFunctorPlusUnit.naturality v)
  rw [Functor.map_comp, Functor.map_comp] at e
  erw [limitToDerivedLimit, limitToDerivedLimit, Category.assoc, ← e,
    ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  rfl

end

section
variable (N : NaturalComparison) (M : HabiroModel) (X : SmSch)
local notation "p" => forgetGenerators X
local notation "L" => ChartSite.derivedLimit Habiro (Label (etaleRings X))
local notation "e₀" => N.iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))

private theorem unit_iso (B : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso ((Q).map (B.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight B.unit (HomologicalComplex.homologyFunctor ModH (.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (B.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private theorem limit_iso (B : HyperModel ⊥ (chartRule X))
    (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((((p) ⋙ B.val).obj c).X n)) :
    IsIso (limitToDerivedLimit ((p) ⋙ B.val) hb) := by
  let b := projection (etaleRings X)
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  have := filtered_lan_mono b (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))
  let G := (p) ⋙ B.val
  have hi (n : ℤ) : Injective ((diagramPlus G hb).obj.X n) :=
    (b.lanAdjunction ModH).map_injective _
      ((e.symm.toAdjunction.whiskerLeft ModH).map_injective _
        ((sheafificationAdjunction ⊥ ModH).map_injective _ (B.injective n)))
  have ht := limit_unit_isIso (lim : (Label (etaleRings X) ⥤ ModH) ⥤ _) (diagramPlus G hb) hi
  have hi := limitToLim_isIso G
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ hi)
    (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ ht)

private theorem label_comparison (B : HyperModel ⊥ (chartRule X))
    (d : B.val ⟶ (M.model X).val) (hd : B.unit ≫ d = (M.model X).unit) :
    ∃ s : (ι).obj (cohomology X) ≅ B.sections,
      s.hom ≫ (Q).map (limMap d) = siteToEtale N M X ∧
      ∀ ℓ : Label (etaleRings X),
        s.hom ≫ (Q).map (limit.π B.val ((p).obj ℓ)) =
          (ι).map (e₀).hom ≫ labelProjection X ℓ ≫
            (Q).map ((labelToRule (etaleRings X)).app ℓ) ≫ (Q).map (B.unit.app ((p).obj ℓ)) := by
  let G := (p) ⋙ B.val
  have hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n) :=
    B.bounded.imp fun _ h n hn c => h n hn ((p).obj c)
  let a := labelToRule (etaleRings X) ≫ Functor.whiskerLeft (p) B.unit
  let k : labelComplex X ⟶ diagramPlus G hb := ObjectProperty.homMk (toDiagramComplex a)
  have hk : QuasiIso k.hom := (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (a.app c)).mp (by
      exact (congrArg IsIso ((Q).map_comp ((labelToRule (etaleRings X)).app c)
        (B.unit.app ((p).obj c)))).mpr
          (IsIso.comp_isIso' (label_iso _ c) (unit_iso X B ((p).obj c))))
  have hki : IsIso (DerivedCategory.Plus.Q.map k) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hk
  have := limit_iso X B hb
  have : IsIso (limit.pre B.val (p)) := Functor.Initial.limit_pre_isIso (p)
  let t := asIso ((Q).map (limit.pre B.val (p)) ≫ limitToDerivedLimit G hb)
  let s := (ι).mapIso ((e₀) ≪≫ (L).mapIso (@asIso _ _ _ _ _ hki)) ≪≫ t.symm
  have st : s.hom ≫ t.hom =
      (ι).map (e₀).hom ≫ (ι).map ((L).map (DerivedCategory.Plus.Q.map k)) := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, t.inv_hom_id, Category.comp_id,
      Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
    rfl
  refine ⟨s, ?_, fun c => ?_⟩
  · let v : diagramPlus G hb ⟶ diagramPlus (M.onLabels X) (M.onLabels_bounded X) :=
      ObjectProperty.homMk (toDiagramComplex (Functor.whiskerLeft (p) d))
    have kv : k ≫ v = M.labelMap X := by
      apply ObjectProperty.hom_ext
      apply HomologicalComplex.hom_ext
      intro n
      apply NatTrans.ext
      funext c
      exact congrArg (fun f => (f.app c).f n)
        ((Category.assoc _ _ _).trans (congrArg (labelToRule (etaleRings X) ≫ ·)
          ((Functor.whiskerLeft_comp (p) B.unit d).symm.trans
            (congrArg (Functor.whiskerLeft (p)) hd))))
    have pre : limMap d ≫ limit.pre (M.model X).val (p) =
        limit.pre B.val (p) ≫ limMap (Functor.whiskerLeft (p) d) := by
      apply limit.hom_ext
      intro c
      erw [Category.assoc, limit.pre_π, limMap_π, Category.assoc, limMap_π, limit.pre_π_assoc]
      rfl
    have := M.sectionsToLabels_isIso X
    apply (cancel_mono (M.sectionsToLabels X)).mp
    erw [siteToEtale, Category.assoc s.hom, Category.assoc _ (inv (M.sectionsToLabels X)),
      IsIso.inv_hom_id, Category.comp_id,
      HabiroModel.sectionsToLabels, ← Category.assoc ((Q).map (limMap d)),
      ← (Q).map_comp, pre, (Q).map_comp, Category.assoc _ ((Q).map (limMap _)),
      limit_natural _ hb _, ← Category.assoc ((Q).map (limit.pre _ _))]
    change s.hom ≫ t.hom ≫ (ι).map ((L).map (DerivedCategory.Plus.Q.map v)) = _
    erw [← Category.assoc s.hom, st, ← (ι).map_comp, ← (ι).map_comp, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, kv]
    rfl
  · let q := (ι).map (ChartSite.derivedLimitAt Habiro (diagramPlus G hb) c)
    have ht : t.hom ≫ q = (Q).map (limit.π B.val ((p).obj c)) := by
      erw [Category.assoc, proj, ← (Q).map_comp, limit.pre_π]
    have hn := congrArg (ι).map (natural k c)
    rw [Functor.map_comp, Functor.map_comp] at hn
    erw [← ht, ← Category.assoc, st, Category.assoc]
    refine congrArg ((ι).map (e₀).hom ≫ ·) (hn.symm.trans ?_)
    exact congrArg (labelProjection X c ≫ ·)
      ((Q).map_comp ((labelToRule (etaleRings X)).app c) (B.unit.app ((p).obj c)))

end

/-- Paper: Complete (I.2.3.1.3), p. 63. Identify the map on site sections
using the actual comparison of labelled diagrams. -/
public theorem site (N : NaturalComparison) (M : HabiroModel) (X : SmSch)
    (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val)
    (hd : B.unit ≫ d = (M.model X).unit)
    {K : Cx} (c : ∀ U : X.obj.AffineEtale, (Q).obj K ⟶ (Q).obj ((chartRule X).obj (op U)))
    (e : (Q).obj K ≅ B.sections)
    (he : ∀ U, c U ≫ (Q).map (B.unit.app (op U)) = e.hom ≫ (Q).map (limit.π B.val (op U)))
    (hc : ∀ T : HyperModel ⊥ (chartRule X), ∃ t : (Q).obj K ≅ T.sections,
      ∀ U, c U ≫ (Q).map (T.unit.app (op U)) = t.hom ≫ (Q).map (limit.π T.val (op U))) :
    ∃ i : (Q).obj K ≅ (ι).obj (cohomology X),
      IsChartProjection X (fun U => i.inv ≫ c U) ∧
      e.hom ≫ (Q).map (limMap d) = i.hom ≫ siteToEtale N M X := by
  obtain ⟨s, hs, hp⟩ := label_comparison N M X B d hd
  let v := labelToRule (etaleRings X)
  let κ : labelFunctor X ≅ forgetGenerators X ⋙ chartRule X ⋙ DerivedCategory.Q :=
    @asIso _ _ _ _ (Functor.whiskerRight v DerivedCategory.Q)
      ((NatTrans.isIso_iff_isIso_app _).mpr (label_iso _))
  obtain ⟨ν, hν, hn⟩ := N.unit (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))
  refine ⟨e ≪≫ s.symm, ⟨ν, _, κ, hν, hn, ?_, ?_⟩, ?_⟩
  · intro ℓ
    have := unit_iso X B (op (labelChart ℓ))
    apply (cancel_mono ((Q).map (B.unit.app (op (labelChart ℓ))))).mp
    erw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc,
      hp, Category.assoc, Category.assoc]
    rfl
  · intro T
    obtain ⟨t, ht⟩ := hc T
    exact ⟨(e ≪≫ s.symm).symm ≪≫ t, fun U => by
      erw [Category.assoc, ht]
      exact (Category.assoc _ _ _).symm⟩
  · erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hs, Iso.inv_hom_id_assoc]
    rfl

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired
