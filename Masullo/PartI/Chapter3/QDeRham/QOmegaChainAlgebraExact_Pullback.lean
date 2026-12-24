module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Models
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Paired_Imports

/-!
# Cancellation over the category of pairs of charts

Complete §I.2.3.1. Adapt the density argument of
PairedSiteNaturalityExact_Models to maps from arbitrary diagrams.
Push the model on X to Y before cancelling a local equivalence on Y.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired
open Masullo.Complete.CrystallineSite.PairedSite
open Masullo.Complete.UncompletedCrystalline Stacks.EtaleCohomology

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
variable {X Y : SmSch} (f : X ⟶ Y)

private def asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)
private def sheafComplex {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) (hF : ∀ n, Presheaf.IsSheaf J (termPresheaf F n)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf F n, hF n⟩
  d i j := ⟨(asComplex F).d i j⟩
  shape i j hij := Sheaf.hom_ext ((asComplex F).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((asComplex F).d_comp_d i j k)

local notation "sp" X => Scheme.AffineEtale.Spec X
local notation "J₀" X => Scheme.AffineEtale.topology X

-- Extend a model from affine objects to the small étale site.
private structure Extension (X : SmSch)
    (M : HyperModel (J₀ X.obj) (chartRule X)) where
  val : X.obj.Etaleᵒᵖ ⥤ Cx
  iso : M.val ≅ (sp X.obj).op ⋙ val
  sheaf : ∀ n, Presheaf.IsSheaf X.obj.smallEtaleTopology (termPresheaf val n)
  inj : ∀ n, Injective (⟨_, sheaf n⟩ : Sheaf X.obj.smallEtaleTopology ModH)
  bounded : ∃ m : ℤ, ∀ n < m, ∀ U, IsZero ((val.obj U).X n)

private theorem equiv_zero {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (E : A ≌ B) : E.functor.PreservesZeroMorphisms :=
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  inferInstance

private theorem extend_model (X : SmSch) (M : HyperModel (J₀ X.obj) (chartRule X)) :
    Nonempty (Extension X M) := by
  let E := Scheme.AffineEtale.sheafEquiv X.obj ModH
  have := equiv_zero E
  have : E.inverse.PreservesZeroMorphisms := equiv_zero E.symm
  let I := sheafComplex M.val M.isSheaf
  let K := (E.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let V := ((sheafToPresheaf X.obj.smallEtaleTopology ModH).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let G := V.asFunctor
  let e : I ≅ (E.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun n => E.unitIso.app (I.X n))
      (fun i j _ => (E.unitIso.hom.naturality (I.d i j)).symm)
  let W := (sheafToPresheaf (J₀ X.obj) ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := X.obj.AffineEtaleᵒᵖ) (V := ModH) (c := ComplexShape.up ℤ)
  refine ⟨⟨G, B.mapIso (W.mapIso e), fun n => (K.X n).property,
    fun n => E.functor.injective_obj_of_injective (M.injective n), ?_⟩⟩
  obtain ⟨m, hm⟩ := M.bounded
  refine ⟨m, fun n hn U => ?_⟩
  have hz : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext A
    exact (hm n hn A).eq_of_src _ _
  exact ((evaluation _ ModH).obj U).map_isZero ((sheafToPresheaf _ _).map_isZero
    (E.functor.map_isZero hz))

variable {M : HyperModel (J₀ X.obj) (chartRule X)}

private def push (P : Extension X M) : Y.obj.AffineEtaleᵒᵖ ⥤ Cx :=
  (sp Y.obj).op ⋙ (smallEtaleBaseChange f.hom).op ⋙ P.val

private theorem push_inj (P : Extension X M) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf (J₀ Y.obj) (termPresheaf (push f P) n),
      Injective (⟨_, h⟩ : Sheaf (J₀ Y.obj) ModH) := by
  let I : Sheaf X.obj.smallEtaleTopology ModH := ⟨_, P.sheaf n⟩
  have := affineEtale_preserves Y.obj (J := WalkingCospan)
  have := affineEtale_preserves Y.obj (J := WalkingParallelPair)
  let u := (sp Y.obj) ⋙ smallEtaleBaseChange f.hom
  let E := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let F := (smallEtaleBaseChange f.hom).sheafPushforwardContinuous ModH
    Y.obj.smallEtaleTopology X.obj.smallEtaleTopology
  refine ⟨(E.inverse.obj (F.obj I)).property, ?_⟩
  apply (sheafToPresheaf _ _).injective_of_map_injective
  exact affineEtale_injective Y.obj u Habiro I.obj
    ((sheafificationAdjunction _ _).map_injective I (P.inj n))

private theorem pc_sheaf (P : Extension X M) : Presheaf.IsSheaf X.obj.smallEtaleTopology P.val := by
  refine (Presheaf.isSheaf_iff_isLimit _ _).mpr fun U S hS => ?_
  refine ⟨HomologicalComplex.isLimitOfEval _ _ fun n => ?_⟩
  exact ((Presheaf.isSheaf_iff_isLimit _ _).mp (P.sheaf n) S hS).some

-- Yoneda and density express sections over any étale object as compatible
-- families over the affine objects mapping to it.
private theorem pc_glue {A B T : Type*} [Category.{0} A] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology B) (u : A ⥤ B) [u.IsCoverDense J] [u.IsLocallyFull J]
    (G : Bᵒᵖ ⥤ T) (hG : Presheaf.IsSheaf J G) (W : B) (L : T)
    (a : ∀ V, (u.obj V ⟶ W) → (L ⟶ G.obj (op (u.obj V))))
    (ha : ∀ {V V'} (g : V' ⟶ V) (k : u.obj V ⟶ W),
      a V k ≫ G.map (u.map g).op = a V' (u.map g ≫ k)) :
    ∃! t : L ⟶ G.obj (op W), ∀ V (k : u.obj V ⟶ W), t ≫ G.map k.op = a V k := by
  let Q := G ⋙ coyoneda.obj (op L)
  have hQ : Presheaf.IsSheaf J Q := (isSheaf_iff_isSheaf_of_type _ _).mpr (hG L)
  let e := yonedaEquiv (X := W) (F := Q)
  let b : u.op ⋙ yoneda.obj W ⟶ u.op ⋙ Q :=
    { app := fun V => TypeCat.ofHom (a V.unop)
      naturality := fun V V' g => ConcreteCategory.hom_ext _ _ fun k => (ha g.unop k).symm }
  have hb := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J u (yoneda.obj W) Q hQ
  obtain ⟨z, hz⟩ := hb.surjective b
  refine ⟨e z, ?_, ?_⟩
  · intro V k
    have h : e.symm (e z) = z := e.symm_apply_apply _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (Functor.whiskerLeft u.op) h).trans hz) (op V)) k
  · intro t ht
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hb.injective
    rw [hz]
    exact NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun k => ht V.unop k)

private def pc_bc := (sp Y.obj) ⋙ smallEtaleBaseChange f.hom

private def pc_proj (U : Y.obj.AffineEtale) :
    ((pc_bc f).obj U).left ⟶ Spec U.left.unop :=
  pullback.fst U.hom f.hom

private theorem pc_proj_nat {U U' : Y.obj.AffineEtale} (g : U' ⟶ U) :
    ((pc_bc f).map g).left ≫ pc_proj f U =
      pc_proj f U' ≫ Spec.map g.left.unop :=
  pullback.lift_fst _ _ _

private def pc_ring {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    (k : (sp X.obj).obj V ⟶ (pc_bc f).obj U) :
    (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V) :=
  ObjectProperty.homMk (Spec.preimage (k.left ≫ pc_proj f U))

private theorem pc_ring_spec {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    (k : (sp X.obj).obj V ⟶ (pc_bc f).obj U) :
    Spec.map (pc_ring f k).hom = k.left ≫ pc_proj f U :=
  Spec.map_preimage _

private theorem pc_ring_src {U : Y.obj.AffineEtale} {V V' : X.obj.AffineEtale}
    (g : V' ⟶ V) (k : (sp X.obj).obj V ⟶ (pc_bc f).obj U) :
    pc_ring f k ≫ (Descent.chartRings X).map g.op =
      pc_ring f ((sp X.obj).map g ≫ k) := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (Spec.map_comp (pc_ring f k).hom g.left.unop).trans
    ((congrArg (Spec.map g.left.unop ≫ ·) (pc_ring_spec f k)).trans
      ((Category.assoc _ _ _).symm.trans
        (pc_ring_spec f ((sp X.obj).map g ≫ k)).symm))

private theorem pc_ring_tgt {U U' : Y.obj.AffineEtale} (g : U' ⟶ U)
    {V : X.obj.AffineEtale} (k : (sp X.obj).obj V ⟶ (pc_bc f).obj U') :
    (Descent.chartRings Y).map g.op ≫ pc_ring f k =
      pc_ring f (k ≫ (pc_bc f).map g) := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (Spec.map_comp g.left.unop (pc_ring f k).hom).trans
    ((congrArg (· ≫ Spec.map g.left.unop) (pc_ring_spec f k)).trans
      ((Category.assoc _ _ _).trans ((congrArg (k.left ≫ ·) (pc_proj_nat f g).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (pc_ring_spec f (k ≫ (pc_bc f).map g)).symm))))

private theorem pc_ring_inj {U : Y.obj.AffineEtale} {V : X.obj.AffineEtale}
    {i j : (sp X.obj).obj V ⟶ (pc_bc f).obj U}
    (he : pc_ring f i = pc_ring f j) : i = j := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (f := U.hom) (g := f.hom) ?_ ?_)
  · exact (pc_ring_spec f i).symm.trans ((congrArg (fun t => Spec.map t.hom) he).trans
      (pc_ring_spec f j))
  · exact (MorphismProperty.Over.w i).trans (MorphismProperty.Over.w j).symm

private def pc_pairProj (p : ChartPairs f) :
    (sp X.obj).obj ((pairSource f).obj p).unop ⟶
      (pc_bc f).obj ((pairTarget f).obj p).unop :=
  MorphismProperty.Over.homMk (pullback.lift (pairArrow f p)
    ((pairSource f).obj p).unop.hom (pairArrow_over f p))
    (pullback.lift_snd _ _ _) trivial

private theorem pc_pairProj_ring (p : ChartPairs f) :
    pc_ring f (pc_pairProj f p) = (pairRingMap f).app p := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (pc_ring_spec f (pc_pairProj f p)).trans
    (pullback.lift_fst _ _ (pairArrow_over f p))

private def pc_pairNat :
    pairTarget f ⋙ (pc_bc f).op ⟶ pairSource f ⋙ (sp X.obj).op where
  app p := (pc_pairProj f p).op
  naturality p q g := by
    apply Quiver.Hom.unop_inj
    refine pc_ring_inj f (U := ((pairTarget f).obj p).unop)
      (V := ((pairSource f).obj q).unop) ?_
    have ht := pc_ring_tgt f ((pairTarget f).map g).unop (pc_pairProj f q)
    have hs := pc_ring_src f ((pairSource f).map g).unop (pc_pairProj f p)
    exact ht.symm.trans ((congrArg (_ ≫ ·) (pc_pairProj_ring f q)).trans
      (((pairRingMap f).naturality g).trans
        ((congrArg (· ≫ _) (pc_pairProj_ring f p).symm).trans hs)))
private def pc_small (X : SmSch) := (chartScheme X).leftOp ⋙ sp X.obj

private theorem pc_small_dense (X : SmSch) :
    (pc_small X).IsCoverDense X.obj.smallEtaleTopology where
  is_cover U := by
    have : (chartScheme X).IsEquivalence := inferInstanceAs
      (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
    refine X.obj.smallEtaleTopology.superset_covering ?_
      ((sp X.obj).is_cover_of_isCoverDense _ U)
    rintro V u ⟨⟨i, a, b, e⟩⟩
    let E := (chartScheme X).leftOp
    let z := (sp X.obj).mapIso (E.objObjPreimageIso i)
    exact ⟨⟨E.objPreimage i, a ≫ z.inv, z.hom ≫ b, (Category.assoc a z.inv _).trans ((congrArg (a ≫ ·) (z.inv_hom_id_assoc b)).trans e)⟩⟩

private def pc_cross (j : Chart Y) (i : Chart X)
    (k : (pc_small X).obj (op i) ⟶ (pc_bc f).obj ((chartScheme Y).obj j).unop) :
    ChartPairs f := by
  let V := ((chartScheme X).obj i).unop
  let U := ((chartScheme Y).obj j).unop
  have hw : Spec.map (pc_ring f k).hom ≫ U.hom = V.hom ≫ f.hom := by
    refine (congrArg (· ≫ U.hom) (pc_ring_spec f k)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (k.left ≫ ·) (pullback.condition (f := U.hom) (g := f.hom))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) (MorphismProperty.Over.w k)))
  exact ⟨j, i, (CostructuredArrow.homMk (pc_ring f k).op
    (ObjectProperty.hom_ext _ ((congrArg (Spec.map (pc_ring f k).hom ≫ ·)
      (Category.comp_id U.hom)).trans hw))).op⟩

private theorem pc_small_full (X : SmSch) : (pc_small X).Full := by
  have : (chartScheme X).IsEquivalence := inferInstanceAs
    (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  exact inferInstanceAs ((chartScheme X).leftOp ⋙ sp X.obj).Full

private def pc_base := chartScheme Y ⋙ (pc_bc f).op

private theorem pc_probe (P : X.obj.Etaleᵒᵖ ⥤ (CochainComplex ModH ℤ))
    (hP : Presheaf.IsSheaf X.obj.smallEtaleTopology P)
    (j : Chart Y) {L : (CochainComplex ModH ℤ)} {a b : L ⟶ P.obj ((pc_base f).obj j)}
    (h : ∀ i (k : (pc_small X).obj (op i) ⟶ ((pc_base f).obj j).unop),
      a ≫ P.map k.op = b ≫ P.map k.op) : a = b := by
  have := pc_small_dense X
  have := pc_small_full X
  let w := ((pc_base f).obj j).unop
  have s := pc_glue _ (pc_small X) P hP w L
    (fun _ k => b ≫ P.map k.op) (fun {_ _} u k =>
      (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (P.map_comp _ _).symm))
  exact s.unique (fun i => h i.unop) (fun _ _ => rfl)

private theorem pc_package (P : X.obj.Etaleᵒᵖ ⥤ (CochainComplex ModH ℤ))
    (hP : Presheaf.IsSheaf X.obj.smallEtaleTopology P)
    {J : Type} [SmallCategory J] (U : J ⥤ Chart Y) (A : J ⥤ (CochainComplex ModH ℤ))
    (a : ∀ q i, ((pc_small X).obj (op i) ⟶ ((pc_base f).obj (U.obj q)).unop) →
      (A.obj q ⟶ P.obj (op ((pc_small X).obj (op i)))))
    (ha : ∀ {q q'} (e : q ⟶ q') {i i'} (b : i ⟶ i') k k',
      (etaleRings Y).map (U.map e) ≫ pc_ring f (U := ((chartScheme Y).obj (U.obj q')).unop)
        (V := ((chartScheme X).obj i').unop) k' =
        pc_ring f (U := ((chartScheme Y).obj (U.obj q)).unop)
          (V := ((chartScheme X).obj i).unop) k ≫ (etaleRings X).map b →
      A.map e ≫ a q' i' k' = a q i k ≫ P.map ((pc_small X).map b.op).op) :
    ∃ t : A ⟶ U ⋙ pc_base f ⋙ P,
      ∀ q i k, t.app q ≫ P.map k.op = a q i k := by
  have := pc_small_dense X
  have := pc_small_full X
  have h (q : J) := pc_glue _ (pc_small X) P hP
    ((pc_base f).obj (U.obj q)).unop (A.obj q) (fun i => a q i.unop) (by
      intro i i' b k
      have hs := pc_ring_src f ((chartScheme X).map b.unop).unop k
      have hh := ha (𝟙 q) b.unop k ((pc_small X).map b ≫ k) (by
        have h₁ := (congrArg (etaleRings Y).map (U.map_id q)).trans
          ((etaleRings Y).map_id (U.obj q))
        exact (congrArg (· ≫ _) h₁).trans ((Category.id_comp _).trans hs.symm))
      rw [A.map_id, Category.id_comp] at hh
      exact hh.symm)
  choose t ht using fun q => (h q).exists
  refine ⟨{ app := t, naturality := ?_ }, fun q i => ht q (op i)⟩
  intro q q' e
  apply pc_probe f P hP (U.obj q')
  intro i k
  let v := ((pc_base f).map (U.map e)).unop
  have hh := ha e (𝟙 i) (k ≫ v) k (by
    exact (pc_ring_tgt f ((chartScheme Y).map (U.map e)).unop k).trans
      (((congrArg (_ ≫ ·) ((etaleRings X).map_id i)).trans (Category.comp_id _)).symm))
  have hi := (chartScheme X ⋙ (sp X.obj).op ⋙ P).map_id i
  have hh := hh.trans ((congrArg (a q i (k ≫ v) ≫ ·) hi).trans (Category.comp_id _))
  exact (Category.assoc _ _ _).trans ((congrArg (A.map e ≫ ·) (ht q' (op i) k)).trans
    (hh.trans (((Category.assoc (t q) (P.map v.op) _).trans
      ((congrArg (t q ≫ ·) (P.map_comp v.op k.op).symm).trans
        (ht q (op i) (k ≫ v)))).symm)))


local notation "TY" => pairTarget f
local notation "SX" => pairSource f

private theorem lift_pairs (P : Extension X M) {B : Y.obj.AffineEtaleᵒᵖ ⥤ Cx}
    (s : (TY) ⋙ B ⟶ (SX) ⋙ M.val) :
    ∃ t : B ⟶ push f P, ∀ j i k, t.app ((chartScheme Y).obj j) ≫ P.val.map k.op =
      s.app (pc_cross f j i k) ≫ P.iso.hom.app ((chartScheme X).obj i) := by
  let r := s ≫ Functor.whiskerLeft (SX) P.iso.hom
  have ht := pc_package f P.val (pc_sheaf P) (𝟭 (Chart Y)) (chartScheme Y ⋙ B)
    (fun j i k => r.app (pc_cross f j i k)) (by
      intro j j' a i i' b k k' h
      let p := pc_cross f j i k
      let q := pc_cross f j' i' k'
      have e : (chartsAlong (𝟙 Y)).map a ≫ q.hom = p.hom ≫ (chartsAlong f).map b := by
        apply Quiver.Hom.unop_inj
        apply CostructuredArrow.hom_ext
        apply Quiver.Hom.unop_inj
        exact h
      exact r.naturality (show p ⟶ q from ⟨a, b, e⟩))
  obtain ⟨b, hb⟩ := ht
  have : (chartScheme Y).IsEquivalence := inferInstanceAs
    (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  let W := (Functor.whiskeringLeft _ _ Cx).obj (chartScheme Y)
  let t : B ⟶ push f P := W.preimage b
  refine ⟨t, fun j i k => ?_⟩
  have he : t.app ((chartScheme Y).obj j) = b.app j := NatTrans.congr_app (W.map_preimage _) j
  exact (congrArg (· ≫ P.val.map k.op) he).trans (hb j i k)

private theorem restrict_lift (P : Extension X M) {B : Y.obj.AffineEtaleᵒᵖ ⥤ Cx}
    (s : (TY) ⋙ B ⟶ (SX) ⋙ M.val) (t : B ⟶ push f P)
    (ht : ∀ j i k, t.app ((chartScheme Y).obj j) ≫ P.val.map k.op =
      s.app (pc_cross f j i k) ≫ P.iso.hom.app ((chartScheme X).obj i)) :
    (limit.pre B (TY) ≫ limMap s) ≫ limMap (Functor.whiskerLeft (SX) P.iso.hom) =
      limMap t ≫ limit.pre (push f P) (TY) ≫ limMap (Functor.whiskerRight (pc_pairNat f) P.val) := by
  apply limit.hom_ext
  rintro ⟨j,i,k⟩
  let p : ChartPairs f := ⟨j,i,k⟩
  have e : (pc_cross f j i (pc_pairProj f p)).hom = k := by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact pc_pairProj_ring f p
  let v : ((chartsAlong (𝟙 Y)).obj j ⟶ (chartsAlong f).obj i) →
      (B.obj ((chartScheme Y).obj j) ⟶ M.val.obj ((chartScheme X).obj i)) :=
    fun u => s.app ⟨j,i,u⟩
  have he := (ht j i (pc_pairProj f p)).trans
    (congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i)) (congrArg v e))
  erw [Category.assoc, limMap_π, Category.assoc, limMap_π_assoc, limit.pre_π_assoc,
    Category.assoc, Category.assoc, limMap_π, limit.pre_π_assoc, limMap_π_assoc]
  exact congrArg (limit.π B ((chartScheme Y).obj j) ≫ ·) he.symm

/-- Paper: Complete §I.2.3.1, p. 63. Two maps on chart pairs which agree
on a locally equivalent input act alike on sections, with no condition
on the sections of the input. -/
public theorem cancel_pairs {A B : Y.obj.AffineEtaleᵒᵖ ⥤ Cx} (a : A ⟶ B)
    (ha : IsLocalQuasiIso (J₀ Y.obj) a)
    (s t : (TY) ⋙ B ⟶ (SX) ⋙ M.val)
    (h : Functor.whiskerLeft (TY) a ≫ s = Functor.whiskerLeft (TY) a ≫ t) :
    DerivedCategory.Q.map (limit.pre B (TY) ≫ limMap s) =
      DerivedCategory.Q.map (limit.pre B (TY) ≫ limMap t) := by
  obtain ⟨P⟩ := extend_model X M
  obtain ⟨u, hu⟩ := lift_pairs f P s
  obtain ⟨v, hv⟩ := lift_pairs f P t
  have he : a ≫ u = a ≫ v := by
    have : (chartScheme Y).IsEquivalence := inferInstanceAs
      (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
    apply ((Functor.whiskeringLeft _ _ Cx).obj (chartScheme Y)).map_injective
    apply NatTrans.ext
    funext j
    apply pc_probe f P.val (pc_sheaf P) j
    intro i k
    erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, hu, Category.assoc, hv,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.iso.hom.app ((chartScheme X).obj i))
      (NatTrans.congr_app h (pc_cross f j i k))
  let D : HyperModel (J₀ Y.obj) (push f P) :=
    { val := push f P
      unit := 𝟙 _
      isLocal := fun n => by
        erw [Functor.whiskerRight_id', GrothendieckTopology.W_iff]
        infer_instance
      bounded := P.bounded.imp fun _ hb n hn U => hb n hn _
      isSheaf := fun n => (push_inj f P n).choose
      injective := fun n => (push_inj f P n).choose_spec }
  have hh : DerivedCategory.Q.map (limMap u) = DerivedCategory.Q.map (limMap v) :=
    ChartResolution.agree_sections a ha D u v he
  have : IsIso (limMap (Functor.whiskerLeft (SX) P.iso.hom)) :=
    inferInstanceAs (IsIso (lim.map (Functor.isoWhiskerLeft (SX) P.iso).hom))
  apply (cancel_mono (DerivedCategory.Q.map (limMap (Functor.whiskerLeft (SX) P.iso.hom)))).mp
  rw [← Functor.map_comp, ← Functor.map_comp, restrict_lift f P s u hu, restrict_lift f P t v hv,
    Functor.map_comp, Functor.map_comp _ (limMap v), hh]

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired
