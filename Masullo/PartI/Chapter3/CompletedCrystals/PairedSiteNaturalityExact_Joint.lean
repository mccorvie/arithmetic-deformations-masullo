module

public import Masullo.PartI.Chapter2.Globalisation.Topologies
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Joint_Imports

/-!
# Étale descent on the joint diagram of source and target charts

We work with the full subcategory of affine schemes over `Y` arising from either branch.
Each branch preserves covers and admits lifts of covers after refinement, so a resolution
restricts to an étale model on each side. Target charts cover the terminal sheaf, and
any two maps to target charts admit local common refinements. Thus a cone on the target
charts glues to a section on the joint category. We return to the small chart category
using the equivalence `smallCharts`.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.PairedSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.ADII.Hab.TaylorNatural Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ

namespace JointDescent

variable {X Y Z : SmSch} (f : X ⟶ Y)

-- Use actual affine étale schemes on each side until the last reindexing.
private def charts : ObjectProperty (CostructuredArrow smoothSpec Y) := fun T =>
  (∃ U, (chartOver (𝟙 Y)).obj U = T) ∨ (∃ U, (chartOver f).obj U = T)

local notation "B" => ObjectProperty.FullSubcategory (charts f)

private def branch (g : Z ⟶ Y) (h : ∀ U, charts f ((chartOver g).obj U)) :
    Z.obj.AffineEtale ⥤ B :=
  (charts f).lift (chartOver g) h

private def left : Y.obj.AffineEtale ⥤ B :=
  branch f (𝟙 Y) (fun U => Or.inl ⟨U, rfl⟩)

private def right : X.obj.AffineEtale ⥤ B :=
  branch f f (fun U => Or.inr ⟨U, rfl⟩)

private def smallCharts : JointChart f ⥤ Bᵒᵖ where
  obj j := op ⟨(Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj j).unop, by
    change Chart Y ⊕ Chart X at j
    cases j with
    | inl j => exact Or.inl ⟨((chartScheme Y).obj j).unop, rfl⟩
    | inr i => exact Or.inr ⟨((chartScheme X).obj i).unop, rfl⟩⟩
  map a := (ObjectProperty.homMk a.hom.unop).op

private instance smallEquiv : (smallCharts f).IsEquivalence where
  faithful := ⟨fun h => InducedCategory.hom_ext
    (Quiver.Hom.unop_inj (congrArg (fun a => a.unop.hom) h))⟩
  full := ⟨fun a => ⟨InducedCategory.homMk a.unop.hom.op, rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨T, hT⟩⟩
    rcases hT with ⟨U, rfl⟩ | ⟨U, rfl⟩
    · let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
      exact ⟨(targetCharts f).obj (e.functor.obj (op U)),
        ⟨(left f).op.mapIso (e.unitIso.symm.app (op U))⟩⟩
    · let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
      exact ⟨(sourceCharts f).obj (e.functor.obj (op U)),
        ⟨(right f).op.mapIso (e.unitIso.symm.app (op U))⟩⟩⟩

private instance smallSite : EssentiallySmall.{0} B :=
  EssentiallySmall.mk' ((smallCharts f).asEquivalence.symm.rightOp)

private def ring (U : B) : CommRingCat.{0} := U.obj.left.unop.obj

private def point (U : B) : Spec (ring f U) ⟶ Y.obj := U.obj.hom.hom

private def coord {U V : B} (a : U ⟶ V) : ring f V ⟶ ring f U := a.hom.left.unop.hom

private def geom : B ⥤ Scheme.{0} where
  obj U := Spec (ring f U)
  map a := Spec.map (coord f a)
  map_id _ := Spec.map_id _
  map_comp _ _ := Spec.map_comp _ _

private theorem over {U V : B} (a : U ⟶ V) :
    (geom f).map a ≫ point f V = point f U :=
  congrArg (fun a => a.hom) (CostructuredArrow.w a.hom)

private def lift {U V : B} (a : (geom f).obj U ⟶ (geom f).obj V)
    (h : a ≫ point f V = point f U) : U ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk (Spec.preimage a)).op
    (ObjectProperty.hom_ext _ ((congrArg (· ≫ point f V) (Spec.map_preimage a)).trans h)))

private theorem geom_lift {U V : B} (a : (geom f).obj U ⟶ (geom f).obj V)
    (h : a ≫ point f V = point f U) : (geom f).map (lift f a h) = a :=
  Spec.map_preimage a

private instance geomFaithful : (geom f).Faithful where
  map_injective {U V} a b h := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact Spec.map_injective h

private def overY : B ⥤ Over Y.obj where
  obj U := Over.mk (point f U)
  map a := Over.homMk ((geom f).map a) (over f a)
  map_id _ := Over.OverMorphism.ext ((geom f).map_id _)
  map_comp _ _ := Over.OverMorphism.ext ((geom f).map_comp _ _)

private instance overYFull : (overY f).Full where
  map_surjective a := ⟨lift f a.left (Over.w a), Over.OverMorphism.ext (geom_lift f _ _)⟩

private instance overYFaithful : (overY f).Faithful where
  map_injective h := (geom f).map_injective (congrArg (fun x => x.left) h)

private theorem refine_branch (g : Z ⟶ Y) (h : ∀ U, charts f ((chartOver g).obj U))
    (U : Z.obj.AffineEtale) {R : CommRingCat.{0}} (a : Spec R ⟶ Spec U.left.unop) (ha : Etale a) :
    ∃ (V : Z.obj.AffineEtale) (v : V ⟶ U) (i : (geom f).obj ((branch f g h).obj V) ≅ Spec R),
      (geom f).map ((branch f g h).map v) = i.hom ≫ a := by
  have : Etale U.hom := U.prop
  let V : Z.obj.AffineEtale := .mk (a ≫ U.hom)
  let v : V ⟶ U := MorphismProperty.CostructuredArrow.homMk (Spec.preimage a).op trivial
    (congrArg (· ≫ U.hom) (Spec.map_preimage a))
  exact ⟨V, v, Iso.refl _, (Spec.map_preimage a).trans (Category.id_comp _).symm⟩

private theorem refine_chart (U : B) {R : CommRingCat.{0}} (a : Spec R ⟶ (geom f).obj U) (ha : Etale a) :
    ∃ (V : B) (v : V ⟶ U) (i : (geom f).obj V ≅ Spec R), (geom f).map v = i.hom ≫ a := by
  obtain ⟨T, hT⟩ := U
  rcases hT with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · obtain ⟨V, v, i, hi⟩ := refine_branch f (𝟙 Y) (fun A => Or.inl ⟨A, rfl⟩) U a ha
    exact ⟨_, (left f).map v, i, hi⟩
  · obtain ⟨V, v, i, hi⟩ := refine_branch f f (fun A => Or.inr ⟨A, rfl⟩) U a ha
    exact ⟨_, (right f).map v, i, hi⟩

-- Every affine étale refinement of an object belongs to the same branch.
-- Covering is therefore stable under arbitrary arrows over Y.
private def covers (U : B) (S : Sieve U) : Prop :=
  ∀ x : (geom f).obj U, ∃ (V : B) (a : V ⟶ U),
    S a ∧ Etale ((geom f).map a) ∧ x ∈ Set.range ((geom f).map a)

private theorem base_change {U V : B} {S : Sieve U} (hs : covers f U S) (a : V ⟶ U) :
    covers f V (S.pullback a) := by
  intro x
  obtain ⟨W, v, hv, he, y, hy⟩ := hs ((geom f).map a x)
  have hp := IsPushout.of_hasPushout (coord f v) (coord f a)
  have hq := isPullback_SpecMap_of_isPushout _ _ _ _ hp
  let b := Spec.map (Limits.pushout.inr (coord f v) (coord f a))
  let c := Spec.map (Limits.pushout.inl (coord f v) (coord f a))
  have : Etale b := MorphismProperty.of_isPullback (P := @Etale) hq he
  obtain ⟨T, t, i, ht⟩ := refine_chart f V b this
  have e : i.hom ≫ c ≫ (geom f).map v = (geom f).map t ≫ (geom f).map a := by
    erw [ht, Category.assoc]
    exact congrArg (i.hom ≫ ·) hq.w
  have hc : (i.hom ≫ c) ≫ point f W = point f T := by
    erw [Category.assoc, ← over f v, ← Category.assoc c, ← Category.assoc,
      e, Category.assoc, over, over]
  refine ⟨T, t, ?_, by erw [ht]; exact inferInstanceAs (Etale (i.hom ≫ b)), ?_⟩
  · have hh : lift f (i.hom ≫ c) hc ≫ v = t ≫ a := by
      apply (geom f).map_injective
      erw [Functor.map_comp, Functor.map_comp, geom_lift, Category.assoc, e]
    change S (t ≫ a)
    rw [← hh]
    exact S.downward_closed hv _
  · obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨i.inv (hq.isoPullback.inv z), ?_⟩
    erw [ht, ← Scheme.Hom.comp_apply, i.inv_hom_id_assoc, ← Scheme.Hom.comp_apply]
    exact (congrArg (fun a => a.base z) hq.isoPullback_inv_snd).trans hz

private def topology : GrothendieckTopology B where
  sieves U := {S | covers f U S}
  top_mem' U x := ⟨U, 𝟙 _, trivial, by rw [CategoryTheory.Functor.map_id]; infer_instance,
    x, congrArg (fun t => t.base x) ((geom f).map_id U)⟩
  pullback_stable' _ _ _ a hs := base_change f hs a
  transitive' _ _ hs _ hr x := by
    obtain ⟨V, v, hv, he, y, rfl⟩ := hs x
    obtain ⟨W, w, hw, he', z, rfl⟩ := hr hv y
    exact ⟨W, w ≫ v, hw, by rw [Functor.map_comp]; infer_instance, z,
      congrArg (fun t => t.base z) ((geom f).map_comp w v)⟩

section
variable (g : Z ⟶ Y)
local notation "J₀" => Scheme.AffineEtale.topology Z.obj

private theorem cover_preserving (h : ∀ U, charts f ((chartOver g).obj U))
    : CoverPreserving J₀ (topology f) (branch f g h) where
  cover_preserve {U S} hS := by
    intro x
    obtain ⟨V, v, hv, hx⟩ := (ChartSite.EtaleChart.mem_affineEtale_topology U S).mp hS x
    refine ⟨_, (branch f g h).map v, Sieve.image_mem_functorPushforward _ _ hv, ?_, hx⟩
    have : Etale U.hom := U.prop
    have : Etale (Spec.map v.left.unop ≫ U.hom) := by
      rw [ChartSite.EtaleChart.affineEtale_w]
      exact V.prop
    exact Etale.of_comp (Spec.map v.left.unop) U.hom

private theorem cocontinuous (h : ∀ U, charts f ((chartOver g).obj U)) :
    (branch f g h).IsCocontinuous J₀ (topology f) where
  cover_lift {U S} hS := by
    apply (ChartSite.EtaleChart.mem_affineEtale_topology _ _).mpr
    intro x
    obtain ⟨W, w, hw, he, hx⟩ := hS x
    obtain ⟨V, v, i, hi⟩ := refine_branch f g h U ((geom f).map w) he
    have hp : i.hom ≫ point f W = point f ((branch f g h).obj V) := by
      erw [← over f w, ← Category.assoc, ← hi, over]
    have heq : lift f i.hom hp ≫ w = (branch f g h).map v := by
      apply (geom f).map_injective
      erw [Functor.map_comp, geom_lift, hi]
      rfl
    refine ⟨V, v, ?_, ?_⟩
    · change S ((branch f g h).map v)
      rw [← heq]
      exact S.downward_closed hw _
    obtain ⟨y, rfl⟩ := hx
    refine ⟨i.inv y, ?_⟩
    change (geom f).map ((branch f g h).map v) (i.inv y) = _
    erw [hi, ← Scheme.Hom.comp_apply, i.inv_hom_id_assoc]
    rfl

private theorem preserves (h : ∀ U, charts f ((chartOver g).obj U))
    {I : Type} [SmallCategory I] [IsConnected I]
    [HasLimitsOfShape I Z.obj.Etale]
    [PreservesLimitsOfShape I (Scheme.Etale.forget Z.obj ⋙ Over.forget Z.obj)] :
    PreservesLimitsOfShape I (branch f g h) := by
  have hF := affineEtale_preserves Z.obj (J := I)
  have : PreservesLimitsOfShape I (((branch f g h) ⋙ overY f) ⋙ Over.forget Y.obj) :=
    inferInstanceAs (PreservesLimitsOfShape I
      (Scheme.AffineEtale.Spec Z.obj ⋙ Scheme.Etale.forget Z.obj ⋙ Over.forget Z.obj))
  have : PreservesLimitsOfShape I ((branch f g h) ⋙ overY f) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget Y.obj)
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (overY f)

private theorem continuous (h : ∀ U, charts f ((chartOver g).obj U)) :
    (branch f g h).IsContinuous J₀ (topology f) := by
  have := preserves f g h (I := WalkingCospan)
  have : (branch f g h).PreservesOneHypercovers.{1} (Scheme.AffineEtale.topology Z.obj) (topology f) :=
    Functor.PreservesOneHypercovers.of_coverPreserving.{1} (cover_preserving f g h)
  infer_instance

private theorem injective (h : ∀ U, charts f ((chartOver g).obj U))
    (P : Sheaf (topology f) ModH) (hP : Injective P) :
    Injective ((branch f g h).op ⋙ P.obj) := by
  have := preserves f g h (I := WalkingCospan)
  have := preserves f g h (I := WalkingParallelPair)
  exact affineEtale_injective Z.obj (branch f g h) Habiro _
    ((sheafificationAdjunction _ _).map_injective _ hP)

end

-- A cone over a covering family glues if every two of its pullbacks
-- admit a common refinement locally in the site.
private theorem limit_of_cover {C E A : Type*} [Category* C] [Category* E] [Category* A]
    (J : GrothendieckTopology C) (u : E ⥤ C)
    (hc : J.CoversTop u.obj)
    (hr : ∀ (U : C) (i j : E) (a : U ⟶ u.obj i) (b : U ⟶ u.obj j),
      ∃ S : J.Cover U, ∀ e : S.Arrow, ∃ (k : E) (p : k ⟶ i) (q : k ⟶ j) (z : e.Y ⟶ u.obj k),
        e.f ≫ a = z ≫ u.map p ∧ e.f ≫ b = z ≫ u.map q)
    (P : Cᵒᵖ ⥤ A) (hp : Presheaf.IsSheaf J P) [HasLimit P] [HasLimit (u.op ⋙ P)] :
    IsIso (limit.pre P u.op) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  have inj : Function.Injective (fun t : T ⟶ limit P => t ≫ limit.pre P u.op) := by
    intro a b h
    refine hc.ext ⟨P, hp⟩ (limit.isLimit P) fun i => ?_
    have he := congrArg (· ≫ limit.π (u.op ⋙ P) (op i)) h
    dsimp only at he
    rw [Category.assoc, Category.assoc, limit.pre_π] at he
    exact he
  refine ⟨inj, fun t => ?_⟩
  let F := P ⋙ coyoneda.obj (op T)
  let x : Presheaf.FamilyOfElementsOnObjects F u.obj := fun i => t ≫ limit.π (u.op ⋙ P) (op i)
  have hn {k i : E} (p : k ⟶ i) : x i ≫ P.map (u.map p).op = x k :=
    (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (limit.w (u.op ⋙ P) p.op))
  have hx : x.IsCompatible := by
    intro U i j a b
    obtain ⟨S, hS⟩ := hr U i j a b
    refine hp.hom_ext S (x i ≫ P.map a.op) (x j ≫ P.map b.op) ?_
    intro e
    obtain ⟨k, p, q, z, ha, hb⟩ := hS e
    erw [Category.assoc (x i), Category.assoc (x j), ← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp,
      ha, hb, op_comp, op_comp, P.map_comp, P.map_comp, ← Category.assoc (x i), ← Category.assoc (x j), hn, hn]
  obtain ⟨s, hs, -⟩ := hx.existsUnique_section hc ((isSheaf_iff_isSheaf_of_type _ _).mpr (hp T))
  let c : Cone P := ⟨T, ⟨s.val, fun {i j} a => (Category.id_comp _).trans (s.property a).symm⟩⟩
  refine ⟨limit.lift P c, limit.hom_ext fun i => ?_⟩
  rw [Category.assoc, limit.pre_π, limit.lift_π]
  exact hs i.unop

private def affineHom {S : Scheme.{0}} {U V : S.AffineEtale}
    (a : Spec U.left.unop ⟶ Spec V.left.unop) (ha : a ≫ V.hom = U.hom) : U ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage a).op trivial
    ((congrArg (· ≫ V.hom) (Spec.map_preimage a)).trans ha)

private theorem refine_point {U : B} {R : CommRingCat.{0}}
    (a : Spec R ⟶ (geom f).obj U) (ha : IsOpenImmersion a)
    {x : (geom f).obj U} (hx : x ∈ Set.range a) :
    ∃ (V : B) (v : V ⟶ U) (i : (geom f).obj V ≅ Spec R),
      (geom f).map v = i.hom ≫ a ∧ Etale ((geom f).map v) ∧ x ∈ Set.range ((geom f).map v) := by
  obtain ⟨V, v, i, hi⟩ := refine_chart f U a inferInstance
  refine ⟨V, v, i, hi, by rw [hi]; infer_instance, ?_⟩
  obtain ⟨y, rfl⟩ := hx
  exact ⟨i.inv y, by rw [hi, ← Scheme.Hom.comp_apply, i.inv_hom_id_assoc]⟩

private theorem left_point (U : Y.obj.AffineEtale) :
    point f ((left f).obj U) = U.hom := Category.comp_id _

private theorem coversTop : (topology f).CoversTop (left f).obj := by
  intro U x
  obtain ⟨R, A, a, c, d, ha, hc, hx, hd⟩ := affine_factor (point f U) x
  obtain ⟨V, v, i, hi, he, hv⟩ := refine_point f a ha hx
  let W : Y.obj.AffineEtale := .mk c
  have e : (i.hom ≫ d) ≫ point f ((left f).obj W) = point f V := by
    erw [left_point, Category.assoc, hd, ← Category.assoc, ← hi, over]
  exact ⟨V, v, ⟨W, ⟨lift f _ e⟩⟩, he, hv⟩

private theorem left_arrow {U : B} {i : Y.obj.AffineEtale}
    (a : U ⟶ (left f).obj i) :
    (geom f).map a ≫ i.hom = point f U :=
  (congrArg ((geom f).map a ≫ ·) (left_point f i).symm).trans (over f a)

private theorem pair_eq {U V : B} {i k : Y.obj.AffineEtale}
    {R : CommRingCat.{0}} (v : V ⟶ U) (a : U ⟶ (left f).obj i)
    (l : (geom f).obj V ≅ Spec R) (t : Spec R ⟶ (geom f).obj U)
    (hl : (geom f).map v = l.hom ≫ t) (d : Spec R ⟶ (geom f).obj ((left f).obj k))
    (r : (geom f).obj ((left f).obj k) ⟶ (geom f).obj ((left f).obj i)) (p : k ⟶ i)
    (hr : t ≫ (geom f).map a = d ≫ r)
    (hp : (geom f).map ((left f).map p) = r)
    (z : V ⟶ (left f).obj k) (hz : (geom f).map z = l.hom ≫ d) :
    v ≫ a = z ≫ (left f).map p := by
  apply (geom f).map_injective
  rw [Functor.map_comp, Functor.map_comp, hl, hz, hp, Category.assoc, hr, Category.assoc]

private theorem refine_pair (U : B) (i j : Y.obj.AffineEtale)
    (a : U ⟶ (left f).obj i) (b : U ⟶ (left f).obj j) :
    ∃ S : (topology f).Cover U, ∀ e : S.Arrow,
      ∃ (k : Y.obj.AffineEtale) (p : k ⟶ i) (q : k ⟶ j) (z : e.Y ⟶ (left f).obj k),
        e.f ≫ a = z ≫ (left f).map p ∧ e.f ≫ b = z ≫ (left f).map q := by
  let S : Sieve U :=
    { arrows := fun {V} v => ∃ (k : Y.obj.AffineEtale) (p : k ⟶ i) (q : k ⟶ j)
        (z : V ⟶ (left f).obj k), v ≫ a = z ≫ (left f).map p ∧ v ≫ b = z ≫ (left f).map q
      downward_closed := by
        rintro V W v ⟨k, p, q, z, hp, hq⟩ w
        exact ⟨k, p, q, w ≫ z, by rw [Category.assoc, hp, Category.assoc],
          by rw [Category.assoc, hq, Category.assoc]⟩ }
  refine ⟨⟨S, ?_⟩, fun e => e.hf⟩
  intro x
  have : Etale i.hom := i.prop
  have : Etale j.hom := j.prop
  obtain ⟨R, A, t, c, d, r, s, ht, hc, hx, hd, hr, hs, h₁, h₂⟩ :=
    joint_factor (point f U) i.hom j.hom ((geom f).map a) ((geom f).map b)
      (left_arrow f a) (left_arrow f b) x
  obtain ⟨V, v, l, hl, he, hv⟩ := refine_point f t ht hx
  let k : Y.obj.AffineEtale := .mk c
  have e : (l.hom ≫ d) ≫ point f ((left f).obj k) = point f V := by
    erw [left_point, Category.assoc, hd, ← Category.assoc, ← hl, over]
  refine ⟨V, v, ⟨k, affineHom r hr, affineHom s hs, lift f _ e, ?_, ?_⟩, he, hv⟩
  · exact pair_eq f (k := k) v a l t hl d r (affineHom r hr) h₁
      (Spec.map_preimage r) (lift f _ e) (geom_lift f _ e)
  · exact pair_eq f (k := k) v b l t hl d s (affineHom s hs) h₂
      (Spec.map_preimage s) (lift f _ e) (geom_lift f _ e)

private def rings : Bᵒᵖ ⥤ SmoothZ := (charts f).ι.op ⋙ overRings Y
private def rule : Bᵒᵖ ⥤ Cx := rings f ⋙ habiroCohomologyComplex

section
variable (g : Z ⟶ Y)
local notation "J₀" => Scheme.AffineEtale.topology Z.obj

-- Continuity restricts sheaves, cocontinuity restricts local equivalences,
-- and the exact left Kan extension gives termwise injectivity.
private def restrictModel (h : ∀ U, charts f ((chartOver g).obj U))
    (P : HyperModel (topology f) (rule f)) :
    HyperModel J₀ (chartRule Z) where
  val := (branch f g h).op ⋙ P.val
  isSheaf n := by
    have := continuous f g h
    exact (branch f g h).op_comp_isSheaf J₀ (topology f) (⟨_, P.isSheaf n⟩ : Sheaf _ ModH)
  injective n := (sheafToPresheaf _ _).injective_of_map_injective
    (injective f g h _ (P.injective n))
  bounded := P.bounded.imp fun _ hm n hn U => hm n hn ((branch f g h).op.obj U)
  unit := Functor.whiskerLeft (branch f g h).op P.unit
  isLocal n := by
    have : (topology f).WEqualsLocallyBijective ModH := .ofEssentiallySmall _
    have := cocontinuous f g h
    obtain ⟨h₁, h₂⟩ := ((topology f).W_iff_isLocallyBijective _).mp (P.isLocal n)
    let a := Functor.whiskerRight P.unit (HomologicalComplex.homologyFunctor ModH (.up ℤ) n)
    exact ((J₀).W_iff_isLocallyBijective (Functor.whiskerLeft (branch f g h).op a)).mpr
      ⟨Presheaf.isLocallyInjective_whisker J₀ (topology f) (branch f g h) a,
        Presheaf.isLocallySurjective_whisker J₀ (topology f) (branch f g h) a⟩

end

private local instance hasLimits (A : Type 1) [Category.{0} A] [HasLimitsOfSize.{0, 0} A] :
    HasLimitsOfShape Bᵒᵖ A := hasLimitsOfShape_of_essentiallySmall.{0} _ _

private theorem pre_iso (P : HyperModel (topology f) (rule f)) :
    IsIso (limit.pre P.val (left f).op) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  let E := HomologicalComplex.eval ModH (ComplexShape.up ℤ) n
  have hpre : IsIso (limit.pre (P.val ⋙ E) (left f).op) :=
    limit_of_cover (topology f) (left f) (coversTop f) (refine_pair f) _ (P.isSheaf n)
  have h : IsIso (E.map (limit.pre P.val (left f).op) ≫ limit.post ((left f).op ⋙ P.val) E) :=
    (congrArg IsIso (limit.pre_post (left f).op P.val E)).mpr
      (IsIso.comp_isIso' (by infer_instance) hpre)
  exact IsIso.of_isIso_comp_right (E.map (limit.pre P.val (left f).op))
    (limit.post ((left f).op ⋙ P.val) E)

private theorem pre_iso_small (P : HyperModel (topology f) (rule f)) :
    IsIso (limit.pre (smallCharts f ⋙ P.val) (targetCharts f)) := by
  have : (chartScheme Y).IsEquivalence :=
    inferInstanceAs (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse.IsEquivalence
  have hi : IsIso (limit.pre P.val (smallCharts f)) := Functor.Initial.limit_pre_isIso _
  have hi' : IsIso (limit.pre ((left f).op ⋙ P.val) (chartScheme Y)) :=
    Functor.Initial.limit_pre_isIso _
  have h : IsIso (limit.pre P.val (smallCharts f) ≫
      limit.pre (smallCharts f ⋙ P.val) (targetCharts f)) :=
    (congrArg IsIso (limit.pre_pre P.val (smallCharts f) (targetCharts f))).mpr
      ((congrArg IsIso (limit.pre_pre P.val (left f).op (chartScheme Y))).mp
        (IsIso.comp_isIso' (pre_iso f P) hi'))
  exact IsIso.of_isIso_comp_left (limit.pre P.val (smallCharts f)) _

private theorem model_exists : Nonempty (HyperModel (topology f) (rule f)) := by
  have hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero (((rule f).obj c).X n) := by
    refine ⟨-1, fun n hn U => ?_⟩
    let K := (totalComplex habiroData ((rings f).obj U)).extend ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
    exact ((cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn)
  exact bounded_injective_model (topology f) (rule f) hb

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The joint resolution computes
target sections. Both branches have invertible units modulo the chosen scalar. -/
public theorem modelData_reduction {t : Polynomial ℤ} (ht : t ∈ primePowerScalars) :
    ∃ (P : JointChart f ⥤ Cx) (u : jointRings f ⋙ habiroCohomologyComplex ⟶ P),
      (∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) ∧
      (∀ n, Injective ((diagramComplex P).X n)) ∧
      (∀ n, Injective ((diagramComplex (targetCharts f ⋙ P)).X n)) ∧
      (∀ c, IsIso ((derivedReduction (algebraMap (Polynomial ℤ) Habiro t)).map (DerivedCategory.Q.map (u.app c)))) ∧
      IsIso (limit.pre P (targetCharts f)) := by
  obtain ⟨P⟩ := model_exists f
  let T := restrictModel f (𝟙 Y) (fun A => Or.inl ⟨A, rfl⟩) P
  let S := restrictModel f f (fun A => Or.inr ⟨A, rfl⟩) P
  refine ⟨smallCharts f ⋙ P.val, Functor.whiskerLeft (smallCharts f) P.unit,
    P.bounded.imp (fun _ hm n hn c => hm n hn ((smallCharts f).obj c)), ?_, ?_, ?_, pre_iso_small f P⟩
  · intro n
    exact ((smallCharts f).asEquivalence.toAdjunction.whiskerLeft ModH).map_injective _
      ((sheafificationAdjunction (topology f) ModH).map_injective _ (P.injective n))
  · intro n
    let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
    exact (e.symm.toAdjunction.whiskerLeft ModH).map_injective _
      ((sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) ModH).map_injective _ (T.injective n))
  · intro c
    change Chart Y ⊕ Chart X at c
    cases c with
    | inl j => exact affine_unit_reduction ht T ((chartScheme Y).obj j)
    | inr i => exact affine_unit_reduction ht S ((chartScheme X).obj i)

/-- A single diagram of injectives computes étale hypercohomology on both branches.
The unit is an equivalence modulo `h` at every object and target restriction is an
isomorphism already on the ordinary limit of this resolution. -/
public theorem modelData :
    ∃ (P : JointChart f ⥤ Cx) (u : jointRings f ⋙ habiroCohomologyComplex ⟶ P),
      (∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((P.obj c).X n)) ∧
      (∀ n, Injective ((diagramComplex P).X n)) ∧
      (∀ n, Injective ((diagramComplex (targetCharts f ⋙ P)).X n)) ∧
      (∀ c, IsIso ((derivedReduction H).map (DerivedCategory.Q.map (u.app c)))) ∧
      IsIso (limit.pre P (targetCharts f)) :=
  modelData_reduction f h_mem_primePowerScalars

end JointDescent

end Masullo.Complete.CrystallineSite.PairedSite
