module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra

/-!
# Evaluation of the comparison on the whole affine chart

Complete, I.2.1.2.1, pp. 55–56. Evaluate the resolved diagram before
forgetting its algebra structure. The two arrows into the resolution
are strict. We identify their quotient with the specified projection
in the derived category, including the cyclotomic completion unit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "X(" A ")" => smoothSpec.obj (op A)
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "ιD" => DerivedCategory.Plus.ι
local notation "B[" A "]" => Hab.common habiroData A
local notation "RH" => CommRingCat.of Habiro
local notation "RA" => RelativeAlgebra.functor Habiro
local notation "BEF" => realizationBEFunctor RH
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)

section Projection
open SiteMultiplication Masullo.ADIV.PrimeComparison
local notation "AlgH" => (CommAlgCat Habiro : Type 1)
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)
local notation "Δ" => SimplexCategory
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "RL[" C "]" => (Q₊ ⋙ ChartSite.derivedLimit Habiro C ⋙ ιD)
local notation "pr[" K "," c "]" => DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro K c)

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

private theorem natural' {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    RL[C].map f ≫ pr[L,c] = pr[K,c] ≫ Q.map ((ChartSite.complexAt Habiro c).map f).hom := by
  have e := congrArg (ιD).map (natural f c).symm
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

private theorem post_proj (F : C ⥤ Δ ⥤ AlgH)
    (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
    {B : Δ ⥤ AlgH} (i : B ≅ limit F) (c : C) :
    let K := diagramPlus (F ⋙ AC) h
    (Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
      (ιD).map ((lim : (C ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app K)) ≫ pr[K,c] =
      Q.map (Amap (i.hom ≫ limit.π F c)) := by
  intro K
  have e := proj (F ⋙ AC) h c
  unfold limitToDerivedLimit at e
  erw [Category.assoc] at e
  erw [Q.map_comp, Q.map_comp, Category.assoc, Category.assoc, Category.assoc,
    e, ← Q.map_comp, limit.post_π, ← Q.map_comp]
  exact congrArg Q.map ((AC).map_comp _ _).symm

end

section
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "Common" => (projection (etaleRings X) ⋙ (etaleRings X) ⋙ Hab.commonFunctor habiroData)
local notation "values" => (forgetGenerators X ⋙ M.val)
local notation "RLₓ" => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label (etaleRings X)) ⋙ ιD)

/-- The chart resolution with its derived comparison equations. When
`split` holds the augmentation also has pointwise retractions on nerves. -/
@[expose] def ChartResolutionWith (split : Prop) : Prop :=
    ∃ (F : Label (etaleRings X) ⥤ Δ ⥤ AlgH) (a : Common ⟶ F) (i : chartNerve X ≅ limit F)
      (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
      (b : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((Common ⋙ AC).obj k).X n))
      (d : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((values).obj k).X n))
      (t : Q.obj (A (chartNerve X)) ⟶ (RLₓ).obj (diagramPlus (Common ⋙ AC) b)),
      (∀ k, QuasiIso (Amap (a.app k))) ∧
      (∀ k, split → ∃ v, a.app k ≫ v = 𝟙 _) ∧
      t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus (F ⋙ AC) h from
        ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight a AC))) =
        Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
          (ιD).map ((lim : (Label (etaleRings X) ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app
            (diagramPlus (F ⋙ AC) h)) ∧
      (chartRealize X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
          limitToDerivedLimit values d =
        t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus values d from
          ObjectProperty.homMk (toDiagramComplex
            (Functor.whiskerLeft (projection (etaleRings X) ⋙ (etaleRings X)) habiroCohomologyComplexUnit ≫
              Functor.whiskerLeft (forgetGenerators X) M.unit)))

private theorem chart_projection (c : Label (etaleRings X)) {split : Prop} (hs : ChartResolutionWith X M split) :
    ∃ (T : Δ ⥤ AlgH) (u : chartNerve X ⟶ T) (v : B[(etaleRings X).obj c.chart] ⟶ T)
      (_hv : IsIso (Q.map (Amap v))),
      (split → ∃ r, v ≫ r = 𝟙 _) ∧
      (chartRealize X M).hom ≫ Q.map (limit.π M.val ((forgetGenerators X).obj c)) =
        (Q.map (Amap u) ≫ inv (Q.map (Amap v))) ≫
          Q.map (habiroCohomologyComplexUnit.app ((etaleRings X).obj c.chart)) ≫
            Q.map (M.unit.app ((forgetGenerators X).obj c)) := by
  obtain ⟨F, a, i, hF, b, d, t, ha, hs₁, ht, hj⟩ := hs
  have hv := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha c)
  refine ⟨F.obj c, i.hom ≫ limit.π F c, a.app c, hv, hs₁ c, ?_⟩
  have he : t ≫ pr[diagramPlus (Common ⋙ AC) b,c] =
      Q.map (Amap (i.hom ≫ limit.π F c)) ≫ inv (Q.map (Amap (a.app c))) := by
    have hh := congrArg (· ≫ pr[diagramPlus (F ⋙ AC) hF,c]) ht
    erw [Category.assoc, natural', post_proj] at hh
    apply (Iso.eq_comp_inv (@asIso _ _ _ _ _ hv)).mpr
    exact (Category.assoc _ _ _).trans hh
  have hh := congrArg (· ≫ pr[diagramPlus values d,c]) hj
  erw [Category.assoc (chartRealize X M).hom, Category.assoc (Q.map (limit.pre _ _)),
    proj, ← Q.map_comp, limit.pre_π, Category.assoc t,
    natural', ← Category.assoc t, he] at hh
  exact hh.trans (congrArg (_ ≫ ·) (Q.map_comp _ _))

end

local notation "R[" X "," U "]" => (Functor.obj (Descent.chartRings X) U)

private theorem unit_iso (X : SmSch) (M : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso (Q.map (M.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH (.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private theorem completionUnit_iso (B : SmoothZ) :
    IsIso (Q.map (habiroCohomologyComplexUnit.app B)) := by
  have e : habiroCohomologyUnit.app B ≫ strictIso.hom.app B =
      Q.map (habiroCohomologyComplexUnit.app B) := NatTrans.congr_app strictIso_fac B
  rw [← e]
  exact IsIso.comp_isIso' ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app B).isIso_hom
    (strictIso.app B).isIso_hom

private theorem cancel_two {C : Type*} [Category* C] {W X Y Z : C}
    {f g : W ⟶ X} {u : X ⟶ Y} {v : Y ⟶ Z} (hu : IsIso u) (hv : IsIso v)
    (h : f ≫ u ≫ v = g ≫ u ≫ v) : f = g :=
  (cancel_mono (u ≫ v)).mp h

private theorem evaluation_move (X : SmSch) (M : HyperModel ⊥ (chartRule X))
    {U V : X.obj.AffineEtaleᵒᵖ} (f : U ⟶ V) :
    evaluate X M U ≫ Q.map (Amap ((Hab.commonFunctor habiroData).map ((Descent.chartRings X).map f))) =
      evaluate X M V := by
  let g := (Descent.chartRings X).map f
  have hn : Amap ((Hab.commonFunctor habiroData).map g) ≫ habiroCohomologyComplexUnit.app R[X,V] =
      habiroCohomologyComplexUnit.app R[X,U] ≫ (chartRule X).map f :=
    habiroCohomologyComplexUnit.naturality g
  refine cancel_two (completionUnit_iso R[X,V]) (unit_iso X M V) ?_
  erw [evaluate_spec X M V, Category.assoc, ← Category.assoc (Q.map _),
    ← Q.map_comp, hn, Q.map_comp, Category.assoc _ (Q.map _), ← Q.map_comp,
    M.unit.naturality, Q.map_comp, ← Category.assoc _ (Q.map (M.unit.app U)),
    ← Category.assoc, evaluate_spec, ← Q.map_comp, limit.w]

/-- Paper: Complete I.2.1.2.1, p. 56. Projection of the resolved bar at an arbitrary
chart, with the coefficient augmentation kept as an actual map of nerves. -/
private theorem projectResolution (X : SmSch) (M : HyperModel ⊥ (chartRule X))
    {split : Prop} (hs : ChartResolutionWith X M split)
    (U : X.obj.AffineEtaleᵒᵖ) :
    ∃ (T : Nerve) (u : chartNerve X ⟶ T) (v : B[R[X,U]] ⟶ T),
      IsIso (Q.map (Amap v)) ∧ (split → ∃ r, v ≫ r = 𝟙 _) ∧
      Q.map (Amap u) = (chartRealize X M).hom ≫ evaluate X M U ≫ Q.map (Amap v) := by
  obtain ⟨c, ⟨a⟩⟩ := exists_label (X := X) U.unop
  obtain ⟨T, u, v, hv, hr, he⟩ := chart_projection X M c hs
  let V := (forgetGenerators X).obj c
  let f : U ⟶ V := a.hom.op
  let g := (Hab.commonFunctor habiroData).map ((Descent.chartRings X).map f)
  have eq : Q.map (Amap u) ≫ inv (Q.map (Amap v)) =
      (chartRealize X M).hom ≫ evaluate X M V := by
    refine cancel_two (completionUnit_iso R[X,V]) (unit_iso X M V) ?_
    erw [Category.assoc (chartRealize X M).hom, evaluate_spec]
    exact he.symm
  have h : Q.map (Amap (g ≫ v)) = Q.map (Amap g) ≫ Q.map (Amap v) :=
    ((AC ⋙ Q).map_comp g v)
  have : IsIso f := inferInstanceAs (IsIso a.hom.op)
  have hg : IsIso g := inferInstanceAs (IsIso ((Hab.commonFunctor habiroData).map ((Descent.chartRings X).map f)))
  refine ⟨T, u, g ≫ v, ?_, ?_, ?_⟩
  · have : IsIso (Q.map (Amap g)) := (AC ⋙ Q).map_isIso _
    erw [h]
    exact IsIso.comp_isIso' this hv
  · intro hsplit
    obtain ⟨r, e⟩ := hr hsplit
    refine ⟨r ≫ (@inv _ _ _ _ g hg), ?_⟩
    erw [Category.assoc, ← Category.assoc v, e, Category.id_comp, IsIso.hom_inv_id]
  · erw [h, ← Category.assoc (evaluate X M U), evaluation_move X M f,
      ← Category.assoc, ← eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Paper: Complete I.2.1.2.1 and I.3.5.1.1, pp. 56, 98. A split chart
resolution gives the required projection as a strict map of cosimplicial
algebras. Its derived realization is the prescribed evaluation. -/
theorem strict_chart_projection (X : SmSch) (M : HyperModel ⊥ (chartRule X))
    (hs : ChartResolutionWith X M True) (U : X.obj.AffineEtaleᵒᵖ) :
    ∃ f : chartNerve X ⟶ B[R[X,U]],
      Q.map (Amap f) = (chartRealize X M).hom ≫ evaluate X M U := by
  obtain ⟨T, u, v, _, hs₁, he⟩ := projectResolution X M hs U
  obtain ⟨r, hr⟩ := hs₁ trivial
  refine ⟨u ≫ r, ((AC ⋙ Q).map_comp u r).trans ?_⟩
  have h : Q.map (Amap v) ≫ Q.map (Amap r) = 𝟙 _ :=
    ((AC ⋙ Q).map_comp v r).symm.trans ((congrArg (AC ⋙ Q).map hr).trans ((AC ⋙ Q).map_id _))
  erw [he, Category.assoc, Category.assoc, h, Category.comp_id]
  rfl

/-- Paper: Complete I.2.1.2.1, p. 56. Projection of the resolved bar at an arbitrary
chart, with the coefficient augmentation kept as an actual map of nerves. -/
theorem chartNerve_projection (X : SmSch) (M : HyperModel ⊥ (chartRule X))
    (U : X.obj.AffineEtaleᵒᵖ) :
    ∃ (T : Nerve) (u : chartNerve X ⟶ T) (v : B[R[X,U]] ⟶ T),
      IsIso (Q.map (Amap v)) ∧
      Q.map (Amap u) = (chartRealize X M).hom ≫ evaluate X M U ≫ Q.map (Amap v) := by
  have h : ChartResolutionWith X M False := by
    obtain ⟨F, a, i, hF, b, d, t, ha, ht, hj⟩ := chart_resolution X M
    exact ⟨F, a, i, hF, b, d, t, ha, fun _ h => h.elim, ht, hj⟩
  obtain ⟨T, u, v, hv, _, he⟩ := projectResolution X M h U
  exact ⟨T, u, v, hv, he⟩


section CoherentProjections
open HomologicalComplex Masullo.Roos
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "Rₓ" => etaleRings X
local notation "Common" => (projection Rₓ ⋙ Rₓ ⋙ Hab.commonFunctor habiroData)
local notation "values" => (forgetGenerators X ⋙ M.val)
local notation "RLₓ" => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label Rₓ) ⋙ ιD)
local notation "Raw" => (Rₓ ⋙ Hab.commonFunctor habiroData)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The legs of a single limiting resolution
compute the specified evaluations at every labelled chart. -/
theorem chartRealize_projections :
    ∃ (G : SmallModel.{0} (X.obj.AffineEtaleᵒᵖ) ⥤ Δ ⥤ AlgH) (u : Raw ⟶ G)
      (π : (Functor.const _).obj (bar Raw) ⟶ G),
      (∀ j, QuasiIso (Amap (u.app j))) ∧
      Nonempty (IsLimit ((AC).mapCone (⟨bar Raw, π⟩ : Cone G))) ∧
      (∀ d, RoAcyclic ((G ⋙ AC) ⋙ HomologicalComplex.eval _ _ d)) ∧
      (∀ d : ℤ, d < 0 → ∀ j, IsZero (((G ⋙ AC).obj j).X d)) ∧
      ∀ c : Label Rₓ, ∃ (T : Nerve) (v : G.obj c.chart ⟶ T),
        IsIso (Q.map (Amap (u.app c.chart ≫ v))) ∧
        Q.map (Amap (π.app c.chart ≫ v)) =
          Q.map (Amap (restrictBar (projection Rₓ) Raw)) ≫
            (chartRealize X M).hom ≫ evaluate X M ((forgetGenerators X).obj c) ≫
              Q.map (Amap (u.app c.chart ≫ v)) := by
  obtain ⟨G, u, π, hu, hL, hr, hb, F, a, i, hF, b, d, t, ha, hv', ht, hj⟩ :=
    chartRealize_coherent X M
  refine ⟨G, u, π, hu, hL, hr, hb, ?_⟩
  intro c
  obtain ⟨v, huv, hpv⟩ := hv' c
  have hv := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha c)
  refine ⟨F.obj c, v, ?_, ?_⟩
  · rw [huv]
    exact hv
  have he : t ≫ pr[diagramPlus (Common ⋙ AC) b,c] =
      Q.map (Amap (i.hom ≫ limit.π F c)) ≫ inv (Q.map (Amap (a.app c))) := by
    have hh := congrArg (· ≫ pr[diagramPlus (F ⋙ AC) hF,c]) ht
    erw [Category.assoc, natural', post_proj] at hh
    apply (Iso.eq_comp_inv (@asIso _ _ _ _ _ hv)).mpr
    exact (Category.assoc _ _ _).trans hh
  have hh := congrArg (· ≫ pr[diagramPlus values d,c]) hj
  erw [Category.assoc (chartRealize X M).hom, Category.assoc (Q.map (limit.pre _ _)),
    proj, ← Q.map_comp, limit.pre_π, Category.assoc t,
    natural', ← Category.assoc t, he] at hh
  let V := (forgetGenerators X).obj c
  have eq : Q.map (Amap (i.hom ≫ limit.π F c)) ≫ inv (Q.map (Amap (a.app c))) =
      (chartRealize X M).hom ≫ evaluate X M V := by
    refine cancel_two (completionUnit_iso R[X,V]) (unit_iso X M V) ?_
    erw [Category.assoc (chartRealize X M).hom, evaluate_spec]
    exact (hh.trans (congrArg (_ ≫ ·) (Q.map_comp _ _))).symm
  have heq : Q.map (Amap (i.hom ≫ limit.π F c)) =
      (chartRealize X M).hom ≫ evaluate X M V ≫ Q.map (Amap (a.app c)) := by
    erw [← Category.assoc, ← eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  erw [huv, hpv]
  exact ((AC ⋙ Q).map_comp (restrictBar (projection Rₓ) Raw) (i.hom ≫ limit.π F c)).trans
    (congrArg (Q.map (Amap (restrictBar (projection Rₓ) Raw)) ≫ ·) heq)

/-- Evaluation at a chart commutes with pullback. -/
theorem evaluation_natural {U V : X.obj.AffineEtaleᵒᵖ} (f : U ⟶ V) :
    evaluate X M U ≫ Q.map (Amap ((Hab.commonFunctor habiroData).map ((Descent.chartRings X).map f))) =
      evaluate X M V := evaluation_move X M f

end CoherentProjections

end Projection

section Affine
open Masullo.ADIV.PrimeComparison
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)

/-- Evaluation of the realized site at the singleton, followed by the
alternating cochain comparison on the site nerve. -/
@[expose] def siteBarIso (X : SmSch) :
    Q.obj (siteBEAlgebra X).X ≅ (ιD).obj (cohomology X) :=
  nerveDerived (siteNerve X) ≪≫ siteCochains X

/-- Evaluation on the common affine nerve followed by the cyclotomic unit. -/
def affineBarIso (B : SmoothZ) :
    Q.obj (affineBEFunctor.obj B).X ≅ Q.obj (habiroCohomologyComplex.obj B) :=
  nerveDerived B[B] ≪≫ @asIso _ _ _ _ _ (completionUnit_iso B)

theorem affineBarIso_hom (B : SmoothZ) :
    (affineBarIso B).hom =
      (nerveDerived B[B]).hom ≫ Q.map (habiroCohomologyComplexUnit.app B) := by rfl

private theorem bar_factor (X : SmSch) (M : HyperModel ⊥ (chartRule X)) :
    Q.map (geometricBEMap X).map ≫ (nerveDerived (chartNerve X)).hom ≫ (chartRealize X M).hom =
      (siteBarIso X).hom ≫ (SiteMultiplication.e X M).hom := by
  have h : (siteBarIso X).hom = (nerveDerived (siteNerve X)).hom ≫ (siteCochains X).hom := rfl
  erw [h, Category.assoc, comparison_bar X M, ← Category.assoc,
    nerveDerived_natural (geometricBar X), Category.assoc]
  rfl

/-- The map between the two realizations prescribed by the affine chart
comparison after passage to the derived category. -/
def chartAffineBEIso (B : SmoothZ) :
    Q.obj (chartBEAlgebra X(B)).X ≅ Q.obj (affineBEFunctor.obj B).X :=
  nerveDerived (chartNerve X(B)) ≪≫ chartRealize X(B) (model X(B)) ≪≫
    (SiteMultiplication.e X(B) (model X(B))).symm ≪≫ affineIso B ≪≫ (nerveDerived B[B]).symm

private theorem chartAffineBEIso_fac (B : SmoothZ) :
    (chartAffineBEIso B).hom ≫ (nerveDerived B[B]).hom =
      (nerveDerived (chartNerve X(B))).hom ≫ (chartRealize X(B) (model X(B))).hom ≫
        evaluate X(B) (model X(B)) (op (ChartSite.AffineEtale.whole B.obj)) := by
  unfold chartAffineBEIso
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    affineIso_hom, Iso.inv_hom_id_assoc]
  rfl

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The composite starting with
the strict residue map is the specified whole-chart comparison. -/
theorem chartAffineBEIso_raw (B : SmoothZ) :
    (siteBarIso X(B)).inv ≫ Q.map (geometricBEMap X(B)).map ≫
      (chartAffineBEIso B).hom ≫ (affineBarIso B).hom = (rawChartAffineIso B).hom := by
  erw [affineBarIso_hom, ← Category.assoc (chartAffineBEIso B).hom, chartAffineBEIso_fac,
    Category.assoc (nerveDerived _).hom, Category.assoc (chartRealize _ _).hom,
    ← Category.assoc (nerveDerived _).hom (chartRealize _ _).hom, ← Category.assoc (Q.map _),
    bar_factor X(B) (model X(B)),
    Category.assoc (siteBarIso _).hom, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← affineIso_hom, affineIso_nerveUnit]

private theorem realized_weak {D T : Nerve} (u : D ⟶ T) (hu : IsIso (Q.map (Amap u))) :
    BEQuasiIso RH ((BEF).map ((RA).map u)) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (isIso_comp_right_iff _ (nerveDerived T).hom).mp
  erw [nerveDerived_natural]
  exact IsIso.comp_isIso' (nerveDerived D).isIso_hom hu

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Two strict weak arrows realizing
the prescribed affine comparison. The comparison is pinned before applying
the unit of the cyclotomic completion. -/
theorem chartAffineBE_cospan (B : SmoothZ) :
    ∃ (T : BEAlgebra RH) (u : chartBEAlgebra X(B) ⟶ T) (v : affineBEFunctor.obj B ⟶ T),
      BEQuasiIso RH u ∧ BEQuasiIso RH v ∧
        Q.map u.map = (chartAffineBEIso B).hom ≫ Q.map v.map := by
  obtain ⟨T, u, v, hv, he⟩ :=
    chartNerve_projection X(B) (model X(B)) (op (ChartSite.AffineEtale.whole B.obj))
  let i := (BEF).map ((RA).map u)
  let j := (BEF).map ((RA).map v)
  have hj : BEQuasiIso RH j := realized_weak v hv
  have h : Q.map i.map = (chartAffineBEIso B).hom ≫ Q.map j.map := by
    apply (cancel_mono (nerveDerived T).hom).mp
    erw [Category.assoc, nerveDerived_natural u, nerveDerived_natural v, he,
      ← Category.assoc (chartAffineBEIso B).hom, chartAffineBEIso_fac, Category.assoc,
      Category.assoc]
    rfl
  refine ⟨_, i, j, ?_, hj, h⟩
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ i.map).mp
  rw [h]
  exact IsIso.comp_isIso' (chartAffineBEIso B).isIso_hom
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ j.map).mpr hj)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. A split augmentation gives a
single strict map out of the chart algebra representing the prescribed
comparison, by evaluation followed by the retraction on nerves. -/
theorem chartAffineBE_of_split (B : SmoothZ)
    (hs : ChartResolutionWith X(B) (model X(B)) True) :
    ∃ j : chartBEAlgebra X(B) ⟶ affineBEFunctor.obj B, BEQuasiIso RH j ∧
      (siteBarIso X(B)).inv ≫ Q.map (geometricBEMap X(B)).map ≫
        Q.map j.map ≫ (affineBarIso B).hom = (rawChartAffineIso B).hom := by
  obtain ⟨T, u, v, hv, hs₁, he⟩ :=
    projectResolution X(B) (model X(B)) hs (op (ChartSite.AffineEtale.whole B.obj))
  obtain ⟨r, hr⟩ := hs₁ trivial
  let f := u ≫ r
  have hf : Q.map (Amap f) = (chartRealize X(B) (model X(B))).hom ≫
      evaluate X(B) (model X(B)) (op (ChartSite.AffineEtale.whole B.obj)) := by
    refine ((AC ⋙ Q).map_comp u r).trans ?_
    have h : Q.map (Amap v) ≫ Q.map (Amap r) = 𝟙 _ :=
      ((AC ⋙ Q).map_comp v r).symm.trans ((congrArg (AC ⋙ Q).map hr).trans ((AC ⋙ Q).map_id _))
    erw [he, Category.assoc, Category.assoc, h, Category.comp_id]
    rfl
  let j : chartBEAlgebra X(B) ⟶ affineBEFunctor.obj B := (BEF).map ((RA).map f)
  have hj : Q.map j.map = (chartAffineBEIso B).hom := by
    apply (cancel_mono (nerveDerived B[B]).hom).mp
    erw [nerveDerived_natural f, hf, chartAffineBEIso_fac]
  refine ⟨j, ?_, ?_⟩
  · apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ j.map).mp
    rw [hj]
    exact (chartAffineBEIso B).isIso_hom
  · rw [hj]
    exact chartAffineBEIso_raw B

end Affine

end Masullo.Complete.EInfinity
