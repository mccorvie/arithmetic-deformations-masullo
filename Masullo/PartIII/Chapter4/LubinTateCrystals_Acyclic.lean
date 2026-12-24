module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Charts
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
import Masullo.PartIII.Chapter4.LubinTateCrystals_Acyclic_Imports

/-! Complete, Theorem III.4.3.5.1, p. 334. Acyclicity of a crystal on a whole chart.

The fixed-chart inclusion uses the entire small étale site. The restriction argument
adapts `Foundations.ChartSite.FibreAcyclicity` to that inclusion. We pass from modules
to abelian sheaves as in `ADII.Site.AffineFibres`, now with coefficients in universe
one, and use the affine étale basis to identify the underlying quasi-coherent sheaf. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit
open CategoryTheory Limits Opposite NumberField IsDedekindDomain AlgebraicGeometry
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {X : (smoothBSchemes H).FullSubcategory} (ch : DeformationChart X)

private def fibre : (deformationChartScheme M ch).Etale ⥤ DeformationSiteObj M X where
  obj U := ⟨ch, U⟩
  map {U V} f := ⟨𝟙 ch, f.left, by
    change f.left ≫ V.hom = U.hom ≫ deformationChartSchemeMap M (𝟙 ch)
    rw [schemeMap_id]
    exact f.w.trans (Category.comp_id _).symm⟩
  map_id _ := rfl
  map_comp _ _ := DeformationSiteHom.ext (Category.id_comp _).symm rfl

private theorem fibre_pullbacks :
    PreservesLimitsOfShape WalkingCospan (fibre M ch) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W f g _
  let F := fibre M ch
  let p := pullback.fst f g
  let q := pullback.snd f g
  have h : IsPullback p.left q.left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget _ ⋙ CategoryTheory.Over.forget _)
  refine ⟨_, p, q, IsPullback.of_hasPullback f g, ?_⟩
  have w : F.map p ≫ F.map f = F.map q ≫ F.map g := by
    rw [← F.map_comp, ← F.map_comp, pullback.condition]
  have lift (s : PullbackCone (F.map f) (F.map g)) :
      ∃ l : s.pt ⟶ F.obj (pullback f g), l ≫ F.map p = s.fst ∧ l ≫ F.map q = s.snd := by
    have e : s.fst.schemeHom ≫ f.left = s.snd.schemeHom ≫ g.left :=
      congrArg DeformationSiteHom.schemeHom s.condition
    have ec : s.fst.chartHom ≫ 𝟙 ch = s.snd.chartHom ≫ 𝟙 ch :=
      congrArg DeformationSiteHom.chartHom s.condition
    let l := h.lift _ _ e
    refine ⟨⟨s.fst.chartHom, l, ?_⟩, DeformationSiteHom.ext (Category.comp_id _) (h.lift_fst _ _ e),
      DeformationSiteHom.ext (ec.trans (Category.comp_id _)) (h.lift_snd _ _ e)⟩
    change l ≫ (pullback f g).hom = _
    exact (congrArg (l ≫ ·) p.w.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.hom) (h.lift_fst _ _ e)).trans s.fst.comm))
  choose l hl hr using lift
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ l hl hr ?_)
  intro s m hm hn
  have e := hm.trans (hl s).symm
  refine DeformationSiteHom.ext ((cancel_mono (𝟙 ch)).mp (congrArg DeformationSiteHom.chartHom e)) ?_
  exact h.hom_ext (congrArg DeformationSiteHom.schemeHom e)
    (congrArg DeformationSiteHom.schemeHom (hn.trans (hr s).symm))

private theorem fibre_cover {Y : Scheme.{0}} {U : Y.Etale} (S : Sieve U) :
    S ∈ Y.smallEtaleTopology U ↔ ∀ x : U.left, ∃ (V : Y.Etale) (f : V ⟶ U) (y : V.left),
      S f ∧ AlgebraicGeometry.Etale f.left ∧ f.left y = x := by
  have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have h : Y.smallEtaleTopology = Y.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  rw [h]
  exact Scheme.mem_toGrothendieck_smallPretopology U S

private theorem fibre_continuous :
    (fibre M ch).IsContinuous (deformationChartScheme M ch).smallEtaleTopology
      (deformationSiteTopology M X) := by
  have := fibre_pullbacks M ch
  have hc : CoverPreserving (deformationChartScheme M ch).smallEtaleTopology
      (deformationSiteTopology M X) (fibre M ch) := by
    constructor
    intro U S hS
    have hm : ∀ (o : DeformationSiteObj M X) (s : Sieve o), ContainsDeformationCover M o s →
        s ∈ deformationSiteTopology M X o := by
      intro o s hs
      apply (GrothendieckTopology.mem_sInf _ _).mpr
      exact fun J hJ ↦ hJ o s hs
    apply hm
    intro x
    obtain ⟨V, f, y, hf, he, hy⟩ := (fibre_cover S).mp hS x
    exact ⟨V, (fibre M ch).map f, Presieve.image_mem_functorPushforward (fibre M ch) _ hf, rfl, he, y, hy⟩
  have : (fibre M ch).PreservesOneHypercovers.{1} (deformationChartScheme M ch).smallEtaleTopology
      (deformationSiteTopology M X) := Functor.PreservesOneHypercovers.of_coverPreserving hc
  exact Functor.isContinuous_of_preservesOneHypercovers.{1} _ _ _

-- Pull back a fixed-chart arrow along any site arrow. The new object is
-- étale over the source chart via the first projection.
private theorem fibre_square {A T : DeformationSiteObj M X} (f : A ⟶ T)
    {W : (deformationChartScheme M T.chart).Etale}
    (g : DeformationSiteHom M ⟨T.chart, W⟩ T) (hi : g.chartHom = 𝟙 T.chart)
    (he : AlgebraicGeometry.Etale g.schemeHom) :
    ∃ (V : (deformationChartScheme M A.chart).Etale)
      (p : DeformationSiteHom M ⟨A.chart, V⟩ A)
      (q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩),
      p ≫ f = q ≫ g ∧ p.chartHom = 𝟙 A.chart ∧ AlgebraicGeometry.Etale p.schemeHom ∧
      IsPullback p.schemeHom q.schemeHom f.schemeHom g.schemeHom := by
  let u := pullback.fst f.schemeHom g.schemeHom
  let v := pullback.snd f.schemeHom g.schemeHom
  have hu : AlgebraicGeometry.Etale u :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst f.schemeHom g.schemeHom))
  let V : (deformationChartScheme M A.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ A.etale.hom) inferInstance
  have hg : g.schemeHom ≫ T.etale.hom = W.hom := by
    rw [g.comm, hi, schemeMap_id]
    exact Category.comp_id W.hom
  have huv : u ≫ f.schemeHom = v ≫ g.schemeHom := pullback.condition
  let p : DeformationSiteHom M ⟨A.chart, V⟩ A :=
    ⟨𝟙 A.chart, u, by
      rw [schemeMap_id]
      exact (Category.comp_id (u ≫ A.etale.hom)).symm⟩
  let q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩ :=
    ⟨f.chartHom, v, by
      change v ≫ W.hom = (u ≫ A.etale.hom) ≫ deformationChartSchemeMap M f.chartHom
      rw [← hg, ← Category.assoc, ← huv, Category.assoc, f.comm, Category.assoc]⟩
  refine ⟨V, p, q, DeformationSiteHom.ext ?_ huv, rfl, hu, IsPullback.of_hasPullback _ _⟩
  change 𝟙 A.chart ≫ f.chartHom = f.chartHom ≫ g.chartHom
  rw [hi, Category.id_comp, Category.comp_id]

private theorem fibre_pullbackCover {A T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) (f : A ⟶ T) :
    ContainsDeformationCover M A (s.pullback f) := by
  intro x
  obtain ⟨W, g, hg, hi, he, y, hy⟩ := hs (f.schemeHom.base x)
  obtain ⟨V, p, q, h, hp, ep, H⟩ := fibre_square M f g hi he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨V, p, ?_, hp, ep, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private def verticalTopology : GrothendieckTopology (DeformationSiteObj M X) where
  sieves T := {s | ContainsDeformationCover M T s}
  top_mem' T x := ⟨T.etale, 𝟙 T, trivial, rfl,
    inferInstanceAs (AlgebraicGeometry.Etale (𝟙 T.etale.left)), x, rfl⟩
  pullback_stable' _ _ _ f h := fibre_pullbackCover M _ h f
  transitive' T S hS R hR x := by
    obtain ⟨V, f, hf, fi, fe, y, hy⟩ := hS x
    obtain ⟨W, g, hg, gi, ge, z, hz⟩ := hR hf y
    refine ⟨W, (show (⟨T.chart, W⟩ : DeformationSiteObj M X) ⟶ T from g ≫ f), hg, ?_,
      inferInstanceAs (AlgebraicGeometry.Etale (g.schemeHom ≫ f.schemeHom)), z, ?_⟩
    · exact (congrArg₂ CategoryStruct.comp gi fi).trans (Category.id_comp _)
    · exact (congrArg f.schemeHom.base hz).trans hy

private theorem fibre_cocontinuous :
    (fibre M ch).IsCocontinuous (deformationChartScheme M ch).smallEtaleTopology
      (deformationSiteTopology M X) := by
  constructor
  intro U S hS
  apply (fibre_cover _).mpr
  have h : deformationSiteTopology M X ≤ verticalTopology M (X := X) :=
    sInf_le (fun _ _ h ↦ h)
  intro x
  obtain ⟨V, f, hf, fi, fe, y, hy⟩ := (show ContainsDeformationCover M _ S from h _ hS) x
  have e : f.schemeHom ≫ U.hom = V.hom := by
    refine f.comm.trans ?_
    rw [fi, schemeMap_id]
    exact Category.comp_id _
  let g : V ⟶ U := MorphismProperty.Over.homMk f.schemeHom e
  have eq : (fibre M ch).map g = f := DeformationSiteHom.ext fi.symm rfl
  exact ⟨V, g, y, show S ((fibre M ch).map g) from eq.symm ▸ hf, fe, hy⟩

private theorem s_flat (H : Type) [Field H] [NumberField H] :
    Module.Flat ℤ (ULift.{1} (PowerSeries (𝓞 H))) := by
  have h : Module.IsTorsionFree ℤ (ULift.{1} (PowerSeries (𝓞 H))) := by
    constructor
    intro r hr x y hxy
    change r • x = r • y at hxy
    rw [zsmul_eq_mul, zsmul_eq_mul] at hxy
    refine mul_left_cancel₀ ?_ hxy
    intro eq
    have q := congrArg (ULift.ringEquiv (R := PowerSeries (𝓞 H))) eq
    rw [map_intCast, map_zero] at q
    have hh := congrArg PowerSeries.constantCoeff q
    rw [map_intCast, map_zero] at hh
    exact hr.ne_zero (Int.cast_eq_zero.mp hh)
  infer_instance

-- Pullbacks and equalizers inside each component give exact colimits on the opposite comma category.
private theorem vertical_equalize {C : Type*} [Category* C] [HasPullbacks C]
    {X Y T : C} (a b : X ⟶ Y) (t : Y ⟶ T) (w : a ≫ t = b ≫ t) :
    ∃ (Z : C) (f : Z ⟶ X), f ≫ a = f ≫ b := by
  let g := pullback.lift a b w
  let d := pullback.lift (𝟙 Y) (𝟙 Y) (f := t) (g := t) rfl
  have e := pullback.condition (f := g) (g := d)
  refine ⟨_, pullback.fst g d, ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst t t) e
  have h₂ := congrArg (· ≫ pullback.snd t t) e
  simp only [g, d, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.trans h₂.symm

-- Only the AB5 argument uses a small model. Both sites retain their original categories.
private theorem vertical_exact {C : Type 1} [Category.{0} C]
    [HasPullbacks C] (h : ∀ {X Y : C} (a b : X ⟶ Y), ∃ (T : C) (t : Y ⟶ T), a ≫ t = b ≫ t)
    (B : Type*) [Category.{1} B] [Abelian B]
    [HasColimitsOfSize.{1, 1} B] [HasColimitsOfSize.{0, 1} B] [AB5OfSize.{1, 1} B] :
    HasExactColimitsOfShape Cᵒᵖ B := by
  let e := equivSmallModel.{1} C
  have : HasPullbacks (SmallModel.{1} C) := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasExactColimitsOfShape (SmallModel.{1} C)ᵒᵖ B := by
    apply CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      exact ⟨op (pullback a.unop b.unop), (pullback.fst _ _).op, (pullback.snd _ _).op,
        Quiver.Hom.unop_inj pullback.condition⟩
    · intro x y a b
      obtain ⟨T, t, ht⟩ := h (e.inverse.map a.unop) (e.inverse.map b.unop)
      let s := e.inverse.preimage (t ≫ (e.unitIso.app T).hom)
      have hs : a.unop ≫ s = b.unop ≫ s := by
        apply e.inverse.map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc,
          ht, Category.assoc]
      obtain ⟨Z, f, hf⟩ := vertical_equalize _ _ _ hs
      exact ⟨op Z, f.op, Quiver.Hom.unop_inj hf⟩
  exact HasExactColimitsOfShape.of_domain_equivalence B e.symm.op

private theorem comma_exact (V : DeformationSiteObj M X) (A : Type 1) [CommRing A] :
    HasExactColimitsOfShape (StructuredArrow V (fibre M ch))ᵒᵖ (ModuleCat.{1} A) := by
  have := fibre_pullbacks M ch
  apply vertical_exact
  intro Y Z a b
  let t : Z.right ⟶ Scheme.Etale.mk (𝟙 (deformationChartScheme M ch)) :=
    MorphismProperty.Over.homMk Z.right.hom (Category.comp_id _)
  have ht : a.right ≫ t = b.right ≫ t := by
    apply MorphismProperty.Over.Hom.ext
    exact a.right.w.trans b.right.w.symm
  exact ⟨StructuredArrow.mk (Z.hom ≫ (fibre M ch).map t),
    StructuredArrow.homMk t rfl, StructuredArrow.hom_ext _ _ ht⟩

variable (A : Type 1) [CommRing A]
attribute [local instance] fibre_continuous fibre_cocontinuous

private def pullFibre := (fibre M ch).sheafPushforwardContinuous (ModuleCat.{1} A)
  (deformationChartScheme M ch).smallEtaleTopology (deformationSiteTopology M X)

private instance instPullFibreAdd : (pullFibre M ch A).Additive where map_add := by intros; rfl

variable [HasSheafify (deformationSiteTopology M X) (ModuleCat.{1} A)]
    [HasSheafify (deformationChartScheme M ch).smallEtaleTopology (ModuleCat.{1} A)]

private theorem pullFibre_exact : (pullFibre M ch A).PreservesHomology := by
  let G := fibre M ch
  let J := (deformationChartScheme M ch).smallEtaleTopology
  let K := deformationSiteTopology M X
  have : (pullFibre M ch A).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{1} A) J K).isRightAdjoint
  have : (pullFibre M ch A).IsLeftAdjoint :=
    (G.sheafAdjunctionCocontinuous (ModuleCat.{1} A) J K).isLeftAdjoint
  exact Functor.preservesHomologyOfExact _

private theorem pullFibre_injective : (pullFibre M ch A).PreservesInjectiveObjects := by
  let G := fibre M ch
  let J := (deformationChartScheme M ch).smallEtaleTopology
  let K := deformationSiteTopology M X
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ ModuleCat.{1} A) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have : HasExactColimitsOfShape (StructuredArrow V.unop G)ᵒᵖ (ModuleCat.{1} A) :=
      comma_exact M ch V.unop A
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) (ModuleCat.{1} A) :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{1} A) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat.{1} A) J K) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{1} A) ⋙
      G.op.lan ⋙ presheafToSheaf K (ModuleCat.{1} A)))
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{1} A) J K)

section ForgetScalars
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type 1) [CommRing R]
    [HasSheafify J (ModuleCat.{1} R)] [HasSheafify J Ab.{1}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{1} R) Ab.{1})]

/-- Flatness over the integers makes extension of scalars preserve monomorphisms. -/
private theorem extend_mono [Module.Flat ℤ R] :
    (ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    let N := (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R)
    let e : N ≃+ R := AddEquiv.refl R
    have : Module.Flat ℤ N := Module.Flat.of_linearEquiv e.toIntLinearEquiv
    exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := N) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))

/-- Over a flat base, the left adjoint to the forgetful functor preserves
monomorphisms pointwise. This applies both to presheaves and to diagrams. -/
private theorem forget_leftAdjoint (D : Type 1) [Category.{0} D] [Module.Flat ℤ R] :
    ∃ L : Ab.{1} ⥤ ModuleCat.{1} R,
      Nonempty (L ⊣ forget₂ (ModuleCat.{1} R) Ab.{1}) ∧
      ((Functor.whiskeringRight D _ _).obj L).PreservesMonomorphisms := by
  let E := (forget₂ (ModuleCat.{1} ℤ) Ab.{1}).asEquivalence
  let L := E.symm.functor ⋙ ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)
  have := extend_mono R
  refine ⟨L, ⟨E.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{1} (Int.castRingHom R))⟩, ⟨fun {X Y} f hf => ?_⟩⟩
  have h' (i : D) : Mono ((Functor.whiskerRight f L).app i) := by
    have := (NatTrans.mono_iff_mono_app _).mp hf i
    exact L.map_mono _
  exact NatTrans.mono_of_mono_app (Functor.whiskerRight f L)

/-- Over a flat base, forgetting the module structure preserves injective sheaves. -/
private theorem forget_injective [Module.Flat ℤ R] :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).PreservesInjectiveObjects := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := forget_leftAdjoint R Cᵒᵖ
  have : (Sheaf.composeAndSheafify J L).PreservesMonomorphisms := by
    have : (sheafToPresheaf J Ab.{1}).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf J (ModuleCat.{1} R)).PreservesMonomorphisms := inferInstance
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J adj)

/-- Forgetting scalars on sheaves preserves addition of morphisms. -/
private theorem forget_additive :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).Additive := ⟨by intros; rfl⟩

attribute [local instance] forget_additive

/-- The forgetful functor on module sheaves is exact. -/
private theorem forget_exact :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).PreservesHomology := by
  let U := forget₂ (ModuleCat.{1} R) Ab.{1}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{1} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{1} ℤ) Ab.{1}))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J Ab.{1}).counit)
  have : (ModuleCat.coextendScalars.{0, 1, 1} (Int.castRingHom R)).IsRightAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{1} (Int.castRingHom R)).isRightAdjoint
  have hL : (sheafCompose J U).IsLeftAdjoint :=
    ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  have hR : (sheafCompose J U).IsRightAdjoint :=
    (Sheaf.adjunction J ((Adjunction.ofIsRightAdjoint (forget₂ (ModuleCat.{1} ℤ) Ab.{1})).comp
      (ModuleCat.extendRestrictScalarsAdj.{1} (Int.castRingHom R)))).isRightAdjoint
  exact Functor.preservesHomologyOfExact (sheafCompose J U)

end ForgetScalars

open Masullo.Foundations.ChartSite Stacks.Sheaves.UniverseLift

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Compare the two derived evaluation functors before using affine vanishing.
private theorem liftVanishing {R : CommRingCat.{0}} (N : ModuleCat.{0} R)
    (W : (Spec R).Etale) (hw : IsAffine W.left) (n : ℕ) (hn : 0 < n) :
    let J := (Spec R).smallEtaleTopology
    let G := sheafToPresheaf J Ab.{1} ⋙ (CategoryTheory.evaluation _ _).obj (op W)
    IsZero ((G.rightDerived n).obj ((uliftSheafFunctor.{1, 0} J).obj (fibreQC N))) := by
  intro J G
  let Γ₀ := sheafToPresheaf J Ab.{0} ⋙ (CategoryTheory.evaluation _ _).obj (op W)
  let L := uliftSheafFunctor.{1, 0} J
  let U := AddCommGrpCat.uliftFunctor.{1, 0}
  have h := (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived Γ₀ _).mp
    (fibreQC_rightAcyclic N W hw) n hn
  let e := Functor.rightDerivedIsoOfSquare L Γ₀ G U (Iso.refl _) n
  exact (U.map_isZero h).of_iso (e.app (fibreQC N)).symm

open Masullo.ADII.Site.AffineFibres HomologicalComplex
private theorem of_fibreQC [Module.Flat ℤ A] {R : CommRingCat.{0}}
    [HasSheafify (Spec R).smallEtaleTopology (ModuleCat.{1} A)]
    (U : (Spec R).Etale) (hu : IsAffine U.left)
    (P : Sheaf (Spec R).smallEtaleTopology (ModuleCat.{1} A)) (I : InjectiveResolution P)
    (N : ModuleCat.{0} R)
    (e : P.obj ⋙ forget₂ _ Ab.{1} ≅ (fibreQC N).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) :
    QuasiIso (((sheafToPresheaf _ (ModuleCat.{1} A) ⋙
      (CategoryTheory.evaluation _ _).obj (op U)).mapHomologicalComplex (.up ℕ)).map I.ι) := by
  let J := (Spec R).smallEtaleTopology
  let V := forget₂ (ModuleCat.{1} A) Ab.{1}
  let F := sheafCompose J V
  let G := sheafToPresheaf J Ab.{1} ⋙ (CategoryTheory.evaluation _ _).obj (op U)
  have : F.Additive := forget_additive J A
  have : F.PreservesHomology := forget_exact J A
  have : F.PreservesInjectiveObjects := forget_injective J A
  let φ : F.obj P ≅ (uliftSheafFunctor.{1, 0} J).obj (fibreQC N) := ObjectProperty.isoMk _ e
  apply (quasiIso_map_iff_of_preservesHomology _ V).mp
  refine quasiIso_map_of_mapInjectiveResolution I F G ?_
  exact quasiIso_map_of_vanishing _ G fun n hn ↦
    (liftVanishing N U hu n hn).of_iso ((G.rightDerived n).mapIso φ)

open Masullo.ADIV
open scoped TensorProduct

-- The two vertical isomorphisms in the square of rings will be the affine section isomorphisms.
private theorem tensor_change {R S B D : CommRingCat.{0}} (e : R ≅ S) (a : B ≅ D)
    (f : R ⟶ B) (g : S ⟶ D) (h : f ≫ a.hom = e.hom ≫ g)
    (N : ModuleCat.{0} S) :
    letI := f.hom.toAlgebra
    let M := (ModuleCat.restrictScalars e.hom.hom).obj N
    ∃ t : AddCommGrpCat.of (B ⊗[R] M) ≅ (forget₂ _ Ab).obj ((ModuleCat.extendScalars g.hom).obj N),
      ∀ b m, t.hom (b ⊗ₜ[R] m) =
        (fun y : (ModuleCat.extendScalars g.hom).obj N ↦ a.hom b • y)
          ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app N m) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  intro M
  let i := e.commRingCatIsoToRingEquiv
  have := RingHomInvPair.of_ringEquiv i
  have := RingHomInvPair.of_ringEquiv_symm i
  let p : B ≃ₛₗ[(i : R →+* S)] D :=
    { a.commRingCatIsoToRingEquiv with
      map_smul' := fun r b ↦ (map_mul a.hom.hom (f.hom r) b).trans
        (congrArg (· * a.hom.hom b) (ConcreteCategory.congr_hom h r)) }
  let q : M ≃ₛₗ[(i : R →+* S)] N :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨(TensorProduct.congr p q).toAddEquiv.toAddCommGrpIso, fun b m ↦ ?_⟩
  change (a.hom.hom b) ⊗ₜ[S] (m : N) = (a.hom.hom b) • ((1 : D) ⊗ₜ[S] (m : N))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem cartesian_tensor {C : Type 1} [Category.{0} C] (P : Cᵒᵖ ⥤ CommRingCat.{0})
    (L : PresheafOfModules.{0} (P ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j)
    (hg : IsIso (chartPullback P L g)) {R B : CommRingCat.{0}}
    (e : R ≅ P.obj i) (a : B ≅ P.obj j) (f : R ⟶ B) (h : f ≫ a.hom = e.hom ≫ P.map g) :
    letI := f.hom.toAlgebra
    let N := (ModuleCat.restrictScalars e.hom.hom).obj (L.obj i)
    ∃ t : AddCommGrpCat.of (B ⊗[R] N) ≅ L.presheaf.obj j,
      ∀ b m, t.hom (b ⊗ₜ[R] m) = (a.hom b • L.map g (m : L.obj i) : L.obj j) := by
  let := f.hom.toAlgebra
  intro N
  obtain ⟨t, ht⟩ := tensor_change e a f (P.map g) h (L.obj i)
  refine ⟨t ≪≫ (forget₂ _ Ab).mapIso (asIso (chartPullback P L g)), fun b m ↦ ?_⟩
  refine (congrArg (chartPullback P L g) (ht b m)).trans ?_
  exact (map_smul (chartPullback P L g).hom _ _).trans
    (congrArg (a.hom b • ·) (chartPullback_one_tmul P L g m))

section Basis

private def localRing (ch : DeformationChart X) : CommRingCat.{0} :=
  CommRingCat.of (deformationChartRing M ch)

variable (L : (IsLocallyFreeCrystal M X).FullSubcategory)

private def localModule : ModuleCat.{0} (localRing M ch) :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (localRing M ch)).inv.hom).obj
    (L.obj.obj (op (wholeChart ch)))

private def toWhole (U : (Spec (localRing M ch)).Etale) :
    (fibre M ch).obj U ⟶ wholeChart ch :=
  (fibre M ch).map (show U ⟶ Scheme.Etale.mk (𝟙 (Spec (localRing M ch))) from
    MorphismProperty.Over.homMk U.hom (Category.comp_id _))

private def mulSection (o : DeformationSiteObj M X) (b : (siteRings M X).obj (op o))
    (m : L.obj.obj (op o)) : L.obj.obj (op o) := b • m

-- Pure tensors both describe the comparison and detect equality on every affine étale object.
private theorem value_iso (U : (Spec (localRing M ch)).AffineEtale) :
    let V := (Scheme.AffineEtale.Spec _).obj U
    let o := (fibre M ch).obj V
    let N := localModule M ch L
    ∃ t : (fibreQC N).obj.obj (op V) ≅ L.obj.presheaf.obj (op o),
      (∀ b m, t.hom (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m) =
        mulSection M L o ((Scheme.ΓSpecIso U.left.unop).inv b)
          (L.obj.map (toWhole M ch V).op m)) ∧
      ∀ (B : Ab.{0}) (f g : (fibreQC N).obj.obj (op V) ⟶ B),
        (∀ b m, f (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m) =
          g (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m)) → f = g := by
  intro V o N
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  let := f.hom.toAlgebra
  obtain ⟨u, hu⟩ := fibreQC_tensor N f U.hom (Spec.map_preimage _)
  have hi := L.property.1.2 (toWhole M ch V)
    (inferInstanceAs (IsAffine (Spec (localRing M ch))))
    (inferInstanceAs (IsAffine (Spec U.left.unop)))
  have h : f ≫ (Scheme.ΓSpecIso U.left.unop).inv =
      (Scheme.ΓSpecIso (localRing M ch)).inv ≫ U.hom.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality, Spec.map_preimage]
  obtain ⟨t, ht⟩ := cartesian_tensor _ _ _ hi (Scheme.ΓSpecIso (localRing M ch)).symm
    (Scheme.ΓSpecIso U.left.unop).symm f h
  refine ⟨u.symm ≪≫ t, fun b m ↦ ?_, fun B p q hp ↦ ?_⟩
  · exact (congrArg (fun z ↦ t.hom (u.inv z)) (hu b m).symm).trans
      ((congrArg t.hom (ConcreteCategory.congr_hom u.hom_inv_id _)).trans (ht b m))
  · apply (cancel_epi u.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : U.left.unop ⊗[localRing M ch] N) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul b m =>
      exact (congrArg p (hu b m)).trans ((hp b m).trans (congrArg q (hu b m)).symm)

private theorem restrict_toWhole {U V : (Spec (localRing M ch)).Etale} (f : V ⟶ U)
    (b : Γ(U.left, ⊤)) (m : localModule M ch L) :
    L.obj.presheaf.map ((fibre M ch).map f).op
        (mulSection M L ((fibre M ch).obj U) b
          (L.obj.map (toWhole M ch U).op m)) =
      (mulSection M L ((fibre M ch).obj V) (f.left.appTop b))
        (L.obj.map (toWhole M ch V).op m) := by
  have e : (fibre M ch).map f ≫ toWhole M ch U = toWhole M ch V :=
    DeformationSiteHom.ext (Category.id_comp _) f.w
  have w : (toWhole M ch U).op ≫ ((fibre M ch).map f).op = (toWhole M ch V).op :=
    congrArg Quiver.Hom.op e
  have h := (L.obj.presheaf.map_comp (toWhole M ch U).op ((fibre M ch).map f).op).symm.trans
    (congrArg L.obj.presheaf.map w)
  exact (L.obj.map_smul ((fibre M ch).map f).op b _).trans
    (congrArg (mulSection M L ((fibre M ch).obj V) (f.left.appTop b))
      (ConcreteCategory.congr_hom h m))

private theorem iso_on_basis :
    let F := (Scheme.AffineEtale.Spec (Spec (localRing M ch))).op
    Nonempty (F ⋙ (fibreQC (localModule M ch L)).obj ≅
      F ⋙ (fibre M ch).op ⋙ L.obj.presheaf) := by
  intro F
  choose t ht hex using value_iso M ch L
  refine ⟨NatIso.ofComponents (fun U ↦ t U.unop) ?_⟩
  intro U V g
  let f := (Scheme.AffineEtale.Spec _).map g.unop
  let r := g.unop.left.unop
  apply hex U.unop
  intro b m
  have h := fibreQCSection_map (localModule M ch L) f ((Scheme.ΓSpecIso U.unop.left.unop).inv b) m
  have h' : f.left.appTop ((Scheme.ΓSpecIso U.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso V.unop.left.unop).inv (r b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality r) b).symm
  rw [h'] at h
  refine (congrArg (t V.unop).hom h).trans ((ht V.unop (r b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (L.obj.presheaf.map ((fibre M ch).map f).op) (ht U.unop b m)).symm
  have w := restrict_toWhole M ch L f ((Scheme.ΓSpecIso U.unop.left.unop).inv b) m
  rw [h'] at w
  exact w.symm

end Basis

private theorem iso_on_fibre (L : (IsLocallyFreeCrystal M X).FullSubcategory) :
    Nonempty ((fibre M ch).op ⋙ L.obj.presheaf ≅ (fibreQC (localModule M ch L)).obj) := by
  let Y := Spec (localRing M ch)
  have : (fibre M ch).IsContinuous Y.smallEtaleTopology (deformationSiteTopology M X) :=
    fibre_continuous M ch
  let P : Sheaf Y.smallEtaleTopology Ab.{0} :=
    ⟨_, (fibre M ch).op_comp_isSheaf_of_isSheaf _ _ _ L.property.1.1⟩
  let F := (Scheme.AffineEtale.sheafEquiv Y Ab.{0}).inverse ⋙ sheafToPresheaf _ _
  obtain ⟨e⟩ := iso_on_basis M ch L
  let k : F.obj (fibreQC (localModule M ch L)) ≅ F.obj P := e
  exact ⟨(sheafToPresheaf _ _).mapIso (F.preimageIso k).symm⟩

private theorem fibre_quasiIso [Module.Flat ℤ A]
    (L : (IsLocallyFreeCrystal M X).FullSubcategory)
    (P : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} A))
    (I : InjectiveResolution P)
    (e : P.obj ⋙ forget₂ _ Ab.{1} ≅ L.obj.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op (wholeChart ch))).mapHomologicalComplex
      (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map I.ι)) := by
  let Y := Spec (localRing M ch)
  have : HasSheafify (Spec (localRing M ch)).smallEtaleTopology (ModuleCat.{1} A) :=
    inferInstanceAs (HasSheafify (deformationChartScheme M ch).smallEtaleTopology (ModuleCat.{1} A))
  let U : Y.Etale := Scheme.Etale.mk (𝟙 Y)
  let G := sheafToPresheaf (deformationChartScheme M ch).smallEtaleTopology (ModuleCat.{1} A) ⋙
    (CategoryTheory.evaluation _ _).obj (op U)
  have hG : G.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let F := pullFibre M ch A
  have hF : F.PreservesHomology := pullFibre_exact M ch A
  have hI : F.PreservesInjectiveObjects := pullFibre_injective M ch A
  obtain ⟨k⟩ := iso_on_fibre M ch L
  let j : (F.obj P).obj ⋙ forget₂ _ Ab.{1} ≅
      (fibreQC (localModule M ch L)).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
    Functor.isoWhiskerLeft (fibre M ch).op e ≪≫ Functor.isoWhiskerRight k AddCommGrpCat.uliftFunctor.{1, 0}
  exact @quasiIso_map_of_mapInjectiveResolution _ _ _ _ _ _ _ _ _ _ I F G inferInstance
    hF hI hG
    (of_fibreQC A U (inferInstanceAs (IsAffine Y)) (F.obj P) (F.mapInjectiveResolution I)
      (localModule M ch L) j)

local notation "S" => PowerSeries (𝓞 H)

/-- Paper: Complete (III.4.3.5.2), p. 334. The resolution of a crystal stays exact
after evaluation on a whole chart. The comparison `e` identifies its underlying abelian
presheaf with the universe lift of the given crystal. -/
theorem chart_acyclic [HasSheafify (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))]
    (R : Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))))
    (L : (IsLocallyFreeCrystal M X).FullSubcategory)
    (P : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))
    (e : P.obj ⋙ forget₂ _ Ab.{1} ≅ L.obj.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op (wholeChart ch))).mapHomologicalComplex
      (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map (R.ι.app P))) := by
  have := s_flat H
  have : HasSheafify (deformationChartScheme M ch).smallEtaleTopology
      (ModuleCat.{1} (ULift.{1} S)) :=
    HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  let I : InjectiveResolution P :=
    { cocomplex := R.I.obj P, ι := R.ι.app P, quasiIso := R.qi P, injective := R.inj P }
  exact fibre_quasiIso M ch _ L P I e

end Masullo.ADIII.LTCrystals.ChartLimit

/-! ### Acyclicity on an affine crystalline thickening

For the crystalline site the analogue of a fixed chart is the small étale site
of the ambient scheme of the thickening. We use cartesian lifts as in
`LubinTateCrystals_Points` to construct the restriction functor. It is exact and
preserves injectives. The crystal condition identifies the restriction on the
affine étale basis, so the same affine vanishing argument applies. -/

namespace Masullo.ADIII.LTCrystals.ChartLimit
open CategoryTheory Limits Opposite NumberField IsDedekindDomain AlgebraicGeometry

namespace CrystallineFibre

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {X : Over (specB H)}

section Geometry

private theorem ambient_ext {U V : RamifiedCrisObj M X} {f g : U ⟶ V}
    (h : f.t.left = g.t.left) : f = g := by
  have := V.isClosed
  refine RamifiedCrisHom.ext (MorphismProperty.Over.Hom.ext ?_) (Over.OverMorphism.ext h)
  rw [← cancel_mono V.i, ← f.comm, ← g.comm, h]

-- Cartesian étale arrows allow lifts prescribed on the ambient schemes.
private theorem scheme_lift_etale_unique {U V A B : Scheme.{0}} (i : U ⟶ V)
    [UniversalHomeomorphism i] (f : B ⟶ A) [Etale f] (v : V ⟶ A)
    (u : U ⟶ B) (hu : u ≫ f = i ≫ v) :
    ∃! q : V ⟶ B, q ≫ f = v ∧ i ≫ q = u := by
  let s := pullback.lift u i hu
  have hs : s ≫ pullback.snd f v = i := pullback.lift_snd _ _ _
  obtain ⟨σ, ⟨hσ₁, hσ₂⟩, hσu⟩ := Stacks.Etale.existsUnique_section_of_universalHomeomorphism
    i (pullback.snd f v) s hs
  refine ⟨σ ≫ pullback.fst f v, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hσ₁, Category.id_comp]
  · rw [← Category.assoc, hσ₂, pullback.lift_fst]
  · rintro q ⟨hq₁, hq₂⟩
    have hqcond : q ≫ f = (𝟙 V) ≫ v := by rw [hq₁, Category.id_comp]
    have hq' : pullback.lift q (𝟙 V) hqcond = σ := by
      refine hσu _ ⟨pullback.lift_snd _ _ _, pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, pullback.lift_fst, hq₂, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, hs]
    rw [← hq', pullback.lift_fst]

private theorem liftThroughCartesian {B D T : RamifiedCrisObj M X}
    (g : B ⟶ T) (hg : IsRamifiedCrisEtaleArrow M g) (k : D ⟶ T)
    (q : D.T.left ⟶ B.T.left) (hq : q ≫ g.t.left = k.t.left) :
    ∃ b : D ⟶ B, k = b ≫ g ∧ b.t.left = q := by
  obtain ⟨u, hu, hv⟩ := hg.2.exists_lift (D.i ≫ q) k.u.left
    (by rw [Category.assoc, hq, k.comm])
  have huX : u ≫ B.U.hom = D.U.hom := by
    have h : g.u.left ≫ T.U.hom = B.U.hom := g.u.w
    rw [← h, ← Category.assoc, hv]
    exact k.u.w
  let a : D.U ⟶ B.U := MorphismProperty.Over.homMk u huX
  obtain ⟨b, ⟨hb, hbu⟩, _⟩ := RamifiedCrisObj.cartesian_lift_unique g hg k a
    (MorphismProperty.Over.Hom.ext hv)
  have := D.isClosed
  have : UniversalHomeomorphism D.i :=
    Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective D.i
      (Points.thickening_surjective D)
  have := hg.1
  refine ⟨b, hb.symm, ?_⟩
  obtain ⟨_, _, huq⟩ := scheme_lift_etale_unique D.i g.t.left k.t.left (D.i ≫ q)
    (by rw [Category.assoc, hq])
  exact (huq _ ⟨congrArg (fun f : D ⟶ T ↦ f.t.left) hb, by rw [b.comm, hbu]; exact hu⟩).trans
    (huq _ ⟨hq, rfl⟩).symm

private theorem etaleSquares {A B T : RamifiedCrisObj M X} (f : A ⟶ T) (g : B ⟶ T)
    (hg : IsRamifiedCrisEtaleArrow M g) :
    ∃ (D : RamifiedCrisObj M X) (p : D ⟶ A) (q : D ⟶ B),
      p ≫ f = q ≫ g ∧ IsRamifiedCrisEtaleArrow M p ∧
      IsPullback p.t.left q.t.left f.t.left g.t.left := by
  let := hg.1
  obtain ⟨D, a, e, ha, he⟩ := A.exists_etale_lift (pullback.fst f.t.left g.t.left)
  let q := e.hom ≫ pullback.snd f.t.left g.t.left
  have hw : q ≫ g.t.left = a.t.left ≫ f.t.left := by
    rw [he, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨b, hb, hq⟩ := liftThroughCartesian g hg (a ≫ f) q hw
  exact ⟨D, a, b, hb, ha, IsPullback.of_iso_pullback
    ⟨hw.symm.trans (congrArg (· ≫ g.t.left) hq.symm)⟩ e he.symm hq.symm⟩

private theorem pullbackCover
    {T A : RamifiedCrisObj M X} (s : Sieve T) (hs : ContainsRamifiedCrisCover M T s)
    (f : A ⟶ T) : ContainsRamifiedCrisCover M A (s.pullback f) := by
  intro x
  obtain ⟨B, g, hg, he, y, hy⟩ := hs (f.t.left.base x)
  obtain ⟨D, p, q, h, hp, H⟩ := etaleSquares f g he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨D, p, ?_, hp, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private theorem compose {A B T : RamifiedCrisObj M X} {f : A ⟶ B} {g : B ⟶ T}
    (hf : IsRamifiedCrisEtaleArrow M f) (hg : IsRamifiedCrisEtaleArrow M g) :
    IsRamifiedCrisEtaleArrow M (f ≫ g) := by
  have := hf.1
  have := hg.1
  exact ⟨inferInstanceAs (Etale (f.t.left ≫ g.t.left)), hf.2.paste_vert hg.2⟩

private theorem cancel {A B T : RamifiedCrisObj M X} {f : A ⟶ B} {g : B ⟶ T}
    (h : IsRamifiedCrisEtaleArrow M (f ≫ g)) (hg : IsRamifiedCrisEtaleArrow M g) :
    IsRamifiedCrisEtaleArrow M f := by
  have : Etale (f.t.left ≫ g.t.left) := h.1
  have := hg.1
  exact ⟨Etale.of_comp _ g.t.left, IsPullback.of_bot h.2 f.comm hg.2⟩

-- The generating covers already satisfy the topology axioms. This gives
-- the concrete refinement of any covering sieve used for cocontinuity.
private def etaleTopology (M : IntegralModel c) (X : Over (specB H)) :
    GrothendieckTopology (RamifiedCrisObj M X) where
  sieves T := {s | ContainsRamifiedCrisCover M T s}
  top_mem' T x := ⟨T, 𝟙 T, trivial, ⟨inferInstanceAs (Etale (𝟙 T.T.left)),
    (show IsPullback T.i (𝟙 _) (𝟙 _) T.i from
      IsPullback.of_vert_isIso (show CommSq T.i (𝟙 _) (𝟙 _) T.i from ⟨by simp⟩))⟩, x, rfl⟩
  pullback_stable' _ _ _ f h := pullbackCover _ h f
  transitive' T S hS R hR x := by
    obtain ⟨A, f, hf, he, y, hy⟩ := hS x
    obtain ⟨B, g, hg, hd, z, hz⟩ := hR hf y
    exact ⟨B, g ≫ f, hg, compose hd he, z, (congrArg f.t.left.base hz).trans hy⟩

variable {T : RamifiedCrisObj M X} {Y : Scheme.{0}} (e : T.T.left ≅ Y)

private structure Lift (U : Y.Etale) where
  obj : RamifiedCrisObj M X
  π : obj ⟶ T
  iso : obj.T.left ≅ U.left
  et : IsRamifiedCrisEtaleArrow M π
  w : π.t.left ≫ e.hom = iso.hom ≫ U.hom

private def lift (U : Y.Etale) : Lift e U := by
  have h : Nonempty (Lift e U) := by
    obtain ⟨D, p, a, hp, ha⟩ := T.exists_etale_lift (U.hom ≫ e.inv)
    exact ⟨⟨D, p, a, hp, by erw [ha, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]⟩⟩
  exact h.some

variable {U V W : Y.Etale}

private theorem map_exists (f : U ⟶ V) :
    ∃ g : (lift e U).obj ⟶ (lift e V).obj,
      g.t.left = (lift e U).iso.hom ≫ f.left ≫ (lift e V).iso.inv := by
  have h : ((lift e U).iso.hom ≫ f.left ≫ (lift e V).iso.inv) ≫ (lift e V).π.t.left =
      (lift e U).π.t.left := by
    erw [← cancel_mono e.hom, Category.assoc, (lift e V).w, (lift e U).w,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, (show f.left ≫ V.hom = U.hom from f.w)]
  obtain ⟨g, _, hg⟩ := liftThroughCartesian _ (lift e V).et _ _ h
  exact ⟨g, hg⟩

private def inclusion : Y.Etale ⥤ RamifiedCrisObj M X where
  obj U := (lift e U).obj
  map f := (map_exists e f).choose
  map_id U := by
    apply ambient_ext
    rw [(map_exists e (𝟙 U)).choose_spec]
    exact (congrArg ((lift e U).iso.hom ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)
  map_comp {U V W} f g := by
    apply ambient_ext
    change _ = (map_exists e f).choose.t.left ≫ (map_exists e g).choose.t.left
    rw [(map_exists e f).choose_spec, (map_exists e g).choose_spec,
      (map_exists e (f ≫ g)).choose_spec, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg ((lift e U).iso.hom ≫ ·) (Category.assoc f.left g.left _)

private theorem square (f : U ⟶ V) :
    (lift e U).iso.hom ≫ f.left = ((inclusion e).map f).t.left ≫ (lift e V).iso.hom := by
  have h : ((inclusion e).map f).t.left = _ := (map_exists e f).choose_spec
  erw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem map_π (f : U ⟶ V) :
    (inclusion e).map f ≫ (lift e V).π = (lift e U).π := by
  apply ambient_ext
  change ((inclusion e).map f).t.left ≫ (lift e V).π.t.left = _
  erw [← cancel_mono e.hom, Category.assoc, (lift e V).w, (lift e U).w,
    ← Category.assoc, ← square, Category.assoc, (show f.left ≫ V.hom = U.hom from f.w)]
  rfl

private theorem cartesian (f : U ⟶ V) : IsRamifiedCrisEtaleArrow M ((inclusion e).map f) :=
  cancel (f := (inclusion e).map f) (by rw [map_π]; exact (lift e U).et) (lift e V).et

private theorem ambient_pullback {P Q A B : RamifiedCrisObj M X} {p : P ⟶ A} {q : P ⟶ B}
    {f : A ⟶ Q} {g : B ⟶ Q} (hp : IsRamifiedCrisEtaleArrow M p)
    (h : IsPullback p.t.left q.t.left f.t.left g.t.left) : IsPullback p q f g := by
  have w : p ≫ f = q ≫ g := ambient_ext h.w
  have exist (s : PullbackCone f g) : ∃ l : s.pt ⟶ P, l ≫ p = s.fst ∧ l ≫ q = s.snd := by
    have e : s.fst.t.left ≫ f.t.left = s.snd.t.left ≫ g.t.left :=
      congrArg (fun m : s.pt ⟶ Q ↦ m.t.left) s.condition
    obtain ⟨l, hl, hr⟩ := liftThroughCartesian p hp s.fst _ (h.lift_fst _ _ e)
    refine ⟨l, hl.symm, ambient_ext ?_⟩
    change l.t.left ≫ q.t.left = _
    rw [hr, h.lift_snd]
  choose l hl hr using exist
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ l hl hr ?_)
  intro s m hm hn
  exact ambient_ext (h.hom_ext
    (congrArg (fun k : s.pt ⟶ A ↦ k.t.left) (hm.trans (hl s).symm))
    (congrArg (fun k : s.pt ⟶ B ↦ k.t.left) (hn.trans (hr s).symm)))

private theorem pullbacks : PreservesLimitsOfShape WalkingCospan (inclusion e) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W f g _
  let p := pullback.fst f g
  let q := pullback.snd f g
  have h : IsPullback p.left q.left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget _ ⋙ CategoryTheory.Over.forget _)
  refine ⟨_, p, q, IsPullback.of_hasPullback f g, ambient_pullback (cartesian e p) ?_⟩
  exact h.of_iso' _ _ _ _ (square e p) (square e q) (square e f) (square e g)

private theorem inv_point {U V : Scheme.{0}} (a : U ≅ V) (y : V) : a.hom (a.inv y) = y := by
  rw [← Scheme.Hom.comp_apply, a.inv_hom_id]
  rfl

private theorem continuous :
    (inclusion e).IsContinuous Y.smallEtaleTopology (ramifiedCrisTopology M X) := by
  have := pullbacks e
  have hc : CoverPreserving Y.smallEtaleTopology (ramifiedCrisTopology M X) (inclusion e) := by
    constructor
    intro U s hs
    apply (GrothendieckTopology.mem_sInf _ _).mpr
    intro J hJ
    apply hJ
    intro x
    obtain ⟨V, f, y, hf, _, hy⟩ := (fibre_cover s).mp hs ((lift e U).iso.hom x)
    let a := (lift e V).iso
    let b := (lift e U).iso
    refine ⟨_, (inclusion e).map f, Presieve.image_mem_functorPushforward _ _ hf, cartesian e f,
      a.inv y, ?_⟩
    have h : b.hom (((inclusion e).map f).t.left (a.inv y)) = b.hom x := by
      have h₁ := congrArg (fun k : (lift e V).obj.T.left ⟶ U.left ↦ k (a.inv y)) (square e f)
      exact h₁.symm.trans ((congrArg f.left (inv_point a y)).trans hy)
    exact (inv_point b.symm _).symm.trans ((congrArg b.inv h).trans (inv_point b.symm _))
  have : (inclusion e).PreservesOneHypercovers.{1} Y.smallEtaleTopology (ramifiedCrisTopology M X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving hc
  exact Functor.isContinuous_of_preservesOneHypercovers.{1} _ _ _

private theorem cocontinuous :
    (inclusion e).IsCocontinuous Y.smallEtaleTopology (ramifiedCrisTopology M X) := by
  constructor
  intro U s hs
  apply (fibre_cover _).mpr
  intro x
  have le : ramifiedCrisTopology M X ≤ etaleTopology M X := sInf_le (fun _ _ h ↦ h)
  obtain ⟨A, f, hf, he, y, hy⟩ :=
    (show ContainsRamifiedCrisCover M _ s from le _ hs) ((lift e U).iso.inv x)
  have := he.1
  let p := f.t.left ≫ (lift e U).iso.hom
  have : Etale p := by
    have h (Z W D : Scheme.{0}) (u : Z ⟶ W) (v : W ≅ D) [Etale u] :
        Etale (u ≫ v.hom) := inferInstance
    exact h _ _ _ f.t.left (lift e U).iso
  let V : Y.Etale := Scheme.Etale.mk (p ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk p rfl
  have w : (lift e V).iso.hom ≫ f.t.left = ((inclusion e).map a).t.left := by
    erw [← cancel_mono (lift e U).iso.hom, Category.assoc]
    exact square e a
  obtain ⟨b, hb, _⟩ := liftThroughCartesian f he ((inclusion e).map a) _ w
  refine ⟨V, a, y, ?_, inferInstance, ?_⟩
  · change s ((inclusion e).map a)
    rw [hb]
    exact s.downward_closed hf b
  · exact (congrArg (lift e U).iso.hom hy).trans (inv_point _ _)

private theorem whole_iso : Nonempty ((inclusion e).obj (Scheme.Etale.mk (𝟙 Y)) ≅ T) := by
  let U := Scheme.Etale.mk (𝟙 Y)
  let a := lift e U
  have w : a.π.t.left ≫ e.hom = a.iso.hom := a.w.trans (Category.comp_id _)
  have : IsIso a.π.t.left := by
    have : IsIso (a.π.t.left ≫ e.hom) := by rw [w]; exact a.iso.isIso_hom
    exact IsIso.of_isIso_comp_right _ e.hom
  obtain ⟨b, hb, he⟩ := liftThroughCartesian a.π a.et (𝟙 T) (inv a.π.t.left)
    (IsIso.inv_hom_id _)
  refine ⟨⟨a.π, b, ambient_ext ?_, hb.symm⟩⟩
  change a.π.t.left ≫ b.t.left = 𝟙 _
  rw [he, IsIso.hom_inv_id]

end Geometry

section Coefficients

open Masullo.Foundations.ChartSite Stacks.Sheaves.UniverseLift
open scoped TensorProduct

variable (T : RamifiedCrisObj M X) [IsAffine T.T.left] (P : RamifiedCrisCrystal M X)

local notation "R" => T.T.left.presheaf.obj (op ⊤)
local notation "valAt" A => P.sheaf.obj.obj (op A)
local notation "Y" => Spec R
local notation "ι" => inclusion (T := T) T.T.left.isoSpec

-- The module on the whole thickening is small by finite generation.
private theorem small_model (h : letI := P.modStruct T
    Module.Finite R (valAt T)) :
    letI := P.modStruct T
    ∃ N : ModuleCat.{0} R, Nonempty (N ≃ₗ[R] (valAt T)) := by
  let := P.modStruct T
  have : Module.Finite R (valAt T) := h
  have : Small.{0} (valAt T) := Module.Finite.small R _
  exact ⟨ModuleCat.of R (Shrink.{0} (valAt T)), ⟨Shrink.linearEquiv R _⟩⟩

private theorem base_iso {D : RamifiedCrisObj M X} (p : D ⟶ T) (hd : IsAffine D.T.left) :
    letI := p.t.left.appTop.hom.toAlgebra
    letI := P.modStruct T
    ∃ e : (Γ(D.T.left, ⊤) ⊗[R] (valAt T)) ≃+ (valAt D), ∀ b x,
      e (b ⊗ₜ[R] x) = (P.modStruct D).smul b (P.sheaf.obj.map p.op x) := by
  let := p.t.left.appTop.hom.toAlgebra
  let := P.modStruct T
  let := P.modStruct D
  let := Module.compHom (valAt D) p.t.left.appTop.hom
  exact ⟨(LinearEquiv.ofBijective _ (P.baseChange_bijective p hd inferInstance)).toAddEquiv,
    fun _ _ ↦ rfl⟩

private theorem ring_square {W : Scheme.{0}} {B : CommRingCat.{0}}
    (f : R ⟶ B) (p : W ⟶ T.T.left) (a : W ≅ Spec B)
    (h : p ≫ T.T.left.isoSpec.hom = a.hom ≫ Spec.map f) :
    f ≫ (Scheme.ΓSpecIso B).inv ≫ a.hom.appTop = p.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← h,
    Scheme.Hom.comp_appTop, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

private theorem tensor_iso {B : CommRingCat.{0}} {D : RamifiedCrisObj M X} (p : D ⟶ T)
    (hd : IsAffine D.T.left) (f : R ⟶ B) (a : B ≅ Γ(D.T.left, ⊤)) (ha : f ≫ a.hom = p.t.left.appTop)
    (N : ModuleCat.{0} R) (d : letI := P.modStruct T
      N ≃ₗ[R] (valAt T)) :
    letI := f.hom.toAlgebra
    ∃ t : (B ⊗[R] N) ≃+ (valAt D), ∀ b x,
      t (b ⊗ₜ[R] x) = (P.modStruct D).smul (a.hom b) (P.sheaf.obj.map p.op (d x)) := by
  let := f.hom.toAlgebra
  let := p.t.left.appTop.hom.toAlgebra
  let := P.modStruct T
  let v : B ≃ₗ[R] Γ(D.T.left, ⊤) :=
    { a.commRingCatIsoToRingEquiv with
      map_smul' := fun r b ↦ (map_mul a.hom.hom (f.hom r) b).trans
        (congrArg (· * a.hom.hom b) (ConcreteCategory.congr_hom ha r)) }
  obtain ⟨e, he⟩ := base_iso T P p hd
  exact ⟨(TensorProduct.congr v d).toAddEquiv.trans e, fun b x ↦ he (a.hom b) (d x)⟩

private def coeff (U : (Y).Etale) (b : Γ(U.left, ⊤)) (m : valAt T) :
    valAt ((ι).obj U) :=
  let a := lift (T := T) T.T.left.isoSpec U
  (P.modStruct a.obj).smul (a.iso.hom.appTop b) (P.sheaf.obj.map a.π.op m)

private theorem coeff_map {U V : (Y).Etale} (f : V ⟶ U) (b : Γ(U.left, ⊤)) (m : valAt T) :
    P.sheaf.obj.map ((ι).map f).op (coeff T P U b m) = coeff T P V (f.left.appTop b) m := by
  let a := lift (T := T) T.T.left.isoSpec U
  let v := lift (T := T) T.T.left.isoSpec V
  have w : ((ι).map f).t.left.appTop (a.iso.hom.appTop b) = v.iso.hom.appTop (f.left.appTop b) := by
    have h : a.iso.hom.appTop ≫ ((ι).map f).t.left.appTop = f.left.appTop ≫ v.iso.hom.appTop := by
      erw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
      exact congrArg Scheme.Hom.appTop (square T.T.left.isoSpec f).symm
    exact ConcreteCategory.congr_hom h b
  have h : P.sheaf.obj.map ((ι).map f).op (P.sheaf.obj.map a.π.op m) =
      P.sheaf.obj.map v.π.op m := by
    have w' : a.π.op ≫ ((ι).map f).op = v.π.op := congrArg Quiver.Hom.op (map_π T.T.left.isoSpec f)
    exact ConcreteCategory.congr_hom ((P.sheaf.obj.map_comp _ _).symm.trans
      (congrArg P.sheaf.obj.map w')) m
  exact (P.map_smul ((ι).map f) (a.iso.hom.appTop b) _).trans
    (congrArg₂ (P.modStruct v.obj).smul w h)

-- On each affine étale object the comparison sends pure tensors to the
-- corresponding scalar multiples of restricted sections. These determine it.
private theorem basis_value
    (N : ModuleCat.{0} R) (d : letI := P.modStruct T
      N ≃ₗ[R] (valAt T)) (U : (Y).AffineEtale) :
    let V := (Scheme.AffineEtale.Spec _).obj U
    let Q := AddCommGrpCat.uliftFunctor.{1, 0}.obj ((fibreQC N).obj.obj (op V))
    let Z := (forget₂ _ Ab.{1}).obj (valAt ((ι).obj V))
    ∃ t : Q ≅ Z,
      (∀ b m, t.hom (ULift.up (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m)) =
        coeff T P V ((Scheme.ΓSpecIso U.left.unop).inv b) (d m)) ∧
      ∀ (B : Ab.{1}) (r s : Q ⟶ B),
        (∀ b m, r (ULift.up (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m)) =
          s (ULift.up (fibreQCSection N V ((Scheme.ΓSpecIso U.left.unop).inv b) m))) → r = s := by
  intro V Q Z
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  let := f.hom.toAlgebra
  obtain ⟨u, hu⟩ := fibreQC_tensor N f U.hom (Spec.map_preimage _)
  let a := lift (T := T) T.T.left.isoSpec V
  have : IsAffine V.left := inferInstanceAs (IsAffine (Spec U.left.unop))
  have hd : IsAffine a.obj.T.left := isAffine_of_isAffineHom a.iso.hom
  have h : a.π.t.left ≫ T.T.left.isoSpec.hom = a.iso.hom ≫ Spec.map f := by
    rw [Spec.map_preimage]
    exact a.w
  let e : U.left.unop ≅ Γ(a.obj.T.left, ⊤) :=
    (Scheme.ΓSpecIso U.left.unop).symm ≪≫ Scheme.Γ.mapIso a.iso.op
  obtain ⟨t, ht⟩ := tensor_iso T P a.π hd f e (ring_square T f _ _ h) N d
  let v := AddCommGrpCat.uliftFunctor.{1, 0}.mapIso u
  let r : AddCommGrpCat.uliftFunctor.{1, 0}.obj (AddCommGrpCat.of (U.left.unop ⊗[R] N)) ≅ Z :=
    (AddEquiv.ulift.trans t).toAddCommGrpIso
  refine ⟨v.symm ≪≫ r, fun b m ↦ ?_, fun B p q hp ↦ ?_⟩
  · have hm := congrArg (ULift.up.{1}) (hu b m)
    refine (congrArg (fun z ↦ r.hom (v.inv z)) hm.symm).trans ?_
    exact (congrArg r.hom (ConcreteCategory.congr_hom v.hom_inv_id _)).trans (ht b m)
  · apply (cancel_epi v.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    obtain ⟨z⟩ := z
    induction (z : U.left.unop ⊗[R] N) using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (map_add (v.hom ≫ p).hom (ULift.up x) (ULift.up y)).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add (v.hom ≫ q).hom (ULift.up x) (ULift.up y)).symm)
    | tmul b m =>
      have hm := congrArg (ULift.up.{1}) (hu b m)
      exact (congrArg p hm).trans ((hp b m).trans (congrArg q hm).symm)

private theorem basis_iso
    (N : ModuleCat.{0} R) (d : letI := P.modStruct T
      N ≃ₗ[R] (valAt T)) :
    let G := (Scheme.AffineEtale.Spec (Y)).op
    Nonempty (G ⋙ (fibreQC N).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0} ≅
      G ⋙ (ι).op ⋙ P.sheaf.obj ⋙ forget₂ _ Ab.{1}) := by
  intro G
  choose t ht hex using basis_value T P N d
  refine ⟨NatIso.ofComponents (fun U ↦ t U.unop) ?_⟩
  intro U V g
  let f := (Scheme.AffineEtale.Spec _).map g.unop
  let r := g.unop.left.unop
  apply hex U.unop
  intro b m
  have h := fibreQCSection_map N f ((Scheme.ΓSpecIso U.unop.left.unop).inv b) m
  have h' : f.left.appTop ((Scheme.ΓSpecIso U.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso V.unop.left.unop).inv (r b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality r) b).symm
  rw [h'] at h
  refine (congrArg (t V.unop).hom (congrArg ULift.up h)).trans ((ht V.unop (r b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (P.sheaf.obj.map ((ι).map f).op) (ht U.unop b m)).symm
  have w := coeff_map T P f ((Scheme.ΓSpecIso U.unop.left.unop).inv b) (d m)
  rw [h'] at w
  exact w.symm

-- Cover density works for abelian groups in the larger universe as well.
private theorem restriction_iso (h : letI := P.modStruct T
    Module.Finite R (valAt T)) :
    ∃ N : ModuleCat.{0} R, Nonempty ((ι).op ⋙ P.sheaf.obj ⋙ forget₂ _ Ab.{1} ≅
      (fibreQC N).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) := by
  obtain ⟨N, ⟨d⟩⟩ := small_model T P h
  obtain ⟨a⟩ := basis_iso T P N d
  let J := (Y).smallEtaleTopology
  let K := ramifiedCrisTopology M X
  have : (ι).IsContinuous J K := continuous _
  let F := (ι).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (𝓞 H))) J K
  let L := (sheafCompose J (forget₂ _ Ab.{1})).obj (F.obj P.sheaf)
  let Q := (uliftSheafFunctor.{1, 0} J).obj (fibreQC N)
  let G := Scheme.AffineEtale.Spec (Y)
  have : G.IsCoverDense J := Functor.IsDenseSubsite.isCoverDense (Scheme.AffineEtale.topology (Y)) J G
  exact ⟨N, ⟨Functor.IsCoverDense.presheafIso (G := G) (ℱ := L) (ℱ' := Q) a.symm⟩⟩

end Coefficients

section Resolution

open Masullo.ADII.Site.AffineFibres Masullo.Foundations.ChartSite

private theorem evaluation_iso {C A : Type*} [Category* C] [Category* A] [Abelian A]
    {X Y : C} (e : X ≅ Y) {K L : CochainComplex (C ⥤ A) ℕ} (f : K ⟶ L)
    (h : QuasiIso ((((CategoryTheory.evaluation C A).obj X).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((((CategoryTheory.evaluation C A).obj Y).mapHomologicalComplex (.up ℕ)).map f) := by
  let i := NatIso.mapHomologicalComplex ((CategoryTheory.evaluation C A).mapIso e) (.up ℕ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app L)
    (i.hom.naturality f).symm)).mp h

variable {C : Type 1} [Category.{0} C] {R : CommRingCat.{0}}
    (G : (Spec R).Etale ⥤ C) [PreservesLimitsOfShape WalkingCospan G]
    (B : Type 1) [CommRing B]

private theorem fibre_colimits (V : C) :
    HasExactColimitsOfShape (StructuredArrow V G)ᵒᵖ (ModuleCat.{1} B) := by
  apply vertical_exact
  intro U W a b
  let t : W.right ⟶ Scheme.Etale.mk (𝟙 (Spec R)) :=
    MorphismProperty.Over.homMk W.right.hom (Category.comp_id _)
  have ht : a.right ≫ t = b.right ≫ t := by
    apply MorphismProperty.Over.Hom.ext
    exact a.right.w.trans b.right.w.symm
  exact ⟨StructuredArrow.mk (W.hom ≫ G.map t), StructuredArrow.homMk t rfl,
    StructuredArrow.hom_ext _ _ ht⟩

variable (J : GrothendieckTopology C) [G.IsContinuous (Spec R).smallEtaleTopology J]
    [G.IsCocontinuous (Spec R).smallEtaleTopology J]
    [HasSheafify J (ModuleCat.{1} B)]
    [HasSheafify (Spec R).smallEtaleTopology (ModuleCat.{1} B)]

-- Retaining the map to the thickening makes each component of the comma
-- category cofiltered. The resulting left adjoint is left exact.
private theorem restrict_injective :
    (G.sheafPushforwardContinuous (ModuleCat.{1} B)
      (Spec R).smallEtaleTopology J).PreservesInjectiveObjects := by
  let K := (Spec R).smallEtaleTopology
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ ModuleCat.{1} B) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have := fibre_colimits G B V.unop
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) (ModuleCat.{1} B) :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{1} B) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat.{1} B) K J) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf K (ModuleCat.{1} B) ⋙
      G.op.lan ⋙ presheafToSheaf J (ModuleCat.{1} B)))
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{1} B) K J)

private theorem evaluate [Module.Flat ℤ B] (T : C)
    (i : G.obj (Scheme.Etale.mk (𝟙 (Spec R))) ≅ T)
    (P : Sheaf J (ModuleCat.{1} B)) (J' : Resolutions (Sheaf J (ModuleCat.{1} B)))
    (N : ModuleCat.{0} R)
    (e : G.op ⋙ P.obj ⋙ forget₂ _ Ab.{1} ≅ (fibreQC N).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op T)).mapHomologicalComplex
      (.up ℕ)).map (((sheafToPresheaf _ _).mapHomologicalComplex _).map (J'.ι.app P))) := by
  let I : InjectiveResolution P :=
    { cocomplex := J'.I.obj P, ι := J'.ι.app P, quasiIso := J'.qi P, injective := J'.inj P }
  let U := Scheme.Etale.mk (𝟙 (Spec R))
  let K := (Spec R).smallEtaleTopology
  let F := G.sheafPushforwardContinuous (ModuleCat.{1} B) K J
  let E := sheafToPresheaf K (ModuleCat.{1} B) ⋙ (CategoryTheory.evaluation _ _).obj (op U)
  have : F.Additive := ⟨by intros; rfl⟩
  have : F.IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{1} B) K J).isRightAdjoint
  have : F.IsLeftAdjoint := (G.sheafAdjunctionCocontinuous (ModuleCat.{1} B) K J).isLeftAdjoint
  have : F.PreservesHomology := Functor.preservesHomologyOfExact _
  have : F.PreservesInjectiveObjects := restrict_injective G B J
  have : E.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  refine evaluation_iso i.symm.op _ ?_
  exact quasiIso_map_of_mapInjectiveResolution I F E
    (of_fibreQC B U (inferInstanceAs (IsAffine (Spec R))) (F.obj P) (F.mapInjectiveResolution I) N e)

end Resolution

/-- Paper: Complete III.4.3.5.1, p. 335, applying III.4.2.3.2. Restriction to the
small étale site of the ambient scheme computes the evaluation of the resolution
of a crystal. Finite generation of the sections on this thickening suffices. -/
theorem acyclic [HasSheafify (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))]
    (T : RamifiedCrisObj M X) (hT : IsAffine T.T.left)
    (P : RamifiedCrisCrystal M X)
    (h : letI := P.modStruct T
      Module.Finite Γ(T.T.left, ⊤) (P.sheaf.obj.obj (op T)))
    (J : Resolutions (Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :
    QuasiIso ((((CategoryTheory.evaluation _ _).obj (op T)).mapHomologicalComplex (.up ℕ)).map
      (((sheafToPresheaf _ _).mapHomologicalComplex _).map (J.ι.app P.sheaf))) := by
  let B := ULift.{1} (𝓞 H)
  have : Module.Flat ℤ B := by
    have : Module.IsTorsionFree ℤ B := by
      constructor
      intro r hr x y hxy
      change r • x = r • y at hxy
      rw [zsmul_eq_mul, zsmul_eq_mul] at hxy
      refine mul_left_cancel₀ ?_ hxy
      intro eq
      have q := congrArg (ULift.ringEquiv (R := 𝓞 H)) eq
      rw [map_intCast, map_zero] at q
      exact hr.ne_zero (Int.cast_eq_zero.mp q)
    infer_instance
  let Y := Spec Γ(T.T.left, ⊤)
  let G := inclusion (T := T) T.T.left.isoSpec
  have : HasSheafify Y.smallEtaleTopology (ModuleCat.{1} B) :=
    HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  have : PreservesLimitsOfShape WalkingCospan G := pullbacks _
  have : G.IsContinuous Y.smallEtaleTopology (ramifiedCrisTopology M X) := continuous _
  have : G.IsCocontinuous Y.smallEtaleTopology (ramifiedCrisTopology M X) := cocontinuous _
  obtain ⟨N, ⟨e⟩⟩ := restriction_iso T P h
  obtain ⟨i⟩ := whole_iso (T := T) T.T.left.isoSpec
  exact evaluate G B _ T i P.sheaf J N e

end CrystallineFibre
end Masullo.ADIII.LTCrystals.ChartLimit
