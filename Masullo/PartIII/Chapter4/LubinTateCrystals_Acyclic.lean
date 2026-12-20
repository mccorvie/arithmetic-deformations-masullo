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
