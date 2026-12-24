module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Realizations
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Imports

/-!
# Normalized cochains and the derived limit on diagrams

Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
The comparison of normalized cochains with the derived limit over Δ is
carried out in the abelian category of diagrams on the index poset, using
one injective replacement of the restricted resolution for all indices at
once. Restriction from the q-crystalline site to the small envelope nerves
is then a quasi-isomorphism after evaluation at each index.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.PeriodLabels.System

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology TauCeti
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial NormedField Valued
attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I : Type} [PartialOrder I] (P : System I)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b) (op (PeriodBasis.A (System.B P i)))

local instance coherentNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-! ### The small nerves as an exposed diagram -/

/-- Paper: BS Remark 16.16, p. 113. The cosimplicial small envelopes of the
simultaneous presentation, with the substitution maps between them. -/
@[expose] def exactNerves : I ⥤ CosimplicialObject (CommAlgCat.{0} W) where
  obj i := smallNerve b (P.B i).A (P.presentation c i)
  map f := P.smallMap c f
  map_id := P.smallMap_id c
  map_comp := P.smallMap_comp c

/-- The block comparison of the period nerves with the small nerves. -/
def exactBlock : P.periodNerves c ≅ P.exactNerves c :=
  NatIso.ofComponents (P.block c) (fun f => P.block_natural c f)

/-- The underlying cosimplicial modules. -/
@[expose] def nerveModules : I ⥤ CosimplicialObject (ModuleCat.{0} W) :=
  P.exactNerves c ⋙ (Functor.whiskeringRight _ _ _).obj (modules W)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The coherent realization of the
normalized small nerves. -/
@[expose] def exactRealization : DerivedCategory (I ⥤ Mw) :=
  (qRealize W).obj (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)

/-! ### The restricted resolution as a single complex of diagrams -/

/-- Spread a coefficient diagram on tests over all small envelopes at once. -/
@[expose] def spread : (AsSmall.{1} (QTest b) ⥤ M) ⥤ (Δ₁ ⥤ I ⥤ M) :=
  Functor.whiskeringRight I (AsSmall.{1} (QTest b)) M ⋙
    (Functor.whiskeringLeft Δ₁ (I ⥤ (AsSmall.{1} (QTest b))) (I ⥤ M)).obj (P.testFamily c).flip

local instance spreadAdditive : (P.spread c).Additive where
  map_add := by
    intros
    rfl

/-- The small nerve modules, raised to the universe of the site. -/
@[expose] def raisedNerves : Δ₁ ⥤ I ⥤ M := (P.spread c).obj (AsSmall.down ⋙ N)

/-- The restriction of the single resolution to all the small envelopes. -/
@[expose] def restrictedAll : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  (P.spread c).mapCochainComplexPlus.obj (model N)

section Spread

private theorem spread_quasiIso {K L : CochainComplex (AsSmall.{1} (QTest b) ⥤ M) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso φ) :
    QuasiIso (((P.spread c).mapHomologicalComplex upZ).map φ) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro n
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have h := (HomologicalComplex.quasiIso_iff_evaluation φ).mp hφ
    (((P.testFamily c).obj i).obj n)
  exact h

private def spreadSingle : (P.spread c).mapCochainComplexPlus.obj (inDegreeZero (AsSmall.down ⋙ N)) ≅
    inDegreeZero (P.raisedNerves c) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).app
    (AsSmall.down ⋙ N))

/-- The augmentation of the restricted resolution. -/
def augmentAll : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c :=
  (P.spreadSingle c).inv ≫ (P.spread c).mapCochainComplexPlus.map (unit N)

/-- The augmentation of the spread nerves into the spread resolutions is a
quasi-isomorphism. -/
theorem augmentAll_quasiIso : QuasiIso (P.augmentAll c).hom := by
  let e := P.spreadSingle c
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  exact (quasiIso_iff_comp_left e.inv.hom _).mpr (P.spread_quasiIso c _ (unit_quasiIso N))

/-- Defining formula of `augmentAll` (additive, task 2464). -/
theorem augmentAll_hom : (P.augmentAll c).hom =
    (HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).inv.app (AsSmall.down ⋙ N) ≫
      ((P.spread c).mapHomologicalComplex upZ).map (unit N).hom := by rfl

end Spread

/-! ### One injective replacement for all indices -/

section Replacement

private theorem enoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

attribute [local instance] enoughAll

local instance limAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

local instance limTestAdditive : (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

private theorem existsReplacement : Nonempty (P.restrictedAll c).obj.InjectiveResolution := by
  have : (P.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (P.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (P.restrictedAll c).obj
  exact ⟨R⟩

/-- A single injective replacement of the restricted resolution, simultaneously
for all indices of the diagram. -/
def replacementAll : (P.restrictedAll c).obj.InjectiveResolution := (P.existsReplacement c).some

/-- The replacement as a bounded below complex. -/
def injectiveAll : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  ⟨(P.replacementAll c).cocomplex, (P.replacementAll c).boundedBelow⟩

/-- The resolving quasi-isomorphism. -/
def resolveAll : P.restrictedAll c ⟶ P.injectiveAll c :=
  ObjectProperty.homMk (P.replacementAll c).ι

/-- Limits over Δ₁ of the restricted resolution, computed index by index. -/
def limRestricted : (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
    collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))

/-- Paper: BS Remark 16.16, p. 113. Restriction from the q-crystalline site to
every small nerve, followed by the simultaneous replacement. -/
def restrictAll : collectQ.obj (P.rings ⋙ qComplex b) ⟶
    (lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj :=
  collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (P.limRestricted c).inv ≫ (lim.mapHomologicalComplex upZ).map (P.resolveAll c).hom

private theorem restrictAll_eval (i : I) :
    (((evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c) =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom)) ≫ (limEvalIso (P.injectiveAll c).obj i).inv := by
  have h₀ : (((evaluation I M).obj i).mapHomologicalComplex upZ).map (P.limRestricted c).inv =
      (limEvalIso (P.restrictedAll c).obj i).inv := by
    ext n : 1
    rfl
  have h₁ := limEvalIso_natural (P.resolveAll c).hom i
  have h₂ : (limEvalIso (P.restrictedAll c).obj i).inv ≫
      (((evaluation I M).obj i).mapHomologicalComplex upZ).map
        ((lim.mapHomologicalComplex upZ).map (P.resolveAll c).hom) =
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom) ≫ (limEvalIso (P.injectiveAll c).obj i).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  let E := ((evaluation I M).obj i).mapHomologicalComplex upZ
  dsimp only [restrictAll]
  rw [E.map_comp, E.map_comp, h₀]
  erw [h₂]
  exact (Category.assoc _ _ _).symm

private theorem restrict_quasiIso (i : I) :
    QuasiIso (((qLower b).mapHomologicalComplex upZ).map (((P.restrictMap c).app i).hom ≫
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom))) := by
  let G := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((evaluation I M).obj i)
  let w : (P.restricted c).obj i ⟶ G.mapCochainComplexPlus.obj (P.injectiveAll c) :=
    G.mapCochainComplexPlus.map (P.resolveAll c)
  have hw : QuasiIso w.hom := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    have h := (HomologicalComplex.quasiIso_iff_evaluation (P.replacementAll c).ι).mp
      (P.replacementAll c).quasiIso n
    have h' := (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    exact h'
  have hT (n : ℤ) : Injective ((G.mapCochainComplexPlus.obj (P.injectiveAll c)).obj.X n) := by
    have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
    have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
    have := whiskerEvaluation_injective (D := AsSmall.{1} SimplexCategory) (B := M) i
    exact G.injective_obj_of_injective ((P.replacementAll c).injective n)
  obtain ⟨e, he⟩ := submap_transfer F(i) N (P.index c i) w hw hT
  have hi : IsIso ((lowerSections W).map
      (diagramRestriction (qO b (P.B i).A).obj (P.index c i))) :=
    smallRes_isIso_period c (P.B i).A (P.presentation c i)
  have hq : Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w) =
      (((sectionsIso N).app (op F(i))).hom ≫
        diagramRestriction ((forgetPoint F(i)).leftOp ⋙ N) (P.index c i)) ≫ e.inv :=
    (Iso.eq_comp_inv e).mpr he
  have e₁ : (lowerSections W).map
      (Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w)) =
      ((lowerSections W).map ((sectionsIso N).app (op F(i))).hom ≫
        (lowerSections W).map (diagramRestriction ((forgetPoint F(i)).leftOp ⋙ N) (P.index c i))) ≫
          (lowerSections W).map e.inv :=
    (congrArg (lowerSections W).map hq).trans (((lowerSections W).map_comp _ _).trans
      (congrArg (· ≫ _) ((lowerSections W).map_comp _ _)))
  have hl : IsIso ((lowerSections W).map
      (Plus.Q.map (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w))) :=
    (congrArg IsIso e₁).mpr (IsIso.comp_isIso' (IsIso.comp_isIso'
      ((lowerSections W).mapIso ((sectionsIso N).app (op F(i)))).isIso_hom hi)
      ((lowerSections W).mapIso e.symm).isIso_hom)
  have hQ : IsIso (Q.map ((lowerChains b).map
      (submap F(i) N (P.index c i) ≫ lim.mapCochainComplexPlus.map w))) :=
    (NatIso.isIso_map_iff (lowerChainsIso b) _).mpr hl
  exact (isIso_Q_map_iff_quasiIso _ _).mp hQ

/-- Paper: BS Remark 16.16, p. 113. After lowering scalars, restriction to all the
small nerves is a quasi-isomorphism of complexes of diagrams. -/
theorem restrictAll_quasiIso :
    QuasiIso ((((Functor.whiskeringRight I M Mw).obj (qLower b)).mapHomologicalComplex upZ).map
      (P.restrictAll c)) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have h := P.restrict_quasiIso c i
  have key : QuasiIso (((qLower b).mapHomologicalComplex upZ).map
      ((((evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c))) := by
    rw [P.restrictAll_eval c i]
    erw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr h
  exact key

private theorem plusQ_iso {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Limits over Δ₁ of the single
replacement compute the derived limit of the raised nerve modules, hence the
alternating cochains of the diagram of nerves. -/
def derivedAll : Q.obj ((lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj) ≅
    (positive (I ⥤ M)).obj ((alternatingCofaceMapComplex (I ⥤ M)).obj
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))) := by
  haveI := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (P.injectiveAll c)
    (P.replacementAll c).injective
  haveI := plusQ_iso c (P.resolveAll c) (P.replacementAll c).quasiIso
  haveI := plusQ_iso c (P.augmentAll c) (P.augmentAll_quasiIso c)
  exact asIso (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c))) ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.resolveAll c))))).symm ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).symm ≪≫
    (genericCompare (P.raisedNerves c)).symm

/-- The terms of `injectiveAll` are injective (additive, task 2464). -/
theorem injectiveAll_injective (n : ℤ) : Injective ((P.injectiveAll c).obj.X n) :=
  (P.replacementAll c).injective n

/-- `resolveAll` is a quasi-isomorphism (additive, task 2464). -/
theorem resolveAll_quasiIso : QuasiIso (P.resolveAll c).hom := (P.replacementAll c).quasiIso

/-- Public form of the evaluation of `restrictAll` at an index (additive, task 2464). -/
theorem restrictAll_evaluation (i : I) :
    (((evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c) =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom)) ≫ (limEvalIso (P.injectiveAll c).obj i).inv :=
  P.restrictAll_eval c i

end Replacement

/-! ### Normalized and alternating cochains on the diagram -/

section Normalized
open Hab.PeriodNormalization

variable {R : Type} [CommRing R] (Y : CosimplicialObject (ModuleCat.{0} R))

/-- The joint kernels as a subcomplex of all cochains. -/
@[expose] def normalizedInclusion :
    normalizedComplex Y ⟶ (alternatingCofaceMapComplex _).obj Y :=
  CochainComplex.ofHom (fun n => inclusion Y n) (fun n => by
    have h : (normalizedComplex Y).d n (n+1) = normalizedD Y n :=
      CochainComplex.of_d _ (normalizedD Y) n
    rw [h, alternating_d]
    rfl)

private theorem jointKernel_eq (n : ℕ) : jointKernel Y n = cosimplicialNormSubmodule Y n := by
  cases n <;> rfl

private def normalizedIsoNorm : normalizedComplex Y ≅ normComplex Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofEq (jointKernel Y n) (cosimplicialNormSubmodule Y n)
      (jointKernel_eq Y n)).toModuleIso)
    (by
      intro n m h
      obtain rfl : n + 1 = m := h
      have h₁ : (normalizedComplex Y).d n (n+1) = normalizedD Y n :=
        CochainComplex.of_d _ (normalizedD Y) n
      have h₂ : (normComplex Y).d n (n+1) = normD Y n := CochainComplex.of_d _ (normD Y) n
      rw [h₁, h₂]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The joint kernels compute the
cohomology of the alternating cochains, by the dual Dold–Kan homotopy. -/
theorem normalizedInclusion_quasiIso : QuasiIso (normalizedInclusion Y) := by
  have h : normalizedInclusion Y = (normalizedIsoNorm Y).hom ≫ NormalizedLimit.inclusion Y := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have := NormalizedLimit.inclusion_quasiIso Y
  rw [h]
  infer_instance

end Normalized

section Left
open Hab.PeriodNormalization

local instance lowerAllLimits :
    PreservesFiniteLimits ((Functor.whiskeringRight I M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩

local instance lowerAllColimits :
    PreservesFiniteColimits ((Functor.whiskeringRight I M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩

local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

/-- The alternating cochains of the raised diagram of nerves. -/
@[expose] def alternatingAll : CochainComplex (I ⥤ M) ℕ :=
  (alternatingCofaceMapComplex (I ⥤ M)).obj ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))

private def loweredAlternating : CochainComplex (I ⥤ Mw) ℕ :=
  ((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)

private theorem lowered_eval (i : I) :
    (genericReadΔ (I ⥤ M)).obj (P.raisedNerves c) ⋙ ((evaluation I M).obj i ⋙ qLower b) =
      (P.nerveModules c).obj i ⋙ U₁ := rfl

private def alternatingAt (i : I) :
    ((U₁).mapHomologicalComplex upN).obj
      ((alternatingCofaceMapComplex _).obj ((P.nerveModules c).obj i)) ≅
      (P.loweredAlternating c).asFunctor.obj i :=
  changeAltIso (U₁) ((P.nerveModules c).obj i) ≪≫
    eqToIso (congrArg (alternatingCofaceMapComplex Mw).obj (P.lowered_eval c i).symm) ≪≫
    (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).symm

private def toAlternating : P.nerveModules c ⋙ moduleNormalization W ⋙ (U₁).mapHomologicalComplex upN ⟶
    (P.loweredAlternating c).asFunctor where
  app i := ((U₁).mapHomologicalComplex upN).map (normalizedInclusion ((P.nerveModules c).obj i)) ≫
    (P.alternatingAt c i).hom
  naturality i j f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem toAlternating_quasiIso (i : I) : QuasiIso ((P.toAlternating c).app i) := by
  have h₁ := normalizedInclusion_quasiIso ((P.nerveModules c).obj i)
  have h₂ : QuasiIso (((U₁).mapHomologicalComplex upN).map
      (normalizedInclusion ((P.nerveModules c).obj i))) := inferInstance
  exact (quasiIso_iff_comp_right _ (P.alternatingAt c i).hom).mpr h₂

private def liftExtend : qLiftChains W ≅ (U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw :=
  NatIso.ofComponents (fun K => (U₁).mapExtendIso K emb)
    (fun f => (U₁).mapExtendIso_hom_naturality f emb)

private def toExtended : P.nerveModules c ⋙ moduleNormalization W ⋙ qLiftChains W ⟶
    (P.loweredAlternating c).asFunctor ⋙ (emb).extendFunctor Mw :=
  Functor.whiskerLeft (P.nerveModules c ⋙ moduleNormalization W) (liftExtend c).hom ≫
    Functor.whiskerRight (P.toAlternating c) ((emb).extendFunctor Mw)

private theorem toExtended_quasiIso (i : I) : QuasiIso ((P.toExtended c).app i) := by
  have := P.toAlternating_quasiIso c i
  have : QuasiIso (HomologicalComplex.extendMap ((P.toAlternating c).app i) emb) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ emb).mpr this
  change QuasiIso (_ ≫ HomologicalComplex.extendMap ((P.toAlternating c).app i) emb)
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized small nerves and
the alternating cochains of the whole diagram define the same object of the
derived category of diagrams. -/
def normalizedAlternating : P.exactRealization c ≅
    (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) := by
  exact @asIso _ _ _ _ (Q.map (collectQ.map (P.toExtended c)))
      ((collectQ_isIso_iff _).mpr (P.toExtended_quasiIso c)) ≪≫
    Q.mapIso (collectExtendIso (P.loweredAlternating c)).symm ≪≫
    Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm

/-- Paper: BS Remark 16.16, p. 113. The alternating cochains of the diagram
of small nerves compute the coherent q-crystalline complex of the diagram. -/
def alternatingSite : (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≅
    Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) := by
  haveI : IsIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  exact (Lw).mapDerivedCategory.mapIso (P.derivedAll c).symm ≪≫
    (Lw).mapDerivedCategoryFactors.app _ ≪≫
    (asIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)))).symm

/-- The defining property of `alternatingSite` (additive, task 2464). -/
theorem alternatingSite_hom_fac :
    (P.alternatingSite c).hom ≫ Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) =
      (Lw).mapDerivedCategory.map (P.derivedAll c).inv ≫
        ((Lw).mapDerivedCategoryFactors.app _).hom := by
  haveI : IsIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  show ((Lw).mapDerivedCategory.mapIso (P.derivedAll c).symm ≪≫
    (Lw).mapDerivedCategoryFactors.app _ ≪≫
    (asIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)))).symm).hom ≫ _ = _
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))

/-- Evaluated at an index, the comparison of normalized with alternating cochains
is the lift of the inclusion of joint kernels; on alternating cochains all the
identifications are identities (additive, task 2464). -/
theorem normalizedAlternating_eval (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map ((P.normalizedAlternating c).hom ≫
        ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
      (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw) i).hom =
    (collectQEval (P.nerveModules c ⋙ moduleNormalization W ⋙ qLiftChains W) i).hom ≫
      Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
        (((U₁).mapHomologicalComplex upN).map (normalizedInclusion ((P.nerveModules c).obj i)) ≫
          (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
          (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
            ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
  have h₀ : (P.normalizedAlternating c).hom ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom) =
      Q.map (collectQ.map (P.toExtended c)) := by
    let E := Q.mapIso (collectExtendIso (P.loweredAlternating c)).symm ≪≫
      Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm
    have e₁ : (P.normalizedAlternating c).hom ≫ E.inv = Q.map (collectQ.map (P.toExtended c)) := by
      show (@asIso _ _ _ _ (Q.map (collectQ.map (P.toExtended c)))
        ((collectQ_isIso_iff _).mpr (P.toExtended_quasiIso c)) ≪≫ E).hom ≫ E.inv = _
      rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, asIso_hom]
    simp only [E, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc] at e₁
    rw [Q.map_comp]
    exact e₁
  have h₁ := ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map (P.toExtended c))
  exact (congrArg (fun x => ((evaluation I Mw).obj i).mapDerivedCategory.map x ≫
    ((evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app _) h₀).trans h₁

end Left

/-! ### The coherent comparison -/

section Main
open Masullo.Complete.BettiLattices FiniteAffines

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. The normalized
small nerves of a simultaneous presentation compute the q-crystalline complex
of the whole diagram, in the derived category of diagrams. -/
def exactNormalizationIso :
    P.exactRealization c ≅ Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  P.normalizedAlternating c ≪≫ P.alternatingSite c

/-- The block comparison of the nerves, after normalization and realization. -/
def periodExactIso : P.periodRealization c ≅ P.exactRealization c :=
  (qRealize W).mapIso (Functor.isoWhiskerRight (P.exactBlock c)
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W))

/-- The realization of `smallNerves` is that of the exposed diagram of small nerves. -/
def smallExactIso : P.smallRealization c ≅ P.exactRealization c :=
  (P.realizationIso c).symm ≪≫ P.periodExactIso c

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
The coherent comparison of the normalized small envelope nerves with the
coherent small derived limit, in the derived category of diagrams. -/
def coherentNormalizationIso : P.smallRealization c ≅ P.smallLimit c :=
  P.smallExactIso c ≪≫ P.exactNormalizationIso c ≪≫ P.smallLimitIso c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The normalized period envelopes
compute the coherent q-crystalline complex of the diagram of rings. -/
def periodSiteIso :
    P.periodRealization c ≅ Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  P.periodExactIso c ≪≫ P.exactNormalizationIso c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The coherent comparison commutes
with the substitution maps of the diagram after evaluation at the indices. -/
theorem periodSiteIso_natural {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app (P.periodRealization c) ≫
        ((evaluation I Mw).obj j).mapDerivedCategory.map (P.periodSiteIso c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso c).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app
          (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).naturality _).symm

/-- The same comparison with the coherent small derived limit. -/
def periodLimitIso : P.periodRealization c ≅ P.smallLimit c :=
  P.periodSiteIso c ≪≫ P.smallLimitIso c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On a finite affine cover of a
smooth scheme the coherent q-crystalline diagram is a retract of the coherent
realization of the normalized period envelopes of a simultaneous presentation. -/
theorem qDiagram_periodRealization_retract (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    ∃ P : System U.intersections,
      Nonempty (Retract (qDiagram (.period c) Y U) (P.periodRealization c)) := by
  obtain ⟨P, ⟨r⟩⟩ := qDiagram_retract (.period c) Y U
  exact ⟨P, ⟨⟨r.i ≫ (P.periodSiteIso c).inv, (P.periodSiteIso c).hom ≫ r.r, by
    rw [Category.assoc, Iso.inv_hom_id_assoc, r.retract]⟩⟩⟩

/-- The same retraction onto the realization of the normalized small nerves. -/
theorem qDiagram_smallRealization_retract (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    ∃ P : System U.intersections,
      Nonempty (Retract (qDiagram (.period c) Y U) (P.smallRealization c)) := by
  obtain ⟨P, ⟨r⟩⟩ := qDiagram_periodRealization_retract c Y U
  exact ⟨P, ⟨⟨r.i ≫ (P.realizationIso c).hom, (P.realizationIso c).inv ≫ r.r, by
    rw [Category.assoc, Iso.hom_inv_id_assoc, r.retract]⟩⟩⟩

/-- Components of `exactBlock` (additive, task 2464). -/
theorem exactBlock_hom_app (i : I) : (P.exactBlock c).hom.app i = (P.block c i).hom := by rfl

/-- Defining formula of `periodExactIso` (additive, task 2464). -/
theorem periodExactIso_hom : (P.periodExactIso c).hom =
    (qRealize W).map (Functor.whiskerRight (P.exactBlock c).hom
      ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
        Hab.PeriodNormalization.moduleNormalization W)) := by rfl

/-- Defining formula of `smallExactIso` (additive, task 2464). -/
theorem smallExactIso_hom :
    (P.smallExactIso c).hom = (P.realizationIso c).inv ≫ (P.periodExactIso c).hom := by rfl

/-- Defining formula of `exactNormalizationIso` (additive, task 2464). -/
theorem exactNormalizationIso_hom : (P.exactNormalizationIso c).hom =
    (P.normalizedAlternating c).hom ≫ (P.alternatingSite c).hom := by rfl

/-- Defining formula of `coherentNormalizationIso` (additive, task 2464). -/
theorem coherentNormalizationIso_hom : (P.coherentNormalizationIso c).hom =
    (P.smallExactIso c).hom ≫ (P.exactNormalizationIso c).hom ≫ (P.smallLimitIso c).hom := by rfl

/-- Defining formula of `periodSiteIso` (additive, task 2464). -/
theorem periodSiteIso_hom : (P.periodSiteIso c).hom =
    (P.periodExactIso c).hom ≫ (P.exactNormalizationIso c).hom := by rfl

end Main

/-! ### The defining property of `derivedAll` (additive, task 2464) -/

section DerivedAll

/-- The defining property of `derivedAll`: after the comparison of alternating
cochains with the derived limit and the derived augmentation of the single
replacement, it is the derived unit of the replacement. The instances are taken
as arguments; they are propositions. -/
theorem derivedAll_hom_fac [EnoughInjectives (Δ₁ ⥤ I ⥤ M)]
    [(lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive] :
    (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ P.resolveAll c))) =
    DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c)) := by
  have := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (P.injectiveAll c)
    (P.replacementAll c).injective
  have : IsIso (DerivedCategory.Plus.Q.map (P.resolveAll c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (P.replacementAll c).quasiIso
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentAll c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (P.augmentAll_quasiIso c)
  have h : (P.derivedAll c).hom = DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c)) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.resolveAll c)))) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.augmentAll c)))) ≫
      (genericCompare (P.raisedNerves c)).inv := by
    rfl
  have k : (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.resolveAll c))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.augmentAll c))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ P.resolveAll c)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.map_comp DerivedCategory.Plus.Q,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [h]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, k, Category.comp_id]

end DerivedAll

end Masullo.Foundations.PrismaticSite.PeriodLabels.System
