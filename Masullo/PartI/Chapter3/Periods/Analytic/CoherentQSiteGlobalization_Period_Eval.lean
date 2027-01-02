module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationEval

/-!
# The coherent period comparison at one index

Complete, Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–104; BS, Remark 16.16,
pp. 112–113.

At every index of the diagram, the coherent comparison followed by restriction
to the small nerve is the local comparison: the isomorphism of the normalized
period cochains with the normalized cochains of the small nerve, followed by
the comparison of normalized cochains with the derived limit. The statement
holds for every family of small envelopes, and in particular for the period
envelopes themselves. BS Lemma 16.10(2) is not used as a quoted result.

The proof represents the derived limits by one injective replacement, and
checks that the choice-free map from the site is the map given by it.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

namespace PeriodLabels

private theorem assoc_left4 {C : Type*} [Category* C]
    {A B D E F : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) :
    (f ≫ g ≫ h) ≫ k = f ≫ g ≫ h ≫ k := by
  rw [Category.assoc, Category.assoc]

private theorem assoc_left5 {C : Type*} [Category* C]
    {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) :
    (f ≫ g ≫ h ≫ k) ≫ l = f ≫ g ≫ h ≫ k ≫ l := by
  rw [Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_left6 {C : Type*} [Category* C]
    {A B D E F G H : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) :
    (f ≫ g ≫ h ≫ k ≫ l) ≫ m = f ≫ g ≫ h ≫ k ≫ l ≫ m := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_left7 {C : Type*} [Category* C]
    {A B D E F G H K : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) (n : H ⟶ K) :
    (f ≫ g ≫ h ≫ k ≫ l ≫ m) ≫ n = f ≫ g ≫ h ≫ k ≫ l ≫ m ≫ n := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_nested6 {C : Type*} [Category* C]
    {A B D E F G H : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) :
    ((f ≫ g ≫ h) ≫ k ≫ l) ≫ m = f ≫ g ≫ h ≫ k ≫ l ≫ m := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem square_paste {C : Type*} [Category* C]
    {A B D E F G : C}
    {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ E}
    {u : A ⟶ F} {v : F ⟶ D} {w : F ⟶ G} {z : G ⟶ E}
    (h1 : f ≫ g = u ≫ v) (h2 : v ≫ h = w ≫ z) :
    f ≫ g ≫ h = u ≫ w ≫ z := by
  rw [← Category.assoc, h1, Category.assoc, h2]


namespace EnvelopedSystem

section IndexEvaluation

variable {p : Nat.Primes} [Fact p.val.Prime]
variable (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "F(" X ")" => CategoryTheory.Functor.obj (qPoints b) (op (PeriodBasis.A X))

local instance indexedNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance indexedComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

attribute [local instance] EnvelopedSystem.envPresent

local instance indexedLimAdditive : (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance indexedLimAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance indexedLowerAllLimits : PreservesFiniteLimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance indexedLowerAllColimits : PreservesFiniteColimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance indexedRaiseAdditive : (raise W).Additive := by unfold raise; infer_instance

private theorem indexedEnoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

local instance indexedEnoughAllInst : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := indexedEnoughAll c

variable (P : EnvelopedSystem c I)

local instance indexedSpreadAdditive : (P.spread c).Additive where
  map_add := by
    intros
    rfl

/-! ### One injective replacement for all indices -/

private theorem existsReplacement : Nonempty (P.restrictedAll c).obj.InjectiveResolution := by
  have : (P.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (P.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (P.restrictedAll c).obj
  exact ⟨R⟩

/-- A single injective replacement of the restricted resolution, simultaneously
for all indices of the diagram. -/
private def replacementAll : (P.restrictedAll c).obj.InjectiveResolution := (P.existsReplacement c).some

/-- The replacement as a bounded below complex. -/
private def injectiveAll : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  ⟨(P.replacementAll c).cocomplex, (P.replacementAll c).boundedBelow⟩

/-- The resolving quasi-isomorphism. -/
private def resolveAll : P.restrictedAll c ⟶ P.injectiveAll c :=
  ObjectProperty.homMk (P.replacementAll c).ι

/-- Limits over Δ₁ of the restricted resolution, computed index by index. -/
private def limRestricted : (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
    collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))

/-- Paper: BS Remark 16.16, p. 113. Restriction from the q-crystalline site to
every small nerve, followed by the simultaneous replacement. -/
private def restrictAll : collectQ.obj (P.sys.rings ⋙ qComplex b) ⟶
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

private theorem plusQ_iso {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Limits over Δ₁ of the single
replacement compute the derived limit of the raised nerve modules, hence the
alternating cochains of the diagram of nerves. -/
private def derivedAll : Q.obj ((lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj) ≅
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

/-- The terms of `injectiveAll` are injective. -/
private theorem injectiveAll_injective (n : ℤ) : Injective ((P.injectiveAll c).obj.X n) :=
  (P.replacementAll c).injective n

/-- `resolveAll` is a quasi-isomorphism. -/
private theorem resolveAll_quasiIso : QuasiIso (P.resolveAll c).hom := (P.replacementAll c).quasiIso

/-- Public form of the evaluation of `restrictAll` at an index. -/
private theorem restrictAll_evaluation (i : I) :
    (((evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c) =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom)) ≫ (limEvalIso (P.injectiveAll c).obj i).inv :=
  P.restrictAll_eval c i

/-- The defining property of `derivedAll`: after the comparison of alternating
cochains with the derived limit and the derived augmentation of the single
replacement, it is the derived unit of the replacement. The instances are taken
as arguments; they are propositions. -/
private theorem derivedAll_hom_fac :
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

private theorem siteToAlternating_fac :
    P.siteToAlternating c =
      Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) ≫
        ((Lw).mapDerivedCategoryFactors.app _).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom := by
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let J := P.injectiveAll c
  let rAll := P.resolveAll c
  let raw := collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (P.limRestricted c).inv
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentAll c)) :=
    plusQ_iso c (P.augmentAll c) (P.augmentAll_quasiIso c)
  have : IsIso (DerivedCategory.Plus.Q.map rAll) := plusQ_iso c rAll (P.resolveAll_quasiIso c)
  have hres : raw ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom = P.restrictAll c :=
    Category.assoc _ _ _
  have hfac : DerivedCategory.Q.map raw ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
      DerivedCategory.Q.map (P.restrictAll c) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
    have hnat1 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) =
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) :=
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map rAll)
    have hnat2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map rAll)) := by
      have hn := congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality rAll)
      rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at hn
      exact hn
    have hnat3 : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hnat2.symm
    rw [hnat3, ← Category.assoc ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app _),
      ← hnat1, ← Category.assoc (DerivedCategory.Q.map raw),
      ← Category.assoc (DerivedCategory.Q.map raw),
      ← DerivedCategory.Q.map_comp, hres]
    simp only [Category.assoc]
    rfl
  have hmid :
      DerivedCategory.Q.map raw ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          (DerivedCategory.Plus.ι.mapIso
            (limAll.rightDerivedFunctorPlus.mapIso
              (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).inv ≫
          (genericCompare (P.raisedNerves c)).inv =
        DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom := by
    let eAug := DerivedCategory.Plus.ι.mapIso
      (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))
    let eRes := DerivedCategory.Plus.ι.mapIso
      (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))
    have h1 := congrArg (· ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv) hfac
    have hL :
        DerivedCategory.Q.map raw ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
            eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
          (DerivedCategory.Q.map raw ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c))) ≫
            eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    have hcomp : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ rAll))) =
        eAug.hom ≫ eRes.hom := by
      dsimp only [eAug, eRes]
      simp only [Functor.mapIso_hom, asIso_hom, Functor.map_comp]
    have hcancel :
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
            eRes.inv ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
          (P.derivedAll c).hom := by
      have hd := P.derivedAll_hom_fac c
      rw [hcomp] at hd
      rw [← hd]
      have ha :
          ((P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫ eAug.hom ≫ eRes.hom) ≫
              eRes.inv ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ (eRes.hom ≫ eRes.inv) ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))))
      have ha' :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ (eRes.hom ≫ eRes.inv) ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
        congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          ((congrArg (· ≫ _) eRes.hom_inv_id).trans (Category.id_comp _))))
      have hb :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c)).inv :=
        congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) eAug.hom_inv_id).trans (Category.id_comp _))))
      have hc :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom :=
        (congrArg (_ ≫ ·) (Iso.hom_inv_id (genericCompare (P.raisedNerves c)))).trans
          (Category.comp_id _)
      exact ha.trans (ha'.trans (hb.trans hc))
    have hR :
        (DerivedCategory.Q.map (P.restrictAll c) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
            eRes.inv) ≫
          eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
        DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom := by
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (_ ≫ ·) ?_
      have h0 : ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫ eRes.inv) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫ eRes.inv :=
        Category.id_comp _
      exact (congrArg (· ≫ _) h0).trans ((Category.assoc _ _ _).trans hcancel)
    exact hL.trans (h1.trans hR)
  have hs : P.siteToAlternating c =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map
          (DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom) :=
    (P.siteToAlternating_eq c).trans
      (congrArg (((Lw).mapDerivedCategoryFactors.app _).inv ≫ (Lw).mapDerivedCategory.map ·) hmid)
  have hnat : ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map (DerivedCategory.Q.map (P.restrictAll c)) =
      DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) ≫
        ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv :=
    ((Lw).mapDerivedCategoryFactors.inv.naturality (P.restrictAll c)).symm
  rw [hs, (Lw).mapDerivedCategory.map_comp, ← Category.assoc, hnat, Category.assoc]

private theorem alternatingSite_hom_fac :
    (P.alternatingSite c).hom ≫ Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) =
      (Lw).mapDerivedCategory.map (P.derivedAll c).inv ≫
        ((Lw).mapDerivedCategoryFactors.app _).hom := by
  let e := (Lw).mapDerivedCategoryFactors.app
    ((lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj)
  let d := (Lw).mapDerivedCategory.mapIso (P.derivedAll c)
  let g := Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))
  have h : (P.alternatingSite c).hom ≫ g ≫ e.inv ≫ d.hom = 𝟙 _ :=
    (congrArg (_ ≫ ·) ((P.siteToAlternating_fac c).symm.trans
      (P.alternatingSite_inv c).symm)).trans (P.alternatingSite c).hom_inv_id
  have h' : ((P.alternatingSite c).hom ≫ g) ≫ (e.symm ≪≫ d).hom = 𝟙 _ :=
    (Category.assoc _ _ _).trans h
  exact ((Iso.eq_comp_inv (e.symm ≪≫ d)).mpr h').trans (Category.id_comp _)

/-- Evaluation and scalar lowering commute on derived categories. -/
private def evalLowerIso (i : I) :
    (Lw).mapDerivedCategory ⋙ ((evaluation I Mw).obj i).mapDerivedCategory ≅
      ((evaluation I M).obj i).mapDerivedCategory ⋙ (qLower b).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (Lw) ((evaluation I Mw).obj i) ≪≫
    (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).symm

private theorem evalLowerIso_hom_app_Q (i : I) (X : CochainComplex (I ⥤ M) ℤ) :
    (evalLowerIso c i).hom.app (Q.obj X) =
      ((evaluation I Mw).obj i).mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app X) ≫
        ((evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
  have h1 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (Lw) ((evaluation I Mw).obj i) X
  have h2 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj ((evaluation I M).obj i) (qLower b) X
  have hcomp1 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl ((Lw) ⋙ (evaluation I Mw).obj i)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((Lw) ⋙ (evaluation I Mw).obj i)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  have hcomp2 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (((evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl (((evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  rw [hcomp1] at h1
  erw [Category.id_comp] at h1
  rw [hcomp2] at h2
  erw [Category.id_comp] at h2
  have hinv : (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) =
      (((evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
    have h := congrArg (fun f =>
      ((Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X)) ≫ f) h2
    have hl : (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) ≫
        (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).hom.app (Q.obj X) = 𝟙 _ :=
      Iso.inv_hom_id_app _ _
    rw [hl] at h
    have h' := congrArg (fun f =>
      f ≫ (((evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X)) h
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h'
    rw [(qLower b).mapDerivedCategory.map_id] at h'
    erw [Category.comp_id] at h'
    exact h'.symm
  change (Functor.mapDerivedCategoryCompIso (Lw) ((evaluation I Mw).obj i)).hom.app (Q.obj X) ≫
      (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) = _
  rw [h1, hinv]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]

local instance indexedIndexCompZero (i : I) :
    ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.sys.B i).A))) ⋙
      (Functor.whiskeringLeft _ _ M).obj (P.index c i)).PreservesZeroMorphisms :=
  ⟨fun _ _ => by ext; rfl⟩

local instance indexedSpreadZero : (P.spread c).PreservesZeroMorphisms :=
  ⟨fun _ _ => by ext; rfl⟩

private theorem singleMapInv_f_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (X : C) :
    ((HomologicalComplex.singleMapHomologicalComplex F upZ 0).inv.app X).f 0 = 𝟙 _ := by
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
  exact F.map_id X

/-- The transported augmentation in `genericCompare_derived_eval` equals the one in
`submap_transfer_unit`. -/
private theorem aug_eval_eq (i : I) :
    (ObjectProperty.isoMk _
        (X := (((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
            ((evaluation I M).obj i)).mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c))))
        (Y := inDegreeZero (P.raisedNerves c ⋙ (evaluation I M).obj i))
        ((HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
          ((evaluation I M).obj i)) upZ 0).app (P.raisedNerves c))).inv ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((evaluation I M).obj i)).mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c) =
    (ObjectProperty.isoMk _
        (X := (((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.sys.B i).A))) ⋙
          (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.obj
            (inDegreeZero (AsSmall.down ⋙ N))))
        (Y := inDegreeZero (P.index c i ⋙ (forgetPoint ((qPoints b).obj (op (P.sys.B i).A))).leftOp ⋙ N))
        ((HomologicalComplex.singleMapHomologicalComplex
          ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.sys.B i).A))) ⋙
            (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).app (AsSmall.down ⋙ N))).inv ≫
      ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.sys.B i).A))) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.map (unit N) ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((evaluation I M).obj i)).mapCochainComplexPlus.map (P.resolveAll c) := by
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((evaluation I M).obj i)
  let F := (qPoints b).obj (op (P.sys.B i).A)
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  have haug := P.augmentAll_hom c
  change ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app (P.raisedNerves c)).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)).f 0 =
    ((HomologicalComplex.singleMapHomologicalComplex
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app (AsSmall.down ⋙ N)).f 0 ≫
      ((((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapHomologicalComplex upZ).map (unit N).hom).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map (P.resolveAll c).hom).f 0
  have h1 : ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app
      (P.raisedNerves c)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero W_eval (P.raisedNerves c)
  have h2 : ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).inv.app
      (AsSmall.down ⋙ N)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero (P.spread c) (AsSmall.down ⋙ N)
  have h3 : ((HomologicalComplex.singleMapHomologicalComplex
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app
      (AsSmall.down ⋙ N)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i))
      (AsSmall.down ⋙ N)
  have haug0 : (P.augmentAll c).hom.f 0 =
      (P.spread c).map ((unit N).hom.f 0) := by
    have h0 := congrArg (fun g => g.f 0) haug
    exact h0.trans ((congrArg (· ≫ _) h2).trans (Category.id_comp _))
  have hL :
      ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app
          (P.raisedNerves c)).f 0 ≫
        ((W_eval.mapHomologicalComplex upZ).map
          ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)).f 0 =
      W_eval.map ((P.spread c).map ((unit N).hom.f 0)) ≫
        W_eval.map ((P.resolveAll c).hom.f 0) :=
    (congrArg (· ≫ _) h1).trans ((Category.id_comp _).trans
      ((congrArg W_eval.map (congrArg (· ≫ _) haug0)).trans (W_eval.map_comp _ _)))
  have hR :
      ((HomologicalComplex.singleMapHomologicalComplex
        ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
          (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app
        (AsSmall.down ⋙ N)).f 0 ≫
      ((((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapHomologicalComplex upZ).map
        (unit N).hom).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map (P.resolveAll c).hom).f 0 =
      W_eval.map ((P.spread c).map ((unit N).hom.f 0)) ≫
        W_eval.map ((P.resolveAll c).hom.f 0) :=
    (congrArg (· ≫ _) h3).trans (Category.id_comp _)
  exact hL.trans hR.symm

/-- Evaluation of `P.alternatingSite c` at an index `i : I`. -/
private theorem eval_alternatingSite (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.alternatingSite c).hom ≫
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
        smallRes b (P.sys.B i).A (P.sys.presentation c i) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) := by
  have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
  let E_Mw := (evaluation I Mw).obj i
  let E_M := (evaluation I M).obj i
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj E_M
  let F := (qPoints b).obj (op (P.sys.B i).A)
  let K := P.injectiveAll c
  let Ki := W_eval.mapCochainComplexPlus.obj K
  let w : (P.restricted c).obj i ⟶ Ki := W_eval.mapCochainComplexPlus.map (P.resolveAll c)
  have hw : QuasiIso w.hom := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    have h := (HomologicalComplex.quasiIso_iff_evaluation (P.resolveAll c).hom).mp
      (P.resolveAll_quasiIso c) n
    exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
  let aug_i : inDegreeZero (P.raisedNerves c ⋙ E_M) ⟶ Ki :=
    (ObjectProperty.isoMk _
        (X := W_eval.mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c)))
        (Y := inDegreeZero (P.raisedNerves c ⋙ E_M))
        ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).app (P.raisedNerves c))).inv ≫
      W_eval.mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c)
  have haug_qi : QuasiIso aug_i.hom := by
    have h1 : QuasiIso (P.augmentAll c ≫ P.resolveAll c).hom := by
      have := P.augmentAll_quasiIso c
      have := P.resolveAll_quasiIso c
      change QuasiIso ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)
      infer_instance
    have h2 : QuasiIso (W_eval.mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c)).hom := by
      rw [HomologicalComplex.quasiIso_iff_evaluation]
      intro n
      have h := (HomologicalComplex.quasiIso_iff_evaluation _).mp h1 n
      exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    let iso0 : W_eval.mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c)) ≅
        inDegreeZero (P.raisedNerves c ⋙ E_M) :=
      ObjectProperty.isoMk _
        ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).app (P.raisedNerves c))
    have h3 : IsIso iso0.inv.hom :=
      inferInstanceAs (IsIso ((CochainComplex.Plus.ι (Δ₁ ⥤ M)).map iso0.inv))
    exact (quasiIso_iff_comp_left iso0.inv.hom _).mpr h2
  have : IsIso (DerivedCategory.Plus.Q.map aug_i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ haug_qi
  let cancelIso : (qLower b).mapDerivedCategory.obj
      (DerivedCategory.Plus.ι.obj ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (P.raisedNerves c ⋙ E_M))))) ⟶
      (qLower b).mapDerivedCategory.obj
      (DerivedCategory.Plus.ι.obj ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj Ki))) :=
    (qLower b).mapDerivedCategory.map
      (DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map aug_i)))
  have : IsIso cancelIso := inferInstance
  apply (cancel_mono cancelIso).mp
  have hhd : (P.derivedAll c).inv ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app K) =
      (genericCompare (P.raisedNerves c)).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ P.resolveAll c))) := by
    rw [← P.derivedAll_hom_fac c, Iso.inv_hom_id_assoc]
  have hgen := genericCompare_derived_eval i (P.injectiveAll_injective c)
    (P.augmentAll c ≫ P.resolveAll c) (P.derivedAll c).inv hhd
  have hsub0 := submap_transfer_unit F N (P.index c i) w hw
  have hsub :
      Plus.Q.map (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki =
        (sectionsIso N).hom.app (op F) ≫
          diagramRestriction ((forgetPoint F).leftOp ⋙ N) (P.index c i) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map (Plus.Q.map aug_i) :=
    hsub0.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map
        (congrArg Plus.Q.map (aug_eval_eq c P i).symm))))
  have hsub_low : (qLower b).mapDerivedCategory.map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
            (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
          DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) ≫
        smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso := by
    have h1 := congrArg (fun f => (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map f)) hsub
    have hL : (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        (Plus.Q.map (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
              (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      congrArg (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map_comp _ _)
    have hR : (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((sectionsIso N).hom.app (op F) ≫
          diagramRestriction ((forgetPoint F).leftOp ⋙ N) (P.index c i) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map (Plus.Q.map aug_i))) =
        (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso :=
      (congrArg (qLower b).mapDerivedCategory.map
        ((DerivedCategory.Plus.ι.map_comp _ _).trans
          (congrArg (_ ≫ ·) (DerivedCategory.Plus.ι.map_comp _ _)))).trans
        (((qLower b).mapDerivedCategory.map_comp _ _).trans
          (congrArg (_ ≫ ·) ((qLower b).mapDerivedCategory.map_comp _ _)))
    exact hL.symm.trans (h1.trans hR)
  have hrestrict_chain :
      (E_M.mapHomologicalComplex upZ).map (P.restrictAll c) ≫ (limEvalIso K.obj i).hom =
        (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w).hom :=
    (congrArg (· ≫ (limEvalIso K.obj i).hom) (P.restrictAll_evaluation c i)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id (limEvalIso K.obj i))).trans (Category.comp_id _)))
  have hsite_step :
      (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
        smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso =
      E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    have hqL : (qLowerComplexIso b).hom.app (P.sys.rings.obj i) =
        (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.sys.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            ((DerivedCategory.Plus.QCompιIso M).inv.app
              ((PointResolution.sections N).obj ((qPoints b).rightOp.obj (P.sys.rings.obj i))) ≫
            DerivedCategory.Plus.ι.map
              ((sectionsIso N).hom.app ((qPoints b).rightOp.obj (P.sys.rings.obj i)))) :=
      (qLowerComplexIso_hom_app b (P.sys.rings.obj i)).trans
        (congrArg (_ ≫ ·) (qComplexIso_hom_app b (P.sys.rings.obj i)))
    have hQcomp : (DerivedCategory.Plus.QCompιIso M).inv.app
        ((PointResolution.sections N).obj ((qPoints b).rightOp.obj (P.sys.rings.obj i))) = 𝟙 _ := rfl
    have hqL' : (qLowerComplexIso b).hom.app (P.sys.rings.obj i) =
        (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.sys.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) :=
      hqL.trans (congrArg (_ ≫ ·) (congrArg (qLower b).mapDerivedCategory.map
        ((congrArg (· ≫ _) hQcomp).trans (Category.id_comp _))))
    have hLHS :
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso =
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.sys.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
                (submap F N (P.index c i) ≫
                  (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) hqL').trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsub_low.symm)))
    have hnatE : E_Mw.mapDerivedCategory.map
          (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) =
      (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
        Q.map (((qLower b).mapHomologicalComplex upZ).map
          ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) :=
      E_Mw.mapDerivedCategoryFactors_hom_naturality
        (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))
    have hnatL : Q.map (((qLower b).mapHomologicalComplex upZ).map
          ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) =
      (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.sys.rings.obj i)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) :=
      (qLower b).mapDerivedCategoryFactors.inv.naturality
        ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))
    have hcomp_low :
        (qLower b).mapDerivedCategory.map
            (Q.map ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          (qLower b).mapDerivedCategory.map
            (Q.map (limEvalIso K.obj i).hom ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
              (submap F N (P.index c i) ≫
                (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
            DerivedCategory.Plus.ι.map
              ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      ((qLower b).mapDerivedCategory.map_comp _ _).symm.trans
        (congrArg (qLower b).mapDerivedCategory.map
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) ((Q.map_comp _ _).symm.trans (congrArg Q.map hrestrict_chain)))))
    have hRHS :
        E_Mw.mapDerivedCategory.map
            (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          E_Mw.mapDerivedCategoryFactors.hom.app
            (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app
            ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
          (qLower b).mapDerivedCategory.map
            (Q.map (limEvalIso K.obj i).hom ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.sys.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
                (submap F N (P.index c i) ≫
                  (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnatE).trans
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hnatL).trans
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcomp_low)))))))
    exact hLHS.trans hRHS.symm
  have hL0 :
      (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i)) ≫ cancelIso =
      E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
        smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso :=
    assoc_left5 _ _ _ _ _
  have hfac := (congrArg E_Mw.mapDerivedCategory.map (P.alternatingSite_hom_fac c)).trans
    (E_Mw.mapDerivedCategory.map_comp _ _)
  have hL1 :
      E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i) ≫ cancelIso =
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
          E_Mw.mapDerivedCategory.map
            (((Lw).mapDerivedCategoryFactors.app ((lim.mapHomologicalComplex upZ).obj K.obj)).hom)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
    (congrArg (_ ≫ ·) hsite_step).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((E_Mw.mapDerivedCategory.map_comp _ _).symm.trans hfac)))
  have heval_nat := (evalLowerIso c i).hom.naturality (P.derivedAll c).inv
  dsimp only [Functor.comp_map] at heval_nat
  have hQapp := evalLowerIso_hom_app_Q c i ((lim.mapHomologicalComplex upZ).obj K.obj)
  have hstep1 :
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
          E_Mw.mapDerivedCategory.map
            (((Lw).mapDerivedCategoryFactors.app ((lim.mapHomologicalComplex upZ).obj K.obj)).hom)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (evalLowerIso c i).hom.app (Q.obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    rw [hQapp]
    dsimp only [E_M, E_Mw]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hstep2 :
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (evalLowerIso c i).hom.app (Q.obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    dsimp only [E_M, E_Mw]
    rw [← Category.assoc, heval_nat, Category.assoc]
    rfl
  have hstep3 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        ((qLower b).mapDerivedCategory.map
          ((genericChangePos E_M (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ E_M)).hom) ≫ cancelIso) := by
    congr 1
    exact (((qLower b).mapDerivedCategory.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((qLower b).mapDerivedCategory.map_comp _ _))).symm.trans
      ((congrArg (qLower b).mapDerivedCategory.map (hgen.trans (assoc_left4 _ _ _ _).symm)).trans
        ((qLower b).mapDerivedCategory.map_comp _ _))
  have hstep4 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        ((qLower b).mapDerivedCategory.map
          ((genericChangePos E_M (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ E_M)).hom) ≫ cancelIso) =
      ((evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos E_M (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ E_M)).hom)) ≫ cancelIso :=
    (Category.assoc _ _ _).symm
  exact hL0.trans (hL1.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4))))

/-- Chain-level identification between any normalized-to-alternating comparison satisfying the
`normalizedAlternating_eval` formula and `genericPassAlt`. -/
private theorem eval_normalized_to_alt (i : I)
    (α : P.exactRealization c ≅ (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)))
    (hnorm :
      ((evaluation I Mw).obj i).mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb)) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map α.hom ≫
        (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom) =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map
          (NormalizedLimit.inclusion (levelModules (smallNerve b (P.sys.B i).A (P.sys.presentation c i)))) ≫
        (genericPassAlt W (levelModules (smallNerve b (P.sys.B i).A (P.sys.presentation c i)))).hom := by
  let E_Mw := (evaluation I Mw).obj i
  let E_M := (evaluation I M).obj i
  let K₀ := P.alternatingAll c
  let X := levelModules (smallNerve b (P.sys.B i).A (P.sys.presentation c i))
  let ψ₁_iso :
      (E_Mw.mapHomologicalComplex upZ).obj (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≅
        ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extend emb :=
    (E_Mw.mapHomologicalComplex upZ).mapIso
      ((Lw).mapExtendIso K₀ emb ≪≫ collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀))
  let ψ₂_iso :
      ((qLower b).mapHomologicalComplex upZ).obj ((E_M.mapHomologicalComplex upZ).obj (K₀.extend emb)) ≅
        ((qLower b).mapHomologicalComplex upZ).obj
          (((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extend emb) :=
    ((qLower b).mapHomologicalComplex upZ).mapIso
      (E_M.mapExtendIso K₀ emb ≪≫
        ((emb).extendFunctor M).mapIso (changeAltRead E_M (P.raisedNerves c)))
  have hQ := evalLowerIso_hom_app_Q c i (K₀.extend emb)
  have hLHS1 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj K₀) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos E_M K₀).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom) =
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≫
        Q.map ψ₂_iso.hom ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ := by
    change (evalLowerIso c i).hom.app (Q.obj (K₀.extend emb)) ≫ _ = _
    rw [hQ]
    dsimp only [genericChangePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, positive,
      Functor.comp_map, ψ₂_iso]
    simp only [Category.assoc]
    rw [← (qLower b).mapDerivedCategory.map_comp, ← Category.assoc (E_M.mapDerivedCategoryFactors.inv.app _),
      Iso.inv_hom_id_app, Category.id_comp]
    erw [← Q.map_comp]
    congr 1; congr 1
    exact ((qLower b).mapDerivedCategoryFactors.inv.naturality _).symm
  have hnatE :
      E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≫
        Q.map ψ₁_iso.hom :=
    E_Mw.mapDerivedCategoryFactors_hom_naturality _
  have hnorm' :
      E_Mw.mapDerivedCategory.map α.hom ≫
        E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv) := by
    have hnorm_split :
        E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) ≫
          (collectQEval ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor ⋙
            (emb).extendFunctor Mw) i).hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
              (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
              (changeAltIso (E_M ⋙ qLower b)
                ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
      have hm1 : E_Mw.mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app (K₀.extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) =
        E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) := by
        erw [E_Mw.mapDerivedCategory.map_comp, E_Mw.mapDerivedCategory.map_comp]
        rfl
      erw [hm1] at hnorm
      simpa only [Category.assoc] using hnorm
    have hstep :
        (E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb))) ≫
          Q.map ψ₁_iso.hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
              (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
              (changeAltIso (E_M ⋙ qLower b)
                ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
      simp only [Category.assoc]
      rw [← hnatE]
      exact hnorm_split
    have hfin := congrArg (· ≫ Q.map ψ₁_iso.inv) hstep
    simp only [Category.assoc, ← Q.map_comp, Iso.hom_inv_id, Q.map_id] at hfin
    erw [Category.comp_id] at hfin
    exact hfin.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _).symm))
  have hRHS :
      (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map (NormalizedLimit.inclusion X) ≫
        (genericPassAlt W X).hom =
      Q.map (((U₁).mapExtendIso _ emb).hom ≫
          HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
            (NormalizedLimit.inclusion X)) emb ≫
          ((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
          ((qLower b).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ := by
    rw [qLiftChainsIso_hom_app, genericPassAlt_eq]
    dsimp only [liftComplex, genericChangePos, positive, Functor.comp_map, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv]
    have hU : (U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
        (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
        (U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb) =
      Q.map (((U₁).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) := by
      rw [← Category.assoc]
      erw [← (U₁).mapDerivedCategoryFactors.inv.naturality]
      rw [Category.assoc]
      erw [Iso.inv_hom_id_app, Category.comp_id]
      rfl
    have hL : (qLower b).mapDerivedCategoryFactors.inv.app _ ≫
        (qLower b).mapDerivedCategory.map (Q.map
          (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) =
      Q.map (((qLower b).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ :=
      ((qLower b).mapDerivedCategoryFactors.inv.naturality _).symm
    have hU_ext :
        ((U₁).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb) ≫
          ((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom =
        ((U₁).mapExtendIso (normComplex X) emb).hom ≫
          HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion X)) emb :=
      (U₁).mapExtendIso_hom_naturality (NormalizedLimit.inclusion X) emb
    calc
      (U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
          (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
          ((U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb) ≫
            Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom)) ≫
          (Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
            (qLower b).mapDerivedCategoryFactors.inv.app _) ≫
          (qLower b).mapDerivedCategory.map (Q.map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb))
        = ((U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
            (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
            (U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb)) ≫
          Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
          Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
          ((qLower b).mapDerivedCategoryFactors.inv.app _ ≫
            (qLower b).mapDerivedCategory.map (Q.map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb))) := by
            simp only [Category.assoc]
      _ = Q.map (((U₁).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
          Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
          Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
          Q.map (((qLower b).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app _ := by
            rw [hU, hL]
      _ = Q.map (((U₁).mapExtendIso (normComplex X) emb).hom ≫
            HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
              (NormalizedLimit.inclusion X)) emb ≫
            ((qLower b).mapExtendIso
              (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
            ((qLower b).mapHomologicalComplex upZ).map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app _ := by
            have hq :
                Q.map (((U₁).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
                  Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
                  Q.map (((qLower b).mapExtendIso
                    (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
                  Q.map (((qLower b).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) =
                Q.map (((U₁).mapExtendIso (normComplex X) emb).hom ≫
                  HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
                    (NormalizedLimit.inclusion X)) emb ≫
                  ((qLower b).mapExtendIso
                    (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
                  ((qLower b).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) := by
              erw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
              congr 1
              rw [← Category.assoc, ← Category.assoc, hU_ext]
            simpa only [Category.assoc] using
              congrArg (· ≫ (qLower b).mapDerivedCategoryFactors.inv.app _) hq
  have hchain :
      ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv) ≫ ψ₂_iso.hom =
      ((U₁).mapExtendIso _ emb).hom ≫
        HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
          (NormalizedLimit.inclusion X)) emb ≫
        ((qLower b).mapExtendIso
          (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
        ((qLower b).mapHomologicalComplex upZ).map
          (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb) := by
    apply (Iso.eq_comp_inv ψ₂_iso).mp
    apply HomologicalComplex.hom_ext
    rintro (n | n)
    · let isoR := ((E_M ⋙ qLower b).mapIso (K₀.extendXIso emb (i := n) rfl))
      apply (cancel_mono isoR.hom).mp
      have hψ₁ : ψ₁_iso.hom.f n ≫
          (((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extendXIso emb (i := n) rfl).hom =
        isoR.hom := by
        have hdef : ψ₁_iso.hom =
            (E_Mw.mapHomologicalComplex upZ).map ((Lw).mapExtendIso K₀ emb).hom ≫
              (E_Mw.mapHomologicalComplex upZ).map
                (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom :=
          (E_Mw.mapHomologicalComplex upZ).map_comp _ _
        rw [hdef, HomologicalComplex.comp_f]
        erw [Category.assoc,
          E_Mw.mapExtendIso_hom_f_comp_extendXIso (((Lw).mapHomologicalComplex upN).obj K₀) emb (i := n) rfl,
          ← E_Mw.map_comp, (Lw).mapExtendIso_hom_f_comp_extendXIso K₀ emb (i := n) rfl]
        rfl
      have hψ₁_inv : ψ₁_iso.inv.f n ≫ isoR.hom =
          (((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extendXIso emb (i := n) rfl).hom := by
        rw [← hψ₁]
        erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp]
      have hψ₂ : ψ₂_iso.hom.f n ≫
          (qLower b).map ((((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extendXIso emb (i := n) rfl).hom) =
        isoR.hom := by
        have hdef : ψ₂_iso.hom =
            ((qLower b).mapHomologicalComplex upZ).map (E_M.mapExtendIso K₀ emb).hom ≫
              ((qLower b).mapHomologicalComplex upZ).map
                (HomologicalComplex.extendMap (changeAltRead E_M (P.raisedNerves c)).hom emb) :=
          ((qLower b).mapHomologicalComplex upZ).map_comp _ _
        rw [hdef, HomologicalComplex.comp_f]
        erw [Category.assoc, ← (qLower b).map_comp,
          HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl]
        have hch : (changeAltRead E_M (P.raisedNerves c)).hom.f n = 𝟙 _ :=
          genericChangeAlt_hom_f E_M ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c)) n
        erw [hch, Category.comp_id]
        erw [← (qLower b).map_comp, E_M.mapExtendIso_hom_f_comp_extendXIso K₀ emb (i := n) rfl]
        rfl
      have hψ₂_inv : ψ₂_iso.inv.f n ≫ isoR.hom =
          (qLower b).map ((((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extendXIso emb (i := n) rfl).hom) := by
        rw [← hψ₂]
        erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp]
      have hLHS_n :
          ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
              (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
                (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
                (changeAltIso (E_M ⋙ qLower b)
                  ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv).f n ≫ isoR.hom =
          (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) ≫
            (U₁).map ((NormalizedLimit.inclusion X).f n) := by
        erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
          hψ₁_inv, HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl,
          ← Category.assoc, (U₁).mapExtendIso_hom_f_comp_extendXIso _ emb (i := n) rfl]
        congr 1
      have hRHS_n :
          (((U₁).mapExtendIso _ emb).hom ≫
            HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
              (NormalizedLimit.inclusion X)) emb ≫
            ((qLower b).mapExtendIso
              (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
            ((qLower b).mapHomologicalComplex upZ).map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb) ≫ ψ₂_iso.inv).f n ≫ isoR.hom =
          (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) ≫
            (U₁).map ((NormalizedLimit.inclusion X).f n) := by
        erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          HomologicalComplex.comp_f, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hψ₂_inv, ← (qLower b).map_comp, HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl]
        have hgc : (genericChangeAlt (raise W) X).hom.f n = 𝟙 _ := genericChangeAlt_hom_f (raise W) X n
        erw [hgc, Category.comp_id]
        have hqL : (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv.f n) ≫
            (qLower b).map ((((raise W).mapHomologicalComplex upN).obj
              ((alternatingCofaceMapComplex _).obj X)).extendXIso emb (i := n) rfl).hom =
          ((((U₁).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)).extendXIso
            emb (i := n) rfl).hom := by
          have h := (qLower b).mapExtendIso_hom_f_comp_extendXIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X))
            emb (i := n) rfl
          rw [← h]
          erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
            HomologicalComplex.id_f, Category.id_comp]
          rfl
        have hstepA :
            ((HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
                (NormalizedLimit.inclusion X)) emb).f n) ≫
              ((((U₁).mapHomologicalComplex upN).obj
                ((alternatingCofaceMapComplex _).obj X)).extendXIso emb (i := n) rfl).hom =
            ((((U₁).mapHomologicalComplex upN).obj (normComplex X)).extendXIso emb (i := n) rfl).hom ≫
              (U₁).map ((NormalizedLimit.inclusion X).f n) :=
          HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl
        have hstepB :
            ((U₁).mapExtendIso (normComplex X) emb).hom.f n ≫
              ((((U₁).mapHomologicalComplex upN).obj (normComplex X)).extendXIso emb (i := n) rfl).hom =
            (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) :=
          (U₁).mapExtendIso_hom_f_comp_extendXIso (normComplex X) emb (i := n) rfl
        exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hqL)).trans
          ((congrArg (_ ≫ ·) hstepA).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hstepB)))
      exact hLHS_n.trans hRHS_n.symm
    · exact ((U₁).map_isZero ((normComplex X).isZero_extend_X emb (.negSucc n)
        (fun k => by simp only [ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  have hL_fin := congrArg (· ≫ Q.map ψ₂_iso.hom ≫ (qLower b).mapDerivedCategoryFactors.inv.app _) hnorm'
  simp only [Category.assoc] at hL_fin
  have hstep1 := congrArg (E_Mw.mapDerivedCategory.map α.hom ≫ ·) hLHS1
  have hstep2 :
      ((collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv)) ≫
        Q.map ψ₂_iso.hom ≫ (qLower b).mapDerivedCategoryFactors.inv.app _ =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map (NormalizedLimit.inclusion X) ≫
        (genericPassAlt W X).hom := by
    rw [hRHS, Category.assoc]
    congr 1
    erw [← Category.assoc (Q.map _), ← Q.map_comp, hchain]
    rfl
  exact hstep1.trans (hL_fin.trans hstep2)

private theorem eval_qRealize_natural
    {F G : I ⥤ CochainComplex (ModuleCat.{0} W) ℕ} (η : F ⟶ G) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map
        (Q.map (collectQ.map (Functor.whiskerRight η (qLiftChains W)))) ≫
      (collectQEval (G ⋙ qLiftChains W) i).hom ≫
      (qLiftChainsIso W).hom.app (G.obj i) =
    (collectQEval (F ⋙ qLiftChains W) i).hom ≫
      (qLiftChainsIso W).hom.app (F.obj i) ≫
      (liftComplex W).map (η.app i) := by
  have h1 := ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map (Functor.whiskerRight η (qLiftChains W)))
  have h2 := (qLiftChainsIso W).hom.naturality (η.app i)
  exact square_paste h1 h2

private theorem liftComplex_map_norm {X Y : SimplexCategory ⥤ CommAlgCat.{0} W} (f : X ⟶ Y) :
    (liftComplex W).map
        (((Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} W) (ModuleCat.{0} W)).obj
          (modules W) ⋙ Hab.PeriodNormalization.moduleNormalization W).map f) =
      liftNormalizedMap f :=
  rfl

/-- Evaluation of `P.periodExactRealizationIso c` at `i : I` recovers
`liftNormalizedMap (periodNerveIso ...).hom`. -/
private theorem eval_periodExactRealizationIso (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) =
      (collectQEval (P.sys.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.sys.normalized c).obj i) ≫
        liftNormalizedMap (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom := by
  have h := eval_qRealize_natural c (P.normalizedExactIso c).hom i
  have hmap : (liftComplex W).map ((P.normalizedExactIso c).hom.app i) =
      liftNormalizedMap (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom :=
    liftComplex_map_norm c (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom
  exact h.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hmap))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16,
p. 113. At every index, the coherent comparison followed by restriction to the
small nerve is the comparison of the period block with its small envelope on
normalized cochains, followed by the comparison with the derived limit. -/
theorem canonicalPeriodSiteIso_eval_restrict (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
        smallRes b (P.sys.B i).A (P.sys.presentation c i) =
      (collectQEval (P.sys.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.sys.normalized c).obj i) ≫
        liftNormalizedMap (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom ≫
        (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom := by
  let E_Mw := (evaluation I Mw).obj i
  let α := P.normalizedAlternating c
  have hsplit : (qLower b).mapDerivedCategory.map
        ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
          (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
          (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
      (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom) ≫
        (qLower b).mapDerivedCategory.map
          (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom := by
    rw [← Functor.map_comp, Category.assoc]
  have hmid :
      E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
          (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom := by
    have h1 := congrArg (· ≫ (qLower b).mapDerivedCategory.map
      (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom)
      (eval_normalized_to_alt c P i α (P.normalizedAlternating_eval c i))
    have hL : E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
        (E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom)) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom := by
      rw [hsplit]
      exact (assoc_left4 _ _ _ _).symm
    have hR : ((collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
              qLiftChains W) i).hom ≫
            (qLiftChainsIso W).hom.app
              ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
            (liftComplex W).map
              (NormalizedLimit.inclusion (levelModules (smallNerve b (P.sys.B i).A (P.sys.presentation c i)))) ≫
            (genericPassAlt W (levelModules (smallNerve b (P.sys.B i).A (P.sys.presentation c i)))).hom) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
          (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom := by
      refine (assoc_left5 _ _ _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (normalizationLimit_hom_eq (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).symm)
    exact hL.trans (h1.trans hR)
  have hstep1 :
      E_Mw.mapDerivedCategory.map ((P.periodExactRealizationIso c).hom ≫ α.hom ≫ (P.alternatingSite c).hom) ≫
          (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i) =
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        E_Mw.mapDerivedCategory.map α.hom ≫
        (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i)) := by
    rw [E_Mw.mapDerivedCategory.map_comp, E_Mw.mapDerivedCategory.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  have hstep2 :
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        E_Mw.mapDerivedCategory.map α.hom ≫
        (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.sys.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.sys.rings.obj i) ≫
          smallRes b (P.sys.B i).A (P.sys.presentation c i)) =
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom :=
    congrArg (E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫ ·)
      ((congrArg (E_Mw.mapDerivedCategory.map α.hom ≫ ·) (eval_alternatingSite c P i)).trans hmid)
  have hstep3 :
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom =
      (collectQEval (P.sys.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.sys.normalized c).obj i) ≫
        liftNormalizedMap (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom ≫
        (normalizationLimit (smallNerve b (P.sys.B i).A (P.sys.presentation c i))).hom :=
    (assoc_left4 _ _ _ _).symm.trans
      ((congrArg (· ≫ _) (eval_periodExactRealizationIso c P i)).trans (assoc_left4 _ _ _ _))
  exact (congrArg (fun u => E_Mw.mapDerivedCategory.map u ≫ _)
    (P.canonicalPeriodSiteIso_hom c)).trans (hstep1.trans (hstep2.trans hstep3))

end IndexEvaluation

end EnvelopedSystem

section PeriodEvaluation

variable {p : Nat.Primes} [Fact p.val.Prime]
variable (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "F(" X ")" => CategoryTheory.Functor.obj (qPoints b) (op (PeriodBasis.A X))

local instance periodIndexedNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance periodIndexedComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16,
p. 113. The unconditional comparison at one index, restricted to the nerve of
the period envelopes, is the local comparison of normalized cochains with the
derived limit. -/
theorem System.canonicalPeriodSiteIso_unconditional_eval_restrict (P : System I) (i : I) :
    letI := periodEnvelopes c (P.B i).q (P.B i).A (P.B i).φ
    ((evaluation I Mw).obj i).mapDerivedCategory.map
          (P.canonicalPeriodSiteIso_unconditional c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ) =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        liftNormalizedMap (periodNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (normalizationLimit (smallNerve b (P.B i).A
          (present c (P.B i).q (P.B i).A (P.B i).φ))).hom :=
  (congrArg (fun u => ((evaluation I Mw).obj i).mapDerivedCategory.map (Iso.hom u) ≫ _)
    (P.canonicalPeriodSiteIso_unconditional_eq_of_envelopes c (P.periodEnveloped c).env)).trans
    ((P.periodEnveloped c).canonicalPeriodSiteIso_eval_restrict c i)

end PeriodEvaluation

end PeriodLabels
end Masullo.Foundations.PrismaticSite
