module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodLabelsIdempotent
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The period envelopes and the chosen small envelopes give the same comparison

Complete, Theorems I.3.5.3.2 and I.3.5.3.3, pp. 103–105; BS, Remark 16.16,
pp. 112–113.

The comparison built on the period blocks is equal to the comparison built
earlier on a chosen family of small envelopes. Both are values of one
construction at two families of envelopes, and that construction does not
depend on the family. The statements in this file mention the chosen family,
so they use BS Lemma 16.10(2) as a quoted result; the construction in
`CoherentQSiteGlobalization_Period` does not.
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

private theorem compared_algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

section Nerve

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)

local instance compareNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance compareComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- For the chosen small envelopes, the comparison of nerves is the earlier
block comparison: both carry every toric variable to its chosen lift. -/
theorem periodNerveIso_chosen {R : Type} [CommRing R] [Algebra S R] {l : ℕ}
    {V : ToricPresentation l R} (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (letI := chosenSmallEnvelopes c (present c q A φ); periodNerveIso c q A φ) = blockNerveIso c q A φ := by
  let s := chosenSmallEnvelopes c (present c q A φ)
  apply Iso.ext
  apply NatTrans.ext
  funext m
  have h : (periodEnvelopeIso c q A φ (s.env m)).hom.hom = (blockIso c q A φ m).hom.hom := by
    apply periodChartTest_hom_ext c ((cech q).obj m) A φ
    intro z
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
    exact (periodEnvelopeIso_hom_apply c q A φ _ i j).trans (blockIso_hom_apply c q A φ m i j).symm
  rw [periodNerveIso_hom_app, blockNerveIso_hom_app]
  apply compared_algebra_ext
  exact (periodNerveIsoAt_hom c q A φ m).trans
    ((congrArg (fun u => u.map.right.hom.toRingHom) h).trans (blockAlgebraIso_hom c q A φ m).symm)

end Nerve

namespace PeriodLabels

section Compare

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]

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
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)

local instance comparedNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance comparedComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local instance comparedLimAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance comparedLowerAllLimits : PreservesFiniteLimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance comparedLowerAllColimits : PreservesFiniteColimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem comparedEnoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

local instance comparedEnoughAllInst : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := comparedEnoughAll c

/-- A labelled system with the chosen small envelopes. -/
@[expose, reducible] def System.chosenEnveloped (P : System I) : EnvelopedSystem c I where
  sys := P
  env i := chosenSmallEnvelopes c (P.presentation c i)

private theorem blockNerves_chosen (P : System I) :
    ((P.chosenEnveloped c).blockNervesIso c).hom = (P.blockNervesIso c).hom := by
  apply NatTrans.ext
  funext i
  exact congrArg Iso.hom (periodNerveIso_chosen c (P.B i).q (P.B i).A (P.B i).φ)

private theorem exactRealization_chosen (P : System I) :
    ((P.chosenEnveloped c).periodExactRealizationIso c).hom =
      (P.periodExactRealizationIso c).hom :=
  congrArg (fun u => (qRealize W).map (Functor.whiskerRight u
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W))) (blockNerves_chosen c P)

private theorem toAlternating_chosen (P : System I) :
    (P.chosenEnveloped c).toAlternating c = P.toAlternatingExposed c := by
  apply NatTrans.ext
  funext i
  apply HomologicalComplex.hom_ext
  intro n
  exact ((P.chosenEnveloped c).toAlternating_app_f c i n).trans
    (P.toAlternatingExposed_app_f c i n).symm

private theorem toExtended_chosen (P : System I) :
    (P.chosenEnveloped c).toExtended c = P.toExtendedExposed c := by
  apply NatTrans.ext
  funext i
  exact ((P.chosenEnveloped c).toExtended_app c i).trans
    ((congrArg (fun u => _ ≫ HomologicalComplex.extendMap (NatTrans.app u i) emb)
      (toAlternating_chosen c P)).trans (P.toExtendedExposed_app c i).symm)

private theorem normalizedAlternating_chosen (P : System I) :
    ((P.chosenEnveloped c).normalizedAlternating c).hom =
      (P.normalizedAlternatingExposed c).hom :=
  ((P.chosenEnveloped c).normalizedAlternating_hom c).trans
    ((congrArg (fun u => DerivedCategory.Q.map (collectQ.map u) ≫ _) (toExtended_chosen c P)).trans
      (P.normalizedAlternatingExposed_hom c).symm)

private theorem augmentAll_chosen (P : System I) :
    (P.chosenEnveloped c).augmentAll c = P.augmentAll c := by
  apply ObjectProperty.hom_ext
  exact ((P.chosenEnveloped c).augmentAll_hom c).trans (P.augmentAll_hom c).symm

private def siteMapVia (P : System I) (g : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c)
    (hg : IsIso (DerivedCategory.Plus.Q.map g)) :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
    (Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map
          (collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
            (HomologicalComplex.Hom.isoOfComponents
              (fun n => NatIso.ofComponents
                (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
                (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom
                  ((P.restrictedAll c).obj.X n) f))
              (fun n m _ => NatTrans.ext (funext fun i =>
                (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))).inv) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
            (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map g) hg))).inv ≫
        (genericCompare (P.raisedNerves c)).inv)

private theorem siteMapVia_congr (P : System I)
    (g g' : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c)
    (hg : IsIso (DerivedCategory.Plus.Q.map g)) (hg' : IsIso (DerivedCategory.Plus.Q.map g'))
    (h : g = g') : siteMapVia c P g hg = siteMapVia c P g' hg' := by
  subst h
  rfl

private theorem alternatingSite_chosen (P : System I) :
    (P.chosenEnveloped c).alternatingSite c = P.alternatingSiteExposed c := by
  apply Iso.ext_inv
  refine ((P.chosenEnveloped c).alternatingSite_inv c).trans
    (((P.chosenEnveloped c).siteToAlternating_eq c).trans
      (Eq.trans ?_ (P.alternatingSiteExposed_inv c).symm))
  exact siteMapVia_congr c P _ _
    (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      ((P.chosenEnveloped c).augmentAll_quasiIso c))
    (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (P.augmentAll_quasiIso c))
    (augmentAll_chosen c P)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, and BS Remark 16.16, p. 113.
The comparison through the period envelopes, written with the chosen small
envelopes: the block comparison, the inclusion of normalized in alternating
cochains, and the choice-free comparison with the site. This formula refers
only to the parts of the earlier construction, and not to its result. -/
theorem System.canonicalPeriodSiteIso_unconditional_chosen_hom (P : System I) :
    (P.canonicalPeriodSiteIso_unconditional c).hom =
      (P.periodExactRealizationIso c).hom ≫ (P.normalizedAlternatingExposed c).hom ≫
        (P.alternatingSiteExposed c).hom := by
  refine (congrArg Iso.hom (P.canonicalPeriodSiteIso_unconditional_eq_of_envelopes c
    (fun i => chosenSmallEnvelopes c (P.presentation c i)))).trans
      (((P.chosenEnveloped c).canonicalPeriodSiteIso_hom c).trans ?_)
  exact congr (congrArg (· ≫ ·) (exactRealization_chosen c P))
    (congr (congrArg (· ≫ ·) (normalizedAlternating_chosen c P))
      (congrArg Iso.hom (alternatingSite_chosen c P)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, and BS Remark 16.16, p. 113.
The comparison through the period envelopes is equal to the canonical
comparison through the chosen small envelopes. -/
theorem System.canonicalPeriodSiteIso_unconditional_eq (P : System I) :
    P.canonicalPeriodSiteIso_unconditional c = P.canonicalPeriodSiteIso c :=
  Iso.ext ((P.canonicalPeriodSiteIso_unconditional_chosen_hom c).trans
    (P.canonicalPeriodSiteIso_hom c).symm)

/-! ### The comparison built from a chosen injective replacement -/

private theorem compared_periodExactIso (P : System I) :
    P.periodExactRealizationIso c = P.periodExactIso c := by
  have hblk : (P.blockNervesIso c).hom = (P.exactBlock c).hom := by
    apply NatTrans.ext
    funext i
    exact ((P.exactBlock_hom_app c i).trans (congrArg Iso.hom (P.block_eq c i))).symm
  apply Iso.ext
  exact (congrArg (fun u => (qRealize W).map (Functor.whiskerRight u
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W))) hblk).trans (P.periodExactIso_hom c).symm

private theorem compared_unconditional_hom (P : System I) :
    (P.periodSiteIso_unconditional c).hom =
      (P.periodExactIso c).hom ≫ (P.normalizedAlternatingExposed c).hom ≫
        (P.alternatingSite c).hom :=
  (congrArg Iso.hom (P.periodSiteIso_unconditional_eq_canonical c)).trans
    ((P.canonicalPeriodSiteIso_unconditional_chosen_hom c).trans
      (congr (congrArg (· ≫ ·) (congrArg Iso.hom (compared_periodExactIso c P)))
        (congrArg (_ ≫ Iso.hom ·) (P.alternatingSiteExposed_eq_alternatingSite c))))

private theorem compared_periodSiteIso_hom (P : System I) :
    (P.periodSiteIso c).hom =
      (P.periodExactIso c).hom ≫ (P.normalizedAlternating c).hom ≫ (P.alternatingSite c).hom :=
  (P.periodSiteIso_hom c).trans (congrArg (_ ≫ ·) (P.exactNormalizationIso_hom c))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison through the
period envelopes is equal to `periodSiteIso` exactly when the two comparisons
of normalized with alternating cochains agree. All other parts of the two
constructions agree. -/
theorem System.periodSiteIso_unconditional_eq_iff (P : System I) :
    P.periodSiteIso_unconditional c = P.periodSiteIso c ↔
      P.normalizedAlternatingExposed c = P.normalizedAlternating c := by
  have hnew := compared_unconditional_hom c P
  have hold := compared_periodSiteIso_hom c P
  constructor
  · intro h
    apply Iso.ext
    apply (cancel_mono (P.alternatingSite c).hom).mp
    apply (cancel_epi (P.periodExactIso c).hom).mp
    exact hnew.symm.trans ((congrArg Iso.hom h).trans hold)
  · intro h
    apply Iso.ext
    exact hnew.trans ((congrArg (fun u => _ ≫ Iso.hom u ≫ _) h).trans hold.symm)

private theorem normalizedAlternating_eval_eq (P : System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.normalizedAlternatingExposed c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.normalizedAlternating c).hom := by
  let e := (Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb) ≪≫
    DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb ≪≫
      collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)))
  let F := ((evaluation I Mw).obj i).mapDerivedCategory
  have h : F.map ((P.normalizedAlternatingExposed c).hom ≫ e.hom) =
      F.map ((P.normalizedAlternating c).hom ≫ e.hom) :=
    (cancel_mono (collectQEval ((((Lw).mapHomologicalComplex upN).obj
      (P.alternatingAll c)).asFunctor ⋙ (emb).extendFunctor Mw) i).hom).mp
      ((P.normalizedAlternatingExposed_eval c i).trans (P.normalizedAlternating_eval c i).symm)
  exact (cancel_mono (F.map e.hom)).mp ((F.map_comp _ _).symm.trans (h.trans (F.map_comp _ _)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. At every index, the comparison
through the period envelopes and `periodSiteIso` have the same evaluation. -/
theorem System.periodSiteIso_unconditional_eval_eq (P : System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso_unconditional c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso c).hom := by
  let F := ((evaluation I Mw).obj i).mapDerivedCategory
  have h (u : P.exactRealization c ⟶ _) :
      F.map ((P.periodExactIso c).hom ≫ u ≫ (P.alternatingSite c).hom) =
        F.map (P.periodExactIso c).hom ≫ F.map u ≫ F.map (P.alternatingSite c).hom :=
    (F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _))
  exact (congrArg F.map (compared_unconditional_hom c P)).trans ((h _).trans
    ((congrArg (fun v => _ ≫ v ≫ _) (normalizedAlternating_eval_eq c P i)).trans
      ((h _).symm.trans (congrArg F.map (compared_periodSiteIso_hom c P)).symm)))

/-! ### Strict morphisms of labelled systems -/

/-- The label map underlying a strict morphism of labelled systems. -/
@[expose] def SystemHom.toLabelMap {P Q : System I} (φ : SystemHom P Q) : LabelMap P Q where
  map := φ.map
  naturality := φ.naturality
  label := φ.label
  label_naturality := φ.label_naturality
  value := φ.value

/-- Paper: Complete Theorems I.3.5.3.2 and I.3.5.3.3, pp. 103–105, and BS
Remark 16.16, p. 113. The comparison through the period envelopes is natural
for every strict morphism of labelled systems, in the derived category of
diagrams. -/
theorem SystemHom.canonicalPeriodSiteIso_unconditional_natural {P Q : System I}
    (φ : SystemHom P Q) :
    φ.periodRealizationMap c ≫ (Q.canonicalPeriodSiteIso_unconditional c).hom =
      (P.canonicalPeriodSiteIso_unconditional c).hom ≫ φ.qDiagramMap c :=
  φ.toLabelMap.canonicalPeriodSiteIso_unconditional_natural c

end Compare

end PeriodLabels
end Masullo.Foundations.PrismaticSite
