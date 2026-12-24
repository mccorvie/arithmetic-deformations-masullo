module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Replacement
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Nerves

/-!
# Coherent restriction to the small q-crystalline site

Resolve the restriction to all the small test diagrams simultaneously.
The resulting cochain map induces the canonical restriction to each
small nerve. BS Remark 16.16 then gives a quasi-isomorphism in the
category of diagrams.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory TauCeti
open Masullo.Foundations.ChartSite PointResolution
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard

section Tests
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

private theorem test_ext {T U : AsSmall.{1} (QTest b)} (f g : T ⟶ U)
    (h : (AsSmall.down.{0,1,1} ⋙ QTest.forget b ⋙ underAlgebras b.P).map f =
      (AsSmall.down.{0,1,1} ⋙ QTest.forget b ⋙ underAlgebras b.P).map g) : f = g := by
  apply ULift.ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (congrArg (fun u => u.hom.toRingHom) h)

end Tests

section Lowering
variable {p : Nat.Primes} [Fact p.val.Prime] (d : QBase p)

/-- The exact functor that forgets the bound and lowers the ring. -/
@[expose] def lowerChains :
    CochainComplex.Plus (ModuleCat.{1} (ULift.{1} d.ring)) ⥤
      CochainComplex (ModuleCat.{1} d.ring) ℤ :=
  CochainComplex.Plus.ι _ ⋙ (qLower d).mapHomologicalComplex (.up ℤ)

/-- Lowering after localization gives the same result. -/
def lowerChainsIso : lowerChains d ⋙ Q ≅ Plus.Q ⋙ lowerSections d.ring :=
  Functor.isoWhiskerLeft (CochainComplex.Plus.ι _) (qLower d).mapDerivedCategoryFactors.symm ≪≫
    Functor.isoWhiskerRight (Plus.QCompιIso _).symm (qLower d).mapDerivedCategory

private theorem lower_quasi {X Y : CochainComplex.Plus (ModuleCat.{1} (ULift.{1} d.ring))}
    (f : X ⟶ Y) (h : IsIso ((lowerSections d.ring).map (Plus.Q.map f))) :
    QuasiIso ((lowerChains d).map f) := by
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  have he := (lowerChainsIso d).hom.naturality f
  rw [← isIso_comp_right_iff _ ((lowerChainsIso d).hom.app Y)]
  exact he.symm ▸ IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((lowerChainsIso d).hom.app X))) h

private theorem iso_of_square {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {A B A' B' : C} {u : A ⟶ B} {v : A' ⟶ B'} (x : A ≅ A') (y : B ≅ B')
    (h : u ≫ y.hom = x.hom ≫ v) (hv : IsIso (L.map v)) : IsIso (L.map u) := by
  rw [← isIso_comp_right_iff _ (L.map y.hom), ← L.map_comp, h, L.map_comp]
  infer_instance

end Lowering

namespace PeriodLabels.System

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I : Type} [PartialOrder I] (P : System I)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b) (op (PeriodBasis.A (System.B P i)))

local instance sitesNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance sitesComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- The indexing functor used in the original restriction to small envelopes. -/
@[expose] def index (i : I) : AsSmall.{1} SimplexCategory ⥤ (QSite b (P.B i).A)ᵒᵖ :=
  AsSmall.down ⋙ SmallEnvelopes.tests b (P.B i).A (P.presentation c i) ⋙ AsSmall.up ⋙
    (opOpEquivalence (AsSmall.{1} F(i).Elements)).inverse

/-- Substitution of labels in the category of pointed tests. -/
@[expose] def indexMap {i j : I} (f : i ⟶ j) :
    P.index c i ⟶ P.index c j ⋙ (onPoints ((qPoints b).map (P.map f).op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight (smallSubstitutionNat (t := P.presentation c i)
      (s := P.presentation c j) (P.map f) (P.label f)
      (present_coord_map c (P.B i).q (P.B i).A (P.B i).φ
        (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f)))
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- The small envelopes as tests, including both simplex operators
and all substitutions in the finite diagram. -/
@[expose] def testFamily : I ⥤ AsSmall.{1} SimplexCategory ⥤ AsSmall.{1} (QTest b) where
  obj i := P.index c i ⋙ projection F(i)
  map {i _} f := Functor.whiskerRight (P.indexMap c f) (projection F(i))
  map_id i := by
    apply NatTrans.ext
    funext m
    apply test_ext
    erw [NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact NatTrans.congr_app (P.smallMap_id c i) (ULift.down m)
  map_comp f g := by
    apply NatTrans.ext
    funext m
    apply test_ext
    erw [NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    exact NatTrans.congr_app (P.smallMap_comp c f g) (ULift.down m)

/-- Restrict the big injective resolution to the simultaneous family. -/
@[expose] def restricted : I ⥤ CochainComplex.Plus (AsSmall.{1} SimplexCategory ⥤ M) :=
  P.testFamily c ⋙ evaluateOn N

local instance sitesLimAdditive :
    (lim : (AsSmall.{1} SimplexCategory ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

/-- Ordinary restriction over the full diagram of small envelopes. -/
@[expose] def restrictMap :
    P.rings ⋙ (qPoints b).rightOp ⋙ sections N ⟶
      P.restricted c ⋙ (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus where
  app i := submap F(i) N (P.index c i)
  naturality _ _ f := submap_square N ((qPoints b).map (P.map f).op) (P.indexMap c f)

private theorem replace :
    ∃ (T : I ⥤ CochainComplex.Plus (AsSmall.{1} SimplexCategory ⥤ M)) (w : P.restricted c ⟶ T),
      (∀ i, QuasiIso (w.app i).hom) ∧ (∀ i n, Injective ((T.obj i).obj.X n)) :=
  replaceFamily (P.restricted c) (fun i => evaluateOn_nonnegative N ((P.testFamily c).obj i))

/-- Simultaneous replacement of the restricted resolution. -/
def resolvedTests : I ⥤ CochainComplex.Plus (AsSmall.{1} SimplexCategory ⥤ M) :=
  (P.replace c).choose

/-- The resolution map for all the small envelopes. -/
def resolveTests : P.restricted c ⟶ P.resolvedTests c :=
  (P.replace c).choose_spec.choose

/-- Strict cochain map to a model computing the derived small limit. -/
@[expose] def toSmall :
    P.rings ⋙ (qPoints b).rightOp ⋙ sections N ⟶
      P.resolvedTests c ⋙ (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus :=
  P.restrictMap c ≫ Functor.whiskerRight (P.resolveTests c)
    (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus

/-- The comparison with the canonical restriction is through the
derived limit unit of the simultaneous replacement. -/
theorem toSmall_transfer (i : I) :
    ∃ e : Plus.Q.obj ((lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus.obj
      ((P.resolvedTests c).obj i)) ≅
        diagramSections (P.index c i ⋙ (qO b (P.B i).A).obj),
      Plus.Q.map ((P.toSmall c).app i) ≫ e.hom =
        (sectionsIso N).hom.app (op F(i)) ≫
          diagramRestriction (qO b (P.B i).A).obj (P.index c i) :=
  submap_transfer F(i) N (P.index c i) ((P.resolveTests c).app i)
    ((P.replace c).choose_spec.choose_spec.1 i) ((P.replace c).choose_spec.choose_spec.2 i)

/-- The strict diagram calculating the derived limit of the small nerves. -/
@[expose] def smallLimitChains : I ⥤ CochainComplex (ModuleCat.{1} W) ℤ :=
  P.resolvedTests c ⋙
    (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus ⋙ lowerChains b

/-- Paper: BS Remark 16.16, p. 113. The actual restriction, now a natural
transformation of diagrams of complexes over the period ring. -/
@[expose] def smallChainMap : P.rings ⋙ qLowerComplex b ⟶ P.smallLimitChains c :=
  Functor.whiskerRight (P.toSmall c) (lowerChains b)

/-- The only derived comparison input is the small-envelope theorem on each algebra. -/
theorem smallChainMap_quasiIso (i : I) : QuasiIso ((P.smallChainMap c).app i) := by
  apply lower_quasi b ((P.toSmall c).app i)
  obtain ⟨e, he⟩ := P.toSmall_transfer c i
  have hi : IsIso ((lowerSections W).map
      (diagramRestriction (qO b (P.B i).A).obj (P.index c i))) :=
    smallRes_isIso_period c (P.B i).A (P.presentation c i)
  exact iso_of_square (lowerSections W) ((sectionsIso N).app (op F(i))) e he hi

/-- The coherent small derived limit. -/
@[expose] def smallLimit : DerivedCategory (I ⥤ ModuleCat.{1} W) :=
  Q.obj (collectQ.obj (P.smallLimitChains c))

/-- Restriction is an isomorphism in the derived category of diagrams. -/
def smallLimitIso : Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ≅ P.smallLimit c :=
  @asIso _ _ _ _ _ ((collectQ_isIso_iff (P.smallChainMap c)).mpr (P.smallChainMap_quasiIso c))

end PeriodLabels.System
end Masullo.Foundations.PrismaticSite
