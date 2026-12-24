module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Reindex
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Objectwise

/-!
# Refinement naturality of the coherent period diagram comparison

Paper: Complete Theorem I.3.5.3.2 (c3–c4), pp. 103–104.

The objectwise comparison `periodCover_iso_rlim_periodDiagramCoherent` of finite descent with
period coefficients with the unbounded derived limit of the coherent period diagram is natural
in refinements of covers (`periodCover_iso_rlim_periodDiagramCoherent_natural`): along a
refinement `r : Refinement V U f.hom` it intertwines `periodCoverPull c f r` with the
contravariance `coverDerivedLimitPull (Ainf c) r.reindex` of the derived limit followed by the
canonical pullback `resolvedPeriodDiagramPull c f r` of coherent period diagrams induced by
`resolvedPull`.

Each step of the comparison is natural for the reindexing along any monotone map of finite
posets: the bounded-below homotopy limit (`homotopyLimitRoosIso_pull`), the three coefficient
changes (`CoherentPeriodChangeRoosLimit_Reindex`) and the comparison of the Roos derived limit
with the unbounded derived limit (`coverDerivedLimitRoosIso_pull`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits DerivedCategory


attribute [local instance] HasDerivedCategory.standard

section CoverBridgePull

variable {I J : Type} [PartialOrder I] [Finite I] [PartialOrder J] [Finite J] (R : Type)
  [CommRing R] (w : J ⥤ I)

local notation "M" => (ModuleCat R : Type 2)

/-- Limits of shape `I` in large modules, pinned to avoid a stuck universe problem. -/
local instance (priority := high) roosNaturalLimShapeI : HasLimitsOfShape I M :=
  ModuleCat.hasLimitsOfShape.{0, 0, 1, 0} (R := R) (J := I)

/-- Limits of shape `J` in large modules, pinned to avoid a stuck universe problem. -/
local instance (priority := high) roosNaturalLimShapeJ : HasLimitsOfShape J M :=
  ModuleCat.hasLimitsOfShape.{0, 0, 1, 0} (R := R) (J := J)

/-- The inverse of `mapDerivedCategoryFactorsh` for the reindexing on a complex, through
`quotientCompQhIso`. -/
private theorem reindexFactorsh_inv_app_quotient (K : CochainComplex (I ⥤ M) ℤ) :
    (DerivedCategory.quotientCompQhIso (J ⥤ M)).inv.app
        ((((Functor.whiskeringLeft J I M).obj w).mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K) =
      ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategoryFactors.inv.app K ≫
        ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso (I ⥤ M)).inv.app K) := by
  have h1 : (((Functor.whiskeringLeft J I M).obj w).mapHomotopyCategoryFactors (.up ℤ)).inv.app K =
    𝟙 _ := rfl
  rw [← cancel_mono (((Functor.whiskeringLeft J I M).obj w).mapDerivedCategoryFactorsh.hom.app _),
    Category.assoc, Iso.inv_hom_id_app]
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, h1]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app_assoc]

private theorem coverPull_head (K : CochainComplex (I ⥤ M) ℤ) :
    DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory (coverRestrict w) (.up ℤ)).app
        ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)) ≫
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
        (Iso.refl ((Functor.whiskeringLeft J I M).obj w ⋙ (lim : (J ⥤ M) ⥤ M))) (.up ℤ)).inv.app
          ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)) ≫
      DerivedCategory.Qh.map (((lim : (J ⥤ M) ⥤ M).mapHomotopyCategoryFactors (.up ℤ)).hom.app
        ((((Functor.whiskeringLeft J I M).obj w).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (DerivedCategory.quotientCompQhIso M).hom.app
        (((lim : (J ⥤ M) ⥤ M).mapHomologicalComplex (.up ℤ)).obj
          ((((Functor.whiskeringLeft J I M).obj w).mapHomologicalComplex (.up ℤ)).obj K)) =
    DerivedCategory.Qh.map (((lim : (I ⥤ M) ⥤ M).mapHomotopyCategoryFactors (.up ℤ)).hom.app K) ≫
      (DerivedCategory.quotientCompQhIso M).hom.app
        (((lim : (I ⥤ M) ⥤ M).mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map (limPreComplex (A := R) w K) := by
  have n := (DerivedCategory.quotientCompQhIso M).hom.naturality (limPreComplex (A := R) w K)
  dsimp only [Functor.comp_map] at n
  rw [← n]
  simp only [← Functor.map_comp_assoc]
  congr 2

private theorem coverDerivedLimitRoosIso_unit_cont (L : CochainComplex (J ⥤ M) ℤ)
    {Z : DerivedCategory M}
    (h : (roosDerivedLimit.{1} (A := R) J).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (J ⥤ M) (.up ℤ)).obj L)) ⟶ Z) :
    ((((lim : (J ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso (J ⥤ M) (.up ℤ))).app
          ((HomotopyCategory.quotient (J ⥤ M) (.up ℤ)).obj L) ≫
      (coverDerivedLimitRoosIso J R).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (J ⥤ M) (.up ℤ)).obj L)) ≫ h =
    DerivedCategory.Qh.map (((lim : (J ⥤ M) ⥤ M).mapHomotopyCategoryFactors (.up ℤ)).hom.app L) ≫
      (DerivedCategory.quotientCompQhIso M).hom.app
        (((lim : (J ⥤ M) ⥤ M).mapHomologicalComplex (.up ℤ)).obj L) ≫
      (roosDerivedLimitUnitQ.{1} (A := R) J).app L ≫
      (roosDerivedLimit.{1} (A := R) J).map
        ((DerivedCategory.quotientCompQhIso (J ⥤ M)).inv.app L) ≫ h := by
  erw [← Category.assoc, coverDerivedLimitRoosIso_unit J R L]
  simp only [Category.assoc]

/-- Paper: Complete I.3.5.3.2, pp. 103–104 (refinement naturality of the derived limit). The
comparison `coverDerivedLimitRoosIso` of the unbounded derived limit with the Roos derived limit
intertwines the contravariance `coverDerivedLimitPull` with `roosDerivedLimitPull`. -/
theorem coverDerivedLimitRoosIso_pull (X : DerivedCategory (I ⥤ M)) :
    (coverDerivedLimitPull R w).app X ≫
        (coverDerivedLimitRoosIso J R).hom.app
          (((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory.obj X) =
      (coverDerivedLimitRoosIso I R).hom.app X ≫ (roosDerivedLimitPull.{1} (A := R) w).app X := by
  let τ₁ : coverDerivedLimit I R ⟶
      ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory ⋙
        roosDerivedLimit.{1} (A := R) J :=
    coverDerivedLimitPull R w ≫ Functor.whiskerLeft _ (coverDerivedLimitRoosIso J R).hom
  let τ₂ : coverDerivedLimit I R ⟶
      ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory ⋙
        roosDerivedLimit.{1} (A := R) J :=
    (coverDerivedLimitRoosIso I R).hom ≫ roosDerivedLimitPull.{1} (A := R) w
  have h : τ₁ = τ₂ := by
    refine Functor.rightDerived_ext
      (((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
      ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh)).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
      (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)) _ τ₁ τ₂ ?_
    ext Y
    obtain ⟨K⟩ := Y
    have hf := congr_app (coverDerivedLimitPull_fac R w)
      ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)
    simp only [NatTrans.comp_app] at hf
    show _ ≫ (_ ≫ (coverDerivedLimitRoosIso J R).hom.app _) =
      _ ≫ ((coverDerivedLimitRoosIso I R).hom.app _ ≫ (roosDerivedLimitPull.{1} (A := R) w).app _)
    erw [reassoc_of% hf]
    erw [← Category.assoc, coverDerivedLimitRoosIso_unit I R K]
    have n := (roosDerivedLimitPull.{1} (A := R) w).naturality
      ((DerivedCategory.quotientCompQhIso (I ⥤ M)).inv.app K)
    dsimp only [Functor.comp_map] at n
    simp only [Category.assoc]
    erw [n, reassoc_of% roosDerivedLimitPull_unit w K]
    simp only [coverPullUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc]
    have m := (coverDerivedLimitRoosIso J R).hom.naturality
      (((Functor.whiskeringLeft J I M).obj w).mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K))
    erw [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app, Category.comp_id]
    erw [m]
    erw [coverDerivedLimitRoosIso_unit_cont R
      ((((Functor.whiskeringLeft J I M).obj w).mapHomologicalComplex (.up ℤ)).obj K)]
    erw [reassoc_of% coverPull_head R w K]
    rw [← Functor.map_comp, reindexFactorsh_inv_app_quotient, Functor.map_comp]
  have hX := congr_app h X
  simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app] at hX
  exact hX

/-- Transport of `coverDerivedLimitRoosIso_pull` along equalities of diagrams: the inverse
comparisons intertwine `roosDerivedLimitPull` followed by a map `B` with `coverDerivedLimitPull`
followed by `B` conjugated by the equalities. -/
private theorem coverDerivedLimitRoosIso_inv_pull {Z P : DerivedCategory (I ⥤ M)}
    {Z' P' : DerivedCategory (J ⥤ M)}
    (B : ((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory.obj Z ⟶ Z')
    (eZ : P = Z) (eZ' : P' = Z') :
    (roosDerivedLimitPull.{1} (A := R) w).app Z ≫ (roosDerivedLimit.{1} (A := R) J).map B ≫
        eqToHom (congrArg (roosDerivedLimit.{1} (A := R) J).obj eZ'.symm) ≫
        (coverDerivedLimitRoosIso J R).inv.app P' =
      eqToHom (congrArg (roosDerivedLimit.{1} (A := R) I).obj eZ.symm) ≫
        (coverDerivedLimitRoosIso I R).inv.app P ≫ (coverDerivedLimitPull R w).app P ≫
        (coverDerivedLimit J R).map
          (((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory.map (eqToHom eZ) ≫ B ≫
            eqToHom eZ'.symm) := by
  subst eZ eZ'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  have h := coverDerivedLimitRoosIso_pull R w P
  have h' : (coverDerivedLimitRoosIso I R).inv.app P ≫ (coverDerivedLimitPull R w).app P =
      (roosDerivedLimitPull.{1} (A := R) w).app P ≫
        (coverDerivedLimitRoosIso J R).inv.app
          (((Functor.whiskeringLeft J I M).obj w).mapDerivedCategory.obj P) := by
    rw [← cancel_mono ((coverDerivedLimitRoosIso J R).hom.app _), Category.assoc, Category.assoc,
      Iso.inv_hom_id_app]
    erw [Category.comp_id, h, Iso.inv_hom_id_app_assoc]
  rw [(coverDerivedLimitRoosIso J R).inv.naturality B, reassoc_of% h']

end CoverBridgePull

section HabiroPull

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.BettiLattices Masullo.Complete.CrystallineSite

variable {I J : Type} [PartialOrder I] [Finite I] [PartialOrder J] [Finite J] (u : J ⥤ I)

local notation "ModH" => (ModuleCat Habiro : Type 1)

private theorem restrictUnit (K : CochainComplex.Plus (I ⥤ ModH)) :
    (lim : (I ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app K ≫
        (PairedSite.derivedRestriction (CoverDiagram.restrict u)).app
          (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (ObjectProperty.homMk (limPreComplex (A := Habiro) u K.obj)) ≫
        (lim : (J ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app (((Functor.whiskeringLeft J I ModH).obj u).mapCochainComplexPlus.obj K) ≫
        (lim : (J ⥤ ModH) ⥤ _).rightDerivedFunctorPlus.map
          ((PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u)).inv.app K) := by
  rw [PairedSite.derivedRestriction_unit]
  rfl

private theorem exactPlus_inv_tail {K : CochainComplex.Plus (I ⥤ ModH)}
    {L : CochainComplex.Plus (J ⥤ ModH)} (a : ((Functor.whiskeringLeft J I ModH).obj u).mapCochainComplexPlus.obj K ⟶ L) :
    (exactPlusCompιIso ((Functor.whiskeringLeft J I ModH).obj u) (PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u)) (PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u))).inv.app
        (DerivedCategory.Plus.Q.obj K) ≫
      DerivedCategory.Plus.ι.map ((PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u)).hom.app K ≫
        DerivedCategory.Plus.Q.map a) ≫
      (DerivedCategory.Plus.QCompιIso (J ⥤ ModH)).hom.app L =
    ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategory.map ((DerivedCategory.Plus.QCompιIso (I ⥤ ModH)).hom.app K) ≫
      ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategoryFactors.hom.app K.obj ≫ DerivedCategory.Q.map a.hom := by
  rw [← cancel_epi ((exactPlusCompιIso ((Functor.whiskeringLeft J I ModH).obj u) (PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u))
    (PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u))).hom.app (DerivedCategory.Plus.Q.obj K)),
    Iso.hom_inv_id_app_assoc, exactPlusCompιIso_hom_app_Q]
  have n := (DerivedCategory.Plus.QCompιIso (J ⥤ ModH)).hom.naturality a
  dsimp only [Functor.comp_map] at n
  rw [Functor.map_comp, Category.assoc, n]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategory,
    Iso.inv_hom_id_app]
  have e1 : ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategory.map
      (𝟙 (DerivedCategory.Q.obj K.obj)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have e2 : ∀ {Z : DerivedCategory (J ⥤ ModH)} (t : DerivedCategory.Q.obj
      ((((Functor.whiskeringLeft J I ModH).obj u).mapHomologicalComplex (.up ℤ)).obj K.obj) ⟶ Z),
      ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategoryFactors.inv.app K.obj ≫
        𝟙 _ ≫ ((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategoryFactors.hom.app K.obj ≫
          t = t := by
    intro Z t
    rw [Category.id_comp, Iso.inv_hom_id_app_assoc]
  erw [e1, e2]
  rfl

/-- Paper: Complete I.3.5.3.2, pp. 103–104 (refinement naturality of the homotopy limit). The
comparison `homotopyLimitRoosIso` of the bounded-below homotopy limit with the Roos derived limit
intertwines the pullback `CoverDiagram.pull` along a monotone map of finite posets with
`roosDerivedLimitPull` followed by the induced map of diagrams. -/
theorem homotopyLimitRoosIso_pull {K : CochainComplex.Plus (I ⥤ ModH)}
    {L : CochainComplex.Plus (J ⥤ ModH)} (a : ((Functor.whiskeringLeft J I ModH).obj u).mapCochainComplexPlus.obj K ⟶ L) :
    CoverDiagram.pull u a ≫ (homotopyLimitRoosIso J L).hom =
      (homotopyLimitRoosIso I K).hom ≫
        (roosDerivedLimitPull.{0} (A := Habiro) u).app (DerivedCategory.Q.obj K.obj) ≫
        (roosDerivedLimit.{0} (A := Habiro) J).map
          (((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategoryFactors.hom.app K.obj ≫ DerivedCategory.Q.map a.hom) := by
  have key := roosDerivedLimit_plus_iso_pull.{0} (A := Habiro) I u (PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u))
    (PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u)) (PairedSite.derivedRestriction (CoverDiagram.restrict u))
    (restrictUnit u) (DerivedCategory.Plus.Q.obj K)
  have key' : DerivedCategory.Plus.ι.map
        ((PairedSite.derivedRestriction (CoverDiagram.restrict u)).app
          (DerivedCategory.Plus.Q.obj K)) ≫
      (roosDerivedLimit_plus_iso.{0} (A := Habiro) J).hom.app
        ((PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u)).obj (DerivedCategory.Plus.Q.obj K)) =
      (roosDerivedLimit_plus_iso.{0} (A := Habiro) I).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (roosDerivedLimitPull.{0} (A := Habiro) u).app
          (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K)) ≫
        (roosDerivedLimit.{0} (A := Habiro) J).map
          ((exactPlusCompιIso ((Functor.whiskeringLeft J I ModH).obj u) (PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u))
            (PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u))).inv.app (DerivedCategory.Plus.Q.obj K)) := by
    rw [← reassoc_of% key, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have n1 := (roosDerivedLimit_plus_iso.{0} (A := Habiro) J).hom.naturality
    ((PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u)).hom.app K ≫ DerivedCategory.Plus.Q.map a)
  dsimp only [Functor.comp_map] at n1
  have n2 := (roosDerivedLimitPull.{0} (A := Habiro) u).naturality
    ((DerivedCategory.Plus.QCompιIso (I ⥤ ModH)).hom.app K)
  dsimp only [Functor.comp_map] at n2
  rw [homotopyLimitRoosIso_hom, homotopyLimitRoosIso_hom]
  unfold CoverDiagram.pull
  erw [Functor.map_comp, Category.assoc]
  have core : (roosDerivedLimitPull.{0} (A := Habiro) u).app
        (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K)) ≫
      (roosDerivedLimit.{0} (A := Habiro) J).map
        ((exactPlusCompιIso ((Functor.whiskeringLeft J I ModH).obj u)
          (PairedSite.exactDerived ((Functor.whiskeringLeft J I ModH).obj u))
          (PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u))).inv.app
            (DerivedCategory.Plus.Q.obj K)) ≫
      (roosDerivedLimit.{0} (A := Habiro) J).map (DerivedCategory.Plus.ι.map
        ((PairedSite.exactDerivedFac ((Functor.whiskeringLeft J I ModH).obj u)).hom.app K ≫
          DerivedCategory.Plus.Q.map a)) ≫
      (roosDerivedLimit.{0} (A := Habiro) J).map
        ((DerivedCategory.Plus.QCompιIso (J ⥤ ModH)).hom.app L) =
    (roosDerivedLimit.{0} (A := Habiro) I).map
        ((DerivedCategory.Plus.QCompιIso (I ⥤ ModH)).hom.app K) ≫
      (roosDerivedLimitPull.{0} (A := Habiro) u).app (DerivedCategory.Q.obj K.obj) ≫
      (roosDerivedLimit.{0} (A := Habiro) J).map
        (((Functor.whiskeringLeft J I ModH).obj u).mapDerivedCategoryFactors.hom.app K.obj ≫
          DerivedCategory.Q.map a.hom) := by
    erw [reassoc_of% n2]
    congr 1
    simp only [← Functor.map_comp]
    exact congrArg (roosDerivedLimit.{0} (A := Habiro) J).map (exactPlus_inv_tail u a)
  erw [reassoc_of% n1, reassoc_of% key', core]
  exact (Category.assoc _ _ _).symm

end HabiroPull

end Masullo.Foundations.PrismaticSite.RoosLimit

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze.ToricNerve
open CategoryTheory.Limits DerivedCategory Opposite AlgebraicGeometry TauCeti
open Masullo.ADII.Scholze Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization
  Hab.TaylorBaseChange Masullo.Complete.Crystals Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite PairedSite TaylorGlobal Masullo.Complete.BettiLattices
open FiniteAffines CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open RoosLimit

attribute [local instance] HasDerivedCategory.standard

section RefinementNaturality

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- The residue characteristic is not a unit in the valuation ring. -/
local instance roosNaturalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

/-- The valuation ring is `p`-adically complete. -/
local instance roosNaturalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
  (r : Refinement V U f.hom)

/-- Extension-of-scalars step of the refinement naturality. -/
private theorem natural_extend_step :
    (totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor.map
        ((roosDerivedLimitPull.{0} (A := Habiro) r.reindex).app
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
          (roosDerivedLimit.{0} (A := Habiro) V.intersections).map
            (resolvedHabiroDiagramPull f r)) ≫
        (extendDiagram_rlim_iso ((PB).comp taylor) V.intersections).hom.app
          (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel X) V).obj) =
      (extendDiagram_rlim_iso ((PB).comp taylor) U.intersections).hom.app
          (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
        (roosDerivedLimitPull.{0} (A := W) r.reindex).app
          ((extendDiagram U.intersections ((PB).comp taylor)).obj
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
        (roosDerivedLimit.{0} (A := W) V.intersections).map
          ((extendDiagramReindex ((PB).comp taylor) r.reindex).hom.app
              (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
            (extendDiagram V.intersections ((PB).comp taylor)).map
              (resolvedHabiroDiagramPull f r)) := by
  have hn := (extendDiagram_rlim_iso ((PB).comp taylor) V.intersections).hom.naturality
    (resolvedHabiroDiagramPull f r)
  dsimp only [Functor.comp_map] at hn
  have hp := extendDiagram_rlim_iso_pull ((PB).comp taylor) r.reindex
    (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)
  erw [Functor.map_comp, Category.assoc, hn, reassoc_of% hp]
  erw [Functor.map_comp (roosDerivedLimit.{0} (A := W) V.intersections)]
  rfl

/-- Completion step of the refinement naturality. -/
private theorem natural_complete_step
    {Z : DerivedCategory (V.intersections ⥤ ModuleCat.{0} W)}
    (t : ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{0} W)).obj
      r.reindex).mapDerivedCategory.obj ((extendDiagram U.intersections ((PB).comp taylor)).obj
        (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ⟶ Z) :
    (derivedCompletionFunctor W PJ).map
        ((roosDerivedLimitPull.{0} (A := W) r.reindex).app
            ((extendDiagram U.intersections ((PB).comp taylor)).obj
              (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
          (roosDerivedLimit.{0} (A := W) V.intersections).map t) ≫
        (completeDiagram_rlim_iso W V.intersections PJ).hom.app Z =
      (completeDiagram_rlim_iso W U.intersections PJ).hom.app
          ((extendDiagram U.intersections ((PB).comp taylor)).obj
            (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
        (roosDerivedLimitPull.{0} (A := W) r.reindex).app
          ((completeDiagram U.intersections W PJ).obj
            ((extendDiagram U.intersections ((PB).comp taylor)).obj
              (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
        (roosDerivedLimit.{0} (A := W) V.intersections).map
          ((completeDiagramReindex W PJ r.reindex).hom.app
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
            (completeDiagram V.intersections W PJ).map t) := by
  have hn := (completeDiagram_rlim_iso W V.intersections PJ).hom.naturality t
  dsimp only [Functor.comp_map] at hn
  have hp := completeDiagram_rlim_iso_pull W PJ r.reindex
    ((extendDiagram U.intersections ((PB).comp taylor)).obj
      (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))
  erw [Functor.map_comp, Category.assoc, hn, reassoc_of% hp]
  erw [Functor.map_comp (roosDerivedLimit.{0} (A := W) V.intersections)]

/-- Change-of-universe step of the refinement naturality. -/
private theorem natural_valuewise_step
    {Z : DerivedCategory (V.intersections ⥤ ModuleCat.{0} W)}
    (t : ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{0} W)).obj
      r.reindex).mapDerivedCategory.obj ((completeDiagram U.intersections W PJ).obj
        ((extendDiagram U.intersections ((PB).comp taylor)).obj
          (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ⟶ Z) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        ((roosDerivedLimitPull.{0} (A := W) r.reindex).app
            ((completeDiagram U.intersections W PJ).obj
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
          (roosDerivedLimit.{0} (A := W) V.intersections).map t) ≫
        (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) V.intersections).hom.app Z =
      (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) U.intersections).hom.app
          ((completeDiagram U.intersections W PJ).obj
            ((extendDiagram U.intersections ((PB).comp taylor)).obj
              (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
        (roosDerivedLimitPull.{1} (A := W) r.reindex).app
          ((valuewise (I := U.intersections) (ModuleCat.uliftFunctor.{1,0} W)).obj
            ((completeDiagram U.intersections W PJ).obj
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)))) ≫
        (roosDerivedLimit.{1} (A := W) V.intersections).map
          ((valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) r.reindex).hom.app
              ((completeDiagram U.intersections W PJ).obj
                ((extendDiagram U.intersections ((PB).comp taylor)).obj
                  (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
            (valuewise (I := V.intersections) (ModuleCat.uliftFunctor.{1,0} W)).map t) := by
  have hn := (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) V.intersections).hom.naturality t
  dsimp only [Functor.comp_map] at hn
  have hp := valuewise_rlim_iso_pull (ModuleCat.uliftFunctor.{1,0} W) r.reindex
    ((completeDiagram U.intersections W PJ).obj
      ((extendDiagram U.intersections ((PB).comp taylor)).obj
        (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)))
  erw [Functor.map_comp, Category.assoc, hn, reassoc_of% hp]
  erw [Functor.map_comp (roosDerivedLimit.{1} (A := W) V.intersections)]


/-- Uniform splitting of `Functor.map` on a triple composite. -/
private theorem map_comp_three {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B C' D' : C} (a : A ⟶ B) (b : B ⟶ C') (d : C' ⟶ D') :
    F.map (a ≫ b ≫ d) = F.map (a ≫ b) ≫ F.map d := by
  rw [← Category.assoc, Functor.map_comp]

/-- Refinement naturality before the comparison with the unbounded derived limit: the period
coefficient change of the homotopy limit comparison, followed by the three coefficient-change
commutations, intertwines `periodCoverPull` with `roosDerivedLimitPull` followed by the composite
of the three reindexing isomorphisms and the strict resolution pullback. -/
private theorem natural_roos :
    periodCoverPull c f r ≫ ((periodChange c).map
          (homotopyLimitRoosIso V.intersections (resolution (zariskiOmega coverModel X) V)).hom ≫
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
          ((derivedCompletionFunctor W PJ).map
              ((extendDiagram_rlim_iso ((PB).comp taylor) V.intersections).hom.app (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel X) V).obj)) ≫
            (completeDiagram_rlim_iso W V.intersections PJ).hom.app ((extendDiagram V.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel X) V).obj))) ≫
        (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) V.intersections).hom.app ((completeDiagram V.intersections W PJ).obj ((extendDiagram V.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel X) V).obj)))) =
      ((periodChange c).map
          (homotopyLimitRoosIso U.intersections (resolution (zariskiOmega coverModel Y) U)).hom ≫
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
          ((derivedCompletionFunctor W PJ).map
              ((extendDiagram_rlim_iso ((PB).comp taylor) U.intersections).hom.app (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
            (completeDiagram_rlim_iso W U.intersections PJ).hom.app ((extendDiagram U.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
        (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} W) U.intersections).hom.app ((completeDiagram U.intersections W PJ).obj ((extendDiagram U.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)))) ≫
        (roosDerivedLimitPull.{1} (A := W) r.reindex).app ((valuewise (I := U.intersections) (ModuleCat.uliftFunctor.{1,0} W)).obj ((completeDiagram U.intersections W PJ).obj ((extendDiagram U.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)))) ≫
        (roosDerivedLimit.{1} (A := W) V.intersections).map ((valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) r.reindex).hom.app ((completeDiagram U.intersections W PJ).obj ((extendDiagram U.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
          (valuewise (I := V.intersections) (ModuleCat.uliftFunctor.{1,0} W)).map
            ((completeDiagramReindex W PJ r.reindex).hom.app ((extendDiagram U.intersections ((PB).comp taylor)).obj (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
              (completeDiagram V.intersections W PJ).map
                ((extendDiagramReindex ((PB).comp taylor) r.reindex).hom.app (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
                  (extendDiagram V.intersections ((PB).comp taylor)).map (resolvedHabiroDiagramPull f r)))) := by
  have h1 := homotopyLimitRoosIso_pull r.reindex (CoverDiagram.diagramMap r.reindex
    (FiniteAffines.bounded (zariskiOmega coverModel Y) U)
    (FiniteAffines.bounded (zariskiOmega coverModel X) V) (resolvedPull coverModel f r))
  have h1' : CoverDiagram.pull r.reindex (CoverDiagram.diagramMap r.reindex
        (FiniteAffines.bounded (zariskiOmega coverModel Y) U)
        (FiniteAffines.bounded (zariskiOmega coverModel X) V) (resolvedPull coverModel f r)) ≫
        (homotopyLimitRoosIso V.intersections (resolution (zariskiOmega coverModel X) V)).hom =
      (homotopyLimitRoosIso U.intersections (resolution (zariskiOmega coverModel Y) U)).hom ≫
        ((roosDerivedLimitPull.{0} (A := Habiro) r.reindex).app (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
          (roosDerivedLimit.{0} (A := Habiro) V.intersections).map
            (resolvedHabiroDiagramPull f r)) := h1
  have e0 : periodCoverPull c f r = (periodChange c).map (CoverDiagram.pull r.reindex
      (CoverDiagram.diagramMap r.reindex
        (FiniteAffines.bounded (zariskiOmega coverModel Y) U)
        (FiniteAffines.bounded (zariskiOmega coverModel X) V) (resolvedPull coverModel f r))) := rfl
  rw [e0]
  erw [← Functor.map_comp_assoc (periodChange c), h1', Functor.map_comp, Category.assoc,
    Category.assoc]
  congr 1
  change (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map ((derivedCompletionFunctor W PJ).map
      ((totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor.map
        ((roosDerivedLimitPull.{0} (A := Habiro) r.reindex).app (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
          (roosDerivedLimit.{0} (A := Habiro) V.intersections).map
            (resolvedHabiroDiagramPull f r)))) ≫ _ = _
  erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc (derivedCompletionFunctor W PJ),
    natural_extend_step c f r, Functor.map_comp (derivedCompletionFunctor W PJ), Category.assoc,
    natural_complete_step c f r, map_comp_three, Category.assoc, natural_valuewise_step c f r]
  exact (Category.assoc _ _ _).symm

/-- Bookkeeping of the equalities of objects in the unfolded refinement pullback. -/
private theorem eqToHom_bookkeeping {C₁ C₂ C₃ D : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* D] (G : C₁ ⥤ D) (Vw : C₂ ⥤ D) (Cm : C₃ ⥤ C₂)
    {P₀ P₁ P₂ : C₁} {A₀ : C₂} {B₀ B₁ B₂ : C₃} {T T' Z : D}
    (α : P₀ = P₁) (β : P₁ = P₂) (η : P₀ = P₂) (vr : G.obj P₂ ⟶ Vw.obj A₀)
    (cr : A₀ ⟶ Cm.obj B₀) (er : B₀ ⟶ B₁) (n : B₁ ⟶ B₂)
    (γ : Vw.obj (Cm.obj B₁) = T) (δ : T = Vw.obj (Cm.obj B₁)) (ε : Vw.obj (Cm.obj B₂) = T')
    (ζ : T' = Z) (θ : Vw.obj (Cm.obj B₂) = Z) :
    G.map (eqToHom α) ≫
        (G.map (eqToHom β) ≫ vr ≫ Vw.map cr ≫ Vw.map (Cm.map er) ≫ eqToHom γ) ≫
        (eqToHom δ ≫ Vw.map (Cm.map n) ≫ eqToHom ε) ≫ eqToHom ζ =
      G.map (eqToHom η) ≫ (vr ≫ Vw.map (cr ≫ Cm.map (er ≫ n))) ≫ eqToHom θ := by
  subst α β γ ε ζ
  simp

/-- Assembly of the refinement naturality from its Roos-level form and the transported
comparison with the unbounded derived limit. -/
private theorem assemble_natural {C : Type*} [Category* C]
    {A B B₁ B₂ B₃ B₄ T A₁ A₂ A₃ A₄ A₅ T₁ T₂ : C} (p : A ⟶ B)
    (x₁ : B ⟶ B₁) (x₂ : B₁ ⟶ B₂) (x₃ : B₂ ⟶ B₃) (ex : B₃ ⟶ B₄) (ix : B₄ ⟶ T)
    (y₁ : A ⟶ A₁) (y₂ : A₁ ⟶ A₂) (y₃ : A₂ ⟶ A₃) (ey : A₃ ⟶ A₄) (iy : A₄ ⟶ T₁)
    (q : T₁ ⟶ T₂) (g : T₂ ⟶ T) {rp : A₃ ⟶ A₅} {rb : A₅ ⟶ B₃}
    (hR : p ≫ (x₁ ≫ x₂ ≫ x₃) = (y₁ ≫ y₂ ≫ y₃) ≫ rp ≫ rb)
    (hG : rp ≫ rb ≫ ex ≫ ix = ey ≫ iy ≫ q ≫ g) :
    p ≫ ((x₁ ≫ x₂ ≫ x₃ ≫ ex) ≫ ix) = ((y₁ ≫ y₂ ≫ y₃ ≫ ey) ≫ iy) ≫ q ≫ g := by
  simp only [Category.assoc] at hR ⊢
  rw [reassoc_of% hR, hG]

/-- The canonical refinement pullback of coherent period diagrams, transported to the explicit
valuewise completed change of coefficients of the resolutions, is the composite of the three
reindexing isomorphisms with the change of coefficients of the strict resolution pullback. -/
private theorem resolvedPeriodDiagramPull_eq_resolution :
    resolvedPeriodDiagramPull c f r =
      ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} W)).obj
          r.reindex).mapDerivedCategory.map (eqToHom (periodDiagramCoherent_eq_resolution c Y U)) ≫
        ((valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) r.reindex).hom.app
            ((completeDiagram U.intersections W PJ).obj
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
          (valuewise (I := V.intersections) (ModuleCat.uliftFunctor.{1,0} W)).map
            ((completeDiagramReindex W PJ r.reindex).hom.app
                ((extendDiagram U.intersections ((PB).comp taylor)).obj
                  (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
              (completeDiagram V.intersections W PJ).map
                ((extendDiagramReindex ((PB).comp taylor) r.reindex).hom.app
                    (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
                  (extendDiagram V.intersections ((PB).comp taylor)).map
                    (resolvedHabiroDiagramPull f r)))) ≫
        eqToHom (periodDiagramCoherent_eq_resolution c X V).symm := by
  rw [resolvedPeriodDiagramPull_def, periodChangeDiagramReindex_hom_app,
    Functor.congr_hom (periodChangeDiagram_eq c V.intersections) (resolvedHabiroDiagramPull f r)]
  exact eqToHom_bookkeeping
    ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} W)).obj
      r.reindex).mapDerivedCategory
    (valuewise (I := V.intersections) (ModuleCat.uliftFunctor.{1,0} W))
    (completeDiagram V.intersections W PJ) _ _ _ _ _ _ _ _ _ _ _ _

/-- Paper: Complete Theorem I.3.5.3.2 (c3–c4), pp. 103–104; BS Rem. 16.16. Refinement naturality
of the comparison of finite descent with period coefficients with the unbounded derived limit of
the coherent period diagram: along a refinement `r : Refinement V U f.hom`, the comparison
`periodCover_iso_rlim_periodDiagramCoherent` intertwines `periodCoverPull c f r` with the
contravariance `coverDerivedLimitPull (Ainf c) r.reindex` of the derived limit followed by the
canonical pullback `resolvedPeriodDiagramPull c f r` of coherent period diagrams. -/
theorem periodCover_iso_rlim_periodDiagramCoherent_natural :
    periodCoverPull c f r ≫ (periodCover_iso_rlim_periodDiagramCoherent c X V).hom =
      (periodCover_iso_rlim_periodDiagramCoherent c Y U).hom ≫
        (coverDerivedLimitPull (Ainf c) r.reindex).app (periodDiagramCoherent c Y U) ≫
        (coverDerivedLimit V.intersections (Ainf c)).map (resolvedPeriodDiagramPull c f r) := by
  rw [periodCover_iso_rlim_periodDiagramCoherent_hom, periodCover_iso_rlim_periodDiagramCoherent_hom,
    resolvedPeriodDiagramPull_eq_resolution]
  have hG := RoosLimit.coverDerivedLimitRoosIso_inv_pull (Ainf c) r.reindex
    ((valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) r.reindex).hom.app
            ((completeDiagram U.intersections W PJ).obj
              ((extendDiagram U.intersections ((PB).comp taylor)).obj
                (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj))) ≫
          (valuewise (I := V.intersections) (ModuleCat.uliftFunctor.{1,0} W)).map
            ((completeDiagramReindex W PJ r.reindex).hom.app
                ((extendDiagram U.intersections ((PB).comp taylor)).obj
                  (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj)) ≫
              (completeDiagram V.intersections W PJ).map
                ((extendDiagramReindex ((PB).comp taylor) r.reindex).hom.app
                    (DerivedCategory.Q.obj (resolution (zariskiOmega coverModel Y) U).obj) ≫
                  (extendDiagram V.intersections ((PB).comp taylor)).map
                    (resolvedHabiroDiagramPull f r))))
    (periodDiagramCoherent_eq_resolution c Y U) (periodDiagramCoherent_eq_resolution c X V)
  exact assemble_natural _ _ _ _ _ _ _ _ _ _ _ _ _ (natural_roos c f r) hG

end RefinementNaturality

end Masullo.Foundations.PrismaticSite
