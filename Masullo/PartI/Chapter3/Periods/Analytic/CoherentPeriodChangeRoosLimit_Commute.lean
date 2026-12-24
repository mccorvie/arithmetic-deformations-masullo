module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Flat
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Limits
import StacksFrontier.Homology.Injectives.Spaltenstein.RightDerivedFunctor
import StacksFrontier.Homology.Injectives.KInjective.RightDerivedCriterion
import StacksFrontier.Homology.KFlat.Iso
import StacksFrontier.Homology.Tor.DerivedChangeOfRings

/-!
# Objectwise commutation of finite-poset derived limits with exact functors and base change

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.

Over a finite poset `I`:

1. the unbounded derived limit `coverDerivedLimit I R` of `CoherentPrismaticAOmega_Limits`
   (computed by K-injective resolutions of large modules) is canonically the finite-width
   normalized Roos derived limit `roosDerivedLimit I` (`coverDerivedLimitRoosIso`);
2. the Roos derived limit commutes with valuewise application of any exact functor of modules,
   in particular the change of module universe `ModuleCat.uliftFunctor`
   (`exactWhiskering_rlim_iso`, `valuewise_rlim_iso`, `coverDerivedLimit_valuewise_iso`);
3. the Roos derived limit commutes with valuewise derived extension of scalars
   `CoherentChange.extendDiagram I g` (`extendDiagram_rlim_iso`), using valuewise K-flat
   resolutions and the K-flatness of Roos total complexes of valuewise K-flat diagrams.

No naturality in the index poset is asserted here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits DerivedCategory CoherentChange
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section CoverBridge

variable (I : Type) [PartialOrder I] [Finite I] (R : Type) [CommRing R]

local notation "M" => (ModuleCat R : Type 2)

/-- Limits of shape `I` in large modules, pinned to avoid a stuck universe problem. -/
local instance (priority := high) roosCoverLimShape : HasLimitsOfShape I M :=
  ModuleCat.hasLimitsOfShape.{0, 0, 1, 0} (R := R) (J := I)

private def roosHomotopyUnitC :
    HomotopyCategory.quotient (I ⥤ M) (.up ℤ) ⋙
        ((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      HomotopyCategory.quotient (I ⥤ M) (.up ℤ) ⋙
        (DerivedCategory.Qh ⋙ roosDerivedLimit.{1} (A := R) I) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (((lim : (I ⥤ M) ⥤ M).mapHomotopyCategoryFactors (.up ℤ)).hom)
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((lim : (I ⥤ M) ⥤ M).mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso M).hom ≫
    roosDerivedLimitUnitQ.{1} (A := R) I ≫
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso (I ⥤ M)).inv
      (roosDerivedLimit.{1} (A := R) I) ≫
    (Functor.associator _ _ _).hom

private def roosHomotopyUnit :
    ((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Qh ⋙ roosDerivedLimit.{1} (A := R) I :=
  CategoryTheory.Quotient.natTransLift _ (roosHomotopyUnitC I R)

private theorem roosHomotopyUnit_isIso (K : CochainComplex (I ⥤ M) ℤ) (hK : K.IsKInjective) :
    IsIso ((roosHomotopyUnit I R).app ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)) := by
  change IsIso ((roosHomotopyUnitC I R).app K)
  have : IsIso ((roosDerivedLimitUnitQ.{1} (A := R) I).app K) :=
    Stacks.Injectives.KInjectiveResolution.isIso_app_of_isKInjective DerivedCategory.Q
      (roosDerivedLimit.{1} (A := R) I) (roosDerivedLimitUnitQ.{1} (A := R) I)
      (Stacks.Injectives.KInjectiveResolution.invertsQuasiIso_mapHomologicalComplex_comp_Q _) K hK
  dsimp only [roosHomotopyUnitC, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

private theorem roosDerivedLimit_isRightDerived_homotopy :
    (roosDerivedLimit.{1} (A := R) I).IsRightDerivedFunctor (roosHomotopyUnit I R)
      (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)) :=
  Stacks.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
    Stacks.Injectives.exists_kInjective_resolution_of_grothendieck _ _ _
    (roosHomotopyUnit_isIso I R)

/-- Paper: Complete I.3.5.3.2, p. 103. Over a finite poset the unbounded derived limit
`coverDerivedLimit` (K-injective resolutions) is the finite-width normalized Roos derived limit. -/
def coverDerivedLimitRoosIso :
    coverDerivedLimit I R ≅ roosDerivedLimit.{1} (A := R) I :=
  letI := roosDerivedLimit_isRightDerived_homotopy I R
  Functor.rightDerivedUnique
    ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
    (roosDerivedLimit.{1} (A := R) I)
    ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
    (roosHomotopyUnit I R) (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ))

/-- Characterizing equation of `coverDerivedLimitRoosIso`: on every complex of diagrams it
carries the derived unit of `coverDerivedLimit` to the Roos unit `roosDerivedLimitUnitQ`. -/
theorem coverDerivedLimitRoosIso_unit (K : CochainComplex (I ⥤ M) ℤ) :
    ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ))).app
          ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K) ≫
      (coverDerivedLimitRoosIso I R).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)) =
    DerivedCategory.Qh.map (((lim : (I ⥤ M) ⥤ M).mapHomotopyCategoryFactors (.up ℤ)).hom.app K) ≫
      (DerivedCategory.quotientCompQhIso M).hom.app
        (((lim : (I ⥤ M) ⥤ M).mapHomologicalComplex (.up ℤ)).obj K) ≫
      (roosDerivedLimitUnitQ.{1} (A := R) I).app K ≫
      (roosDerivedLimit.{1} (A := R) I).map
        ((DerivedCategory.quotientCompQhIso (I ⥤ M)).inv.app K) := by
  have := roosDerivedLimit_isRightDerived_homotopy I R
  have h := Functor.rightDerivedNatTrans_app
    ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
    (roosDerivedLimit.{1} (A := R) I)
    ((((lim : (I ⥤ M) ⥤ M).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)))
    (roosHomotopyUnit I R) (HomotopyCategory.quasiIso (I ⥤ M) (.up ℤ)) (𝟙 _)
    ((HomotopyCategory.quotient (I ⥤ M) (.up ℤ)).obj K)
  refine h.trans ?_
  change 𝟙 _ ≫ (roosHomotopyUnitC I R).app K = _
  simp only [roosHomotopyUnitC, Category.id_comp, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Functor.comp_obj]

end CoverBridge

section ExactCommutation

universe v₁ v₂

variable {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
  (G : ModuleCat.{v₁} A₁ ⥤ ModuleCat.{v₂} A₂)
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. Any exact functor `G` of modules, applied
valuewise, commutes canonically with the Roos derived limit `roosDerivedLimit I`. -/
def exactWhiskering_rlim_iso (I : Type) [PartialOrder I] [Finite I] :
    roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory ≅
      ((Functor.whiskeringRight I _ _).obj G).mapDerivedCategory ⋙ roosDerivedLimit (A := A₂) I :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{v₁} A₁) (.up ℤ))
    (DerivedCategory.Q ⋙ roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory)
    (DerivedCategory.Q ⋙ ((Functor.whiskeringRight I _ _).obj G).mapDerivedCategory ⋙
      roosDerivedLimit (A := A₂) I)
    (roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory)
    (((Functor.whiskeringRight I _ _).obj G).mapDerivedCategory ⋙ roosDerivedLimit (A := A₂) I)
    (Functor.isoWhiskerRight (roosDerivedLimitQ (A := A₁) I) G.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (roosNormTotal (A := A₁) I) G.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (roosNormTotalCommAdditive G I) DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft (((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ))
        (roosDerivedLimitQ (A := A₂) I).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.whiskeringRight I _ _).obj G).mapDerivedCategoryFactors.symm
        (roosDerivedLimit (A := A₂) I))


/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (change of module universe). Valuewise
application of an exact functor commutes with the Roos derived limit, stated with
`CoherentChange.valuewise`. -/
def valuewise_rlim_iso (I : Type) [PartialOrder I] [Finite I] :
    roosDerivedLimit (A := A₁) I ⋙ G.mapDerivedCategory ≅
      valuewise (I := I) G ⋙ roosDerivedLimit (A := A₂) I :=
  exactWhiskering_rlim_iso G I ≪≫ eqToIso (by rw [valuewise_eq])

/-- Characterizing equation of `exactWhiskering_rlim_iso` on a complex of diagrams: it is the
strict commutation `roosNormTotalCommAdditive` of `G` with the Roos total complex. -/
theorem exactWhiskering_rlim_iso_hom_app_Q (I : Type) [PartialOrder I] [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{v₁} A₁) ℤ) :
    (exactWhiskering_rlim_iso G I).hom.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map ((roosDerivedLimitQ (A := A₁) I).hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((roosNormTotal (A := A₁) I).obj K) ≫
        DerivedCategory.Q.map ((roosNormTotalCommAdditive G I).hom.app K) ≫
        (roosDerivedLimitQ (A := A₂) I).inv.app
          ((((Functor.whiskeringRight I _ _).obj G).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (roosDerivedLimit (A := A₂) I).map
          (((Functor.whiskeringRight I _ _).obj G).mapDerivedCategoryFactors.inv.app K) := by
  simp [exactWhiskering_rlim_iso, Localization.Lifting.iso]

/-- `valuewise_rlim_iso` is `exactWhiskering_rlim_iso` followed by the identification
`valuewise_eq`. -/
theorem valuewise_rlim_iso_hom_app (I : Type) [PartialOrder I] [Finite I]
    (X : DerivedCategory (I ⥤ ModuleCat.{v₁} A₁)) :
    (valuewise_rlim_iso G I).hom.app X =
      (exactWhiskering_rlim_iso G I).hom.app X ≫
        eqToHom (by rw [valuewise_eq]) := by
  simp [valuewise_rlim_iso]

end ExactCommutation

section CoverExact

variable (I : Type) [PartialOrder I] [Finite I] {A B : Type} [CommRing A] [CommRing B]
  (G : ModuleCat.{1} A ⥤ ModuleCat.{1} B)
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Paper: Complete I.3.5.3.2, p. 103. An exact functor of large modules, applied valuewise,
commutes with the unbounded derived limit `coverDerivedLimit` over a finite poset. -/
def coverDerivedLimit_valuewise_iso :
    coverDerivedLimit I A ⋙ G.mapDerivedCategory ≅ valuewise (I := I) G ⋙ coverDerivedLimit I B :=
  Functor.isoWhiskerRight (coverDerivedLimitRoosIso I A) G.mapDerivedCategory ≪≫
    valuewise_rlim_iso G I ≪≫
    Functor.isoWhiskerLeft (valuewise (I := I) G) (coverDerivedLimitRoosIso I B).symm

end CoverExact

section ScalarExtensionCommutation

variable {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)

private instance extendScalars_additive_comm : (ModuleCat.extendScalars.{0,0,0} g).Additive := by
  let : (ModuleCat.extendScalars.{0,0,0} g).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).isLeftAdjoint
  exact CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits _; infer_instance)

private theorem pointwiseKFlat_resolutions {I : Type} [SmallCategory I]
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)) :
    ∃ (Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)) (_ : PointwiseKFlat Y.as)
      (s : Y ⟶ X), (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) s := by
  obtain ⟨P, f, hP, hf⟩ := exists_pointwiseKFlat X.as
  exact ⟨(HomotopyCategory.quotient _ _).obj P, hP, (HomotopyCategory.quotient _ _).map f,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf⟩

private theorem extendHomotopy_inverts_comm {I : Type} [SmallCategory I]
    {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)} (s : X ⟶ Y)
    (hs : (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) s)
    (hX : PointwiseKFlat X.as) (hY : PointwiseKFlat Y.as) :
    IsIso ((extendHomotopy I g).map s) := by
  have : QuasiIso s.out :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s.out).1 (by
      rwa [HomotopyCategory.quotient_map_out s])
  have h : QuasiIso (((extendValues I g).mapHomologicalComplex (.up ℤ)).map s.out) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    have : QuasiIso ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex (.up ℤ)).map
        s.out) :=
      (HomologicalComplex.quasiIso_iff_evaluation s.out).1 inferInstance i
    exact CochainComplex.DerivedTensor.KFlatDerived.quasiIso_extendScalars_map_of_kFlat g
      ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex (.up ℤ)).map s.out)
      (hX i) (hY i)
  change IsIso (DerivedCategory.Qh.map (((extendValues I g).mapHomotopyCategory (.up ℤ)).map s))
  apply (DerivedCategory.isIso_Qh_map_iff _).2
  rw [← HomotopyCategory.quotient_map_out s, Functor.mapHomotopyCategory_map]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 h

private theorem extendDiagram_postcomp_isLeftDerived {I : Type} [SmallCategory I]
    {D : Type*} [Category* D] (H : DerivedCategory (I ⥤ ModuleCat.{0} S) ⥤ D) :
    (extendDiagram I g ⋙ H).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendDiagramCounit I g) H)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ))
    (fun X => PointwiseKFlat X.as) pointwiseKFlat_resolutions _ (extendHomotopy_inverts_comm g)
    DerivedCategory.Qh (extendDiagram I g) (extendDiagramCounit I g) H

private def rlimExtIsoLeft (I : Type) [PartialOrder I] [Finite I] :
    HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ) ⋙ DerivedCategory.Qh ⋙
        roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ≅
      roosNormTotal (A := R) I ⋙ DerivedCategory.Q ⋙
        (totalDerivedExtensionScalars.{0,0,0} g).functor :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} R))
      (roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor) ≪≫
    Functor.isoWhiskerRight (roosDerivedLimitQ (A := R) I)
      (totalDerivedExtensionScalars.{0,0,0} g).functor

private def rlimExtMiddle (I : Type) [PartialOrder I] [Finite I] :
    roosNormTotal (A := R) I ⋙ DerivedCategory.Q ⋙
        (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      roosNormTotal (A := R) I ⋙
        (ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft (roosNormTotal (A := R) I)
    (totalDerivedExtensionScalars.{0,0,0} g).comparison

private def rlimExtIsoRight (I : Type) [PartialOrder I] [Finite I] :
    roosNormTotal (A := R) I ⋙
        (ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ≅
      HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ) ⋙ extendHomotopy I g ⋙
        roosDerivedLimit (A := S) I :=
  Functor.isoWhiskerRight (roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) I)
      DerivedCategory.Q ≪≫
    Functor.isoWhiskerLeft ((extendValues I g).mapHomologicalComplex (.up ℤ))
      (roosDerivedLimitQ (A := S) I).symm ≪≫
    Functor.isoWhiskerLeft ((extendValues I g).mapHomologicalComplex (.up ℤ))
      (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} S)).symm
        (roosDerivedLimit (A := S) I)) ≪≫
    Functor.isoWhiskerRight ((extendValues I g).mapHomotopyCategoryFactors (.up ℤ)).symm
      (DerivedCategory.Qh ⋙ roosDerivedLimit (A := S) I)

private def rlimExtComp (I : Type) [PartialOrder I] [Finite I] :
    HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ) ⋙ DerivedCategory.Qh ⋙
        roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ) ⋙ extendHomotopy I g ⋙
        roosDerivedLimit (A := S) I :=
  (rlimExtIsoLeft g I).hom ≫ rlimExtMiddle g I ≫ (rlimExtIsoRight g I).hom

private def rlimExtCompH (I : Type) [PartialOrder I] [Finite I] :
    DerivedCategory.Qh ⋙ roosDerivedLimit (A := R) I ⋙
        (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      extendHomotopy I g ⋙ roosDerivedLimit (A := S) I :=
  CategoryTheory.Quotient.natTransLift _ (rlimExtComp g I)

private theorem rlimExtCompH_isIso (I : Type) [PartialOrder I] [Finite I]
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)) (hX : PointwiseKFlat X.as) :
    IsIso ((rlimExtCompH g I).app X) := by
  change IsIso ((rlimExtComp g I).app X.as)
  have hflat : ((roosNormTotal (A := R) I).obj X.as).KFlat := roosNormTotal_kFlat I X.as hX
  have hc : IsIso ((rlimExtMiddle g I).app X.as) :=
    (totalDerivedExtensionScalars.{0,0,0} g).comparison_isIso_of_kFlat _ hflat
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hc inferInstance)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (extension of scalars along the period
map). Valuewise derived extension of scalars commutes canonically with `roosDerivedLimit I`. -/
def extendDiagram_rlim_iso (I : Type) [PartialOrder I] [Finite I] :
    roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor ≅
      extendDiagram I g ⋙ roosDerivedLimit (A := S) I := by
  have hF := extendDiagram_postcomp_isLeftDerived g (roosDerivedLimit (A := S) I)
  have hV : ∀ {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)} (s : X ⟶ Y),
      HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ) s →
        PointwiseKFlat X.as → PointwiseKFlat Y.as →
          IsIso ((extendHomotopy I g ⋙ roosDerivedLimit (A := S) I).map s) := by
    intro X Y s hs hX hY
    have := extendHomotopy_inverts_comm g s hs hX hY
    dsimp only [Functor.comp_map]
    infer_instance
  have hG := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ))
    (fun X => PointwiseKFlat X.as) pointwiseKFlat_resolutions _ hV DerivedCategory.Qh _
    (rlimExtCompH g I) (rlimExtCompH_isIso g I)
  exact Functor.leftDerivedNatIso
    (roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor)
    (extendDiagram I g ⋙ roosDerivedLimit (A := S) I)
    (rlimExtCompH g I)
    ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g) (roosDerivedLimit (A := S) I))
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) (Iso.refl _)

/-- Characterizing equation of `extendDiagram_rlim_iso`: followed by the counit of
`extendDiagram`, it is the comparison of derived and termwise extension of scalars on the Roos
total complex, composed with the strict commutation `roosNormTotalCommAdditive`. No K-flatness
is needed for this equation. -/
theorem extendDiagram_rlim_iso_hom_app_counit (I : Type) [PartialOrder I] [Finite I]
    (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    haveI : (ModuleCat.extendScalars.{0,0,0} g).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).left_adjoint_additive
    (extendDiagram_rlim_iso g I).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj P)) ≫
      (roosDerivedLimit (A := S) I).map ((extendDiagramCounit I g).app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj P)) =
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((roosDerivedLimit (A := R) I).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app P)) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((roosDerivedLimitQ (A := R) I).hom.app P) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((roosNormTotal (A := R) I).obj P) ≫
      DerivedCategory.Q.map
        ((roosNormTotalCommAdditive (ModuleCat.extendScalars.{0,0,0} g) I).hom.app P) ≫
      (roosDerivedLimitQ (A := S) I).inv.app (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj P) ≫
      (roosDerivedLimit (A := S) I).map
        ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} S)).inv.app
          (((extendValues I g).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      (roosDerivedLimit (A := S) I).map (DerivedCategory.Qh.map
        (((extendValues I g).mapHomotopyCategoryFactors (.up ℤ)).inv.app P)) := by
  have hF := extendDiagram_postcomp_isLeftDerived g (roosDerivedLimit (A := S) I)
  have hV : ∀ {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (.up ℤ)} (s : X ⟶ Y),
      HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ) s →
        PointwiseKFlat X.as → PointwiseKFlat Y.as →
          IsIso ((extendHomotopy I g ⋙ roosDerivedLimit (A := S) I).map s) := by
    intro X Y s hs hX hY
    have := extendHomotopy_inverts_comm g s hs hX hY
    dsimp only [Functor.comp_map]
    infer_instance
  have hG := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ))
    (fun X => PointwiseKFlat X.as) pointwiseKFlat_resolutions _ hV DerivedCategory.Qh _
    (rlimExtCompH g I) (rlimExtCompH_isIso g I)
  have h := Functor.leftDerivedNatTrans_app
    (roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor)
    (extendDiagram I g ⋙ roosDerivedLimit (A := S) I)
    (rlimExtCompH g I)
    ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g) (roosDerivedLimit (A := S) I))
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) (𝟙 _)
    ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj P)
  have h' : (extendDiagram_rlim_iso g I).hom = Functor.leftDerivedNatTrans
      (roosDerivedLimit (A := R) I ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor)
      (extendDiagram I g ⋙ roosDerivedLimit (A := S) I)
      (rlimExtCompH g I)
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (extendDiagramCounit I g) (roosDerivedLimit (A := S) I))
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (.up ℤ)) (𝟙 _) := rfl
  have h2 : ((Functor.associator DerivedCategory.Qh (extendDiagram I g)
      (roosDerivedLimit (A := S) I)).inv ≫
        Functor.whiskerRight (extendDiagramCounit I g) (roosDerivedLimit (A := S) I)).app
          ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj P) =
      (roosDerivedLimit (A := S) I).map ((extendDiagramCounit I g).app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (.up ℤ)).obj P)) := by
    simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Category.id_comp]
  rw [h2] at h
  rw [h']
  refine h.trans ?_
  change (rlimExtComp g I).app P ≫ 𝟙 _ = _
  simp only [rlimExtComp, rlimExtIsoLeft, rlimExtMiddle, rlimExtIsoRight, NatTrans.comp_app,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.comp_id,
    Category.assoc, Functor.comp_map]
  rfl

end ScalarExtensionCommutation

end Masullo.Foundations.PrismaticSite.RoosLimit
