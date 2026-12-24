module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Eta
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Direct
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.Flat.Localization

/-!
# Inverting the parameter on a whole diagram

The augmentation of the reduced free resolution is an objectwise
quasi-isomorphism. Keep its naturality in the diagram as well as in the
complex when passing to the derived category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section

variable (D : Type 1) [SmallCategory D] {R : Type 1} [CommRing R]
  (c : R) (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local notation "M" => ModuleCat R
local notation "C" => CochainComplex (D ⥤ M) ℤ
local notation "E" => ModuleCat.extendScalars (algebraMap R S)
local notation "W" => Functor.obj (Functor.whiskeringRight D (ModuleCat R) (ModuleCat S)) E
local notation "L" => Functor.mapHomologicalComplex W (ComplexShape.up ℤ)

private def resolve : C ⥤ C :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj freeResolve ⋙ assembleComplex D

private def augment : resolve D (R := R) ⟶ 𝟭 C where
  app K := (assembleComplex D).map (Functor.whiskerLeft
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K) freeCounit)
  naturality K K' f := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply NatTrans.ext
    funext d
    exact congrArg (fun g => HomologicalComplex.Hom.f g i)
      (freeCounit.naturality
        ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f).app d))

private def resolveIso : resolve D (R := R) ⋙ Q ≅ Q :=
  NatIso.ofComponents (fun K => by
    have : QuasiIso ((augment D).app K) :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun d =>
        freeCounit_quasiIso
          ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K).obj d)
    exact asIso (Q.map ((augment D).app K))) (by
      intro K K' f
      exact (Q.map_comp _ _).symm.trans
        ((congrArg Q.map ((augment D).naturality f)).trans (Q.map_comp _ _)))

private def strictDiagramIso : etaDiagram D c ⋙ L ≅ resolve D ⋙ L :=
  NatIso.ofComponents (fun K =>
    (assembleComplex D).mapIso (Functor.isoWhiskerLeft
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K)
      (Functor.isoWhiskerLeft freeResolve (etaIso c S)))) (by
        intro K K' f
        apply HomologicalComplex.Hom.ext
        funext i
        apply NatTrans.ext
        funext d
        exact congrArg (fun g => HomologicalComplex.Hom.f g i)
          ((etaIso c S).hom.naturality (freeResolve.map
            ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f).app d))))

/-- Exact localization applied at all objects of a diagram. -/
@[expose] def localizeDiagram :
    DerivedCategory (D ⥤ ModuleCat.{1} R) ⥤ DerivedCategory (D ⥤ ModuleCat.{1} S) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S (Submonoid.powers c)))
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let V := (Functor.whiskeringRight D _ _).obj
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
  exact V.mapDerivedCategory

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. The localized derived
décalage of presheaves, with all restriction maps. -/
def diagramIso :
    derivedEtaDiagram D c ⋙ localizeDiagram D c S ≅ localizeDiagram D c S := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S (Submonoid.powers c)))
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let V := (Functor.whiskeringRight D _ _).obj
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
  let F := V.mapDerivedCategory
  let e : Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ Q :=
    Localization.fac _ (etaDiagram_inverts D c) Q
  refine Localization.liftNatIso Q (HomologicalComplex.quasiIso (D ⥤ ModuleCat.{1} R) (.up ℤ))
    (Q ⋙ derivedEtaDiagram D c ⋙ F) (Q ⋙ F) (derivedEtaDiagram D c ⋙ F) F ?_
  exact Functor.isoWhiskerRight e F ≪≫
    Functor.isoWhiskerLeft (etaDiagram D c) V.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (strictDiagramIso D c S) Q ≪≫
    Functor.isoWhiskerLeft (resolve D) V.mapDerivedCategoryFactors.symm ≪≫
    Functor.isoWhiskerRight (resolveIso D) F

/-- Characterizing evaluation of `diagramIso` on `DerivedCategory.Q.obj K`. -/
theorem diagramIso_hom_app_Q (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ) :
    have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S (Submonoid.powers c)))
    have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
    let V := (Functor.whiskeringRight D _ _).obj
      (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
    have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
    let e : Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ Q :=
      Localization.fac _ (etaDiagram_inverts D c) Q
    let R_K := (HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
      (Functor.whiskeringRight _ _ _).obj freeResolve ⋙ assembleComplex D).obj K
    (diagramIso D c S).hom.app (Q.obj K) =
      V.mapDerivedCategory.map (e.hom.app K) ≫
        V.mapDerivedCategoryFactors.hom.app ((etaDiagram D c).obj K) ≫
        Q.map ((assembleComplex D).map (Functor.whiskerLeft
          (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K)
          (Functor.whiskerLeft freeResolve (etaIso c S).hom))) ≫
        V.mapDerivedCategoryFactors.inv.app R_K ≫
        V.mapDerivedCategory.map (Q.map ((assembleComplex D).map (Functor.whiskerLeft
          (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K) freeCounit))) := by
  intro _ _ V _ e R_K
  dsimp only [diagramIso]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
