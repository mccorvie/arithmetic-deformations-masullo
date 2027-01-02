module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Continuous
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Eta

/-!
# Décalage of diagrams indexed by labelled intersections

Paper: Complete I.3.5.3.1, pp. 102–103. The two-term cycle description and the free resolution both act before localization. Compare them on the entire diagram, retaining every restriction map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

/-- Compute a functor on complexes on each strict diagram of modules. -/
@[expose] def applyAll (I : Type) [SmallCategory I]
    (L : CochainComplex V ℤ ⥤ CochainComplex V ℤ) :
    CochainComplex (I ⥤ V) ℤ ⥤ CochainComplex (I ⥤ V) ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj L ⋙ collectQ

/-- Use the same functorial free resolution as on the formal site. -/
@[expose] def resolved (I : Type) [SmallCategory I] :=
  applyAll I (leta x)

theorem inverts (I : Type) [SmallCategory I] :
    (HomologicalComplex.quasiIso (I ⥤ V) (.up ℤ)).IsInvertedBy (resolved x I ⋙ Q) := by
  intro K L f hf
  apply (isIso_Q_map_iff_quasiIso _ _).mpr
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro i
  exact gbcC_leta_quasiIso x _ ((HomologicalComplex.quasiIso_iff_evaluation f).mp hf i)

/-- Derived décalage, keeping the diagram category inside the derived category. -/
@[expose] def derived (I : Type) [SmallCategory I] :
    DerivedCategory (I ⥤ V) ⥤ DerivedCategory (I ⥤ V) :=
  Localization.lift _ (inverts x I) Q

/-- Presentation on the category of complexes. -/
@[expose] def factor (I : Type) [SmallCategory I] :
    Q ⋙ derived x I ≅ resolved x I ⋙ Q :=
  Localization.fac _ (inverts x I) Q

/-- The free resolution maps to the two-entry complex. -/
@[expose] def toPairs : leta x ⟶ etaComplex x :=
  Functor.whiskerRight freeCounit (etaComplex x)

theorem toPairs_quasi (K : CochainComplex V ℤ) : QuasiIso ((toPairs x).app K) := by
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  apply (NatIso.isIso_map_iff (moduleLEtaFactors x) (freeCounit.app K)).mp
  have h := (isIso_Q_map_iff_quasiIso _ _).mpr (freeCounit_quasiIso K)
  exact (moduleLEta x).map_isIso _

theorem toPairs_eq (K : CochainComplex V ℤ) :
    Q.map ((toPairs x).app K) =
      (moduleLEtaResolve x).hom.app K ≫ (moduleLEtaFactors x).hom.app K := by
  rw [moduleLEtaResolve_hom_app]
  exact ((Category.assoc _ ((moduleLEtaFactors x).inv.app K)
    ((moduleLEtaFactors x).hom.app K)).trans
    ((congrArg (fun z => _ ≫ z) ((moduleLEtaFactors x).inv_hom_id_app K)).trans
      (Category.comp_id _))).symm

/-- The actual strict arrow on diagrams of complexes. -/
@[expose] def comparison (T : I ⥤ CochainComplex V ℤ) :
    (resolved x I).obj (collectQ.obj T) ⟶ collectQ.obj (T ⋙ etaComplex x) :=
  collectQ.map (Functor.whiskerLeft T (toPairs x))

theorem comparison_quasi (T : I ⥤ CochainComplex V ℤ) :
    QuasiIso (comparison x T) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro i
  exact toPairs_quasi x (T.obj i)

/-- Identify the derived diagram with the diagram of pairs. -/
@[expose] def onStrict (T : I ⥤ CochainComplex V ℤ) :
    (derived x I).obj (Q.obj (collectQ.obj T)) ≅ Q.obj (collectQ.obj (T ⋙ etaComplex x)) :=
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (comparison_quasi x T)
  (factor x I).app (collectQ.obj T) ≪≫ asIso (Q.map (comparison x T))

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
