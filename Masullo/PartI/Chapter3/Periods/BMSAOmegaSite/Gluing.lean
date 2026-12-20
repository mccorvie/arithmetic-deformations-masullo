module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Direct
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite
attribute [local instance] HasDerivedCategory.standard

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (A : Type) [CommRing A]

/-- Families over the charts equipped with a map from a smooth algebra. -/
@[expose] def rightCharts :
    (J ⥤ ModuleCat.{1} (ULift.{1} A)) ⥤ AsSmall.{1} smoothZ.FullSubcategory ⥤
      ModuleCat.{1} (ULift.{1} A) := j.ran

instance rightChartsAdditive : (rightCharts j A).Additive := by
  let : (rightCharts j A).IsRightAdjoint := (j.ranAdjunction (ModuleCat.{1} (ULift.{1} A))).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Pass to enlargements by degreewise left Kan extension, then take
derived compatible families on the charts. Applying this construction
requires proofs that the chosen diagrams compute the desired objects. -/
@[expose] def glueCharts :
    (I ⥤ CochainComplex (ModuleCat.{0} A) ℤ) ⥤
      DerivedCategory ((AsSmall.{1} smoothZ.FullSubcategory) ⥤ (ModuleCat.{1} (ULift.{1} A))) :=
  (Functor.whiskeringRight _ _ _).obj
    ((ModuleCat.uliftFunctor.{1,0} A ⋙ ModuleCat.restrictScalars
      (ULift.ringEquiv (R := A)).toRingHom).mapHomologicalComplex (.up ℤ)) ⋙
    assembleComplex I ⋙
    (π.lan : (I ⥤ (ModuleCat.{1} (ULift.{1} A))) ⥤ J ⥤ (ModuleCat.{1} (ULift.{1} A))).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q ⋙ (rightCharts j A).rightDerivedFunctor

section Evaluation

variable (K : Type 1) [SmallCategory K] (C : Type 2) [Category.{1} C] [Abelian C]

/-- Objectwise localization, retaining naturality in the diagram shape. -/
@[expose] def evaluateComplex :
    CochainComplex (K ⥤ C) ℤ ⥤ K ⥤ DerivedCategory C :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight K _ _).obj DerivedCategory.Q

theorem evaluateComplex_inverts :
    (HomologicalComplex.quasiIso (K ⥤ C) (.up ℤ)).IsInvertedBy (evaluateComplex K C) := by
  intro X Y f hf
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro k
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr
    ((HomologicalComplex.quasiIso_iff_evaluation f).mp hf k)

/-- Evaluate a coherent diagram in the ordinary derived category. -/
@[expose] def evaluateDerived : DerivedCategory (K ⥤ C) ⥤ K ⥤ DerivedCategory C :=
  Localization.lift _ (evaluateComplex_inverts K C) DerivedCategory.Q

end Evaluation

/-- Descent functor on the two diagrams of décalaged cochains. -/
@[expose] def chartSections :
    (I ⥤ CochainComplex (ModuleCat.{0} A) ℤ) ⥤
      smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} A) :=
  glueCharts π j A ⋙ evaluateDerived _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj AsSmall.up ⋙
    (Functor.whiskeringRight _ _ _).obj
      (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory

end Masullo.Foundations.PrismaticSite
