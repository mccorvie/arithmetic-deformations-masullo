module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearTerms
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearCech
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.Crystalline.CrystalsQuasiCoherentToPairs
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CrystalComparisonSurjectivity
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CrystalVanishingHypotheses

/-! Stacks 07JN for the structure sheaf, linearly over the base ring: the completed
Čech–Alexander complex computes the derived global sections of the crystalline site. -/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat

attribute [local instance] HasDerivedCategory.standard

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open AlgebraicGeometry ComplexShape

universe u

namespace Masullo.ADIV.PrimeComparison.LinearCech

/-- The alternating coface complex of a cosimplicial object, in the derived category. -/
@[expose] def derivedCoface {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (X : CosimplicialObject C) : DerivedCategory C :=
  DerivedCategory.Q.obj (((alternatingCofaceMapComplex C).obj X).extend embeddingUpNat)

/-- An exact functor commutes with the derived alternating coface complex. -/
theorem derivedCoface_map {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory E] (H : C ⥤ E) [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (X : CosimplicialObject C) :
    Nonempty (H.mapDerivedCategory.obj (derivedCoface X) ≅ derivedCoface (X ⋙ H)) :=
  ⟨H.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso
    ((HomologicalComplex.mapHomologicalComplexExtendIso H _ embeddingUpNat).symm ≪≫
      (embeddingUpNat.extendFunctor E).mapIso
        ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso H).app X))⟩

variable {S : Crystalline.GlobalCrystallineSituation.{u}}
  [IsAffine S.X] [IsAffine S.S.scheme]

theorem unit_comparison (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp] :
    Nonempty (derivedCoface (wholeDiagram hp ⋙ liftedModules Γ(S.S.scheme, ⊤)) ≅
      DerivedCategory.Plus.ι.obj
        (moduleULiftDerivedGlobalSections S (SheafOfModules.unit (structureSheaf S)))) := by
  let O := SheafOfModules.unit (structureSheaf S)
  have hF := isLocallyQuasiCoherent_of_isQuasicoherentOnSite O
    (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))
  have hM : CohomologyRestriction.IsSurjectiveComparison O.val :=
    isSurjectiveComparison_of_isSheafCrystal (quasiCoherentCrystalUnit S).property.2
  obtain ⟨e⟩ := linear_comparison hp (unitSheaf S) (vanishing07JJ_abelianSheaf O hF)
    (fun n e ↦ surjective_wholeSpaceSystem_level_map hp O hF hM n e)
  exact ⟨DerivedCategory.Q.mapIso ((embeddingUpNat.extendFunctor _).mapIso
      ((alternatingCofaceMapComplex _).mapIso (termsIso hp))) ≪≫ e ≪≫
    DerivedCategory.Plus.ι.mapIso
      ((baseLinearGlobalSections S).rightDerivedFunctorPlus.mapIso (singleFunctorIsoLinearSinglePlus O) ≪≫
        (moduleULiftDerivedGlobalSectionsIsoLinear O).symm)⟩

end Masullo.ADIV.PrimeComparison.LinearCech
