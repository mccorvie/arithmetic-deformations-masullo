module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Composition

/-!
# Computing change of site on two resolutions

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the morphism of complexes with the canonical comparison of direct images, including the identification of its target with the derived functor on the chosen resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens FormalLeg.PushComposition
open StacksDraft.DerivedUnitSquare

local notation "R" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "φh" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Ch" C:max => CochainComplex C ℤ

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

variable [IsGrothendieckAbelian.{1} X]

variable {W : Type 2} [Category.{1} W] [Abelian W] [IsGrothendieckAbelian.{1} Y]
    (U : X ⥤ Y) (S : Y ⥤ Z) (T : X ⥤ W) (V : W ⥤ Z)
    [U.Additive] [S.Additive] [T.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : U ⋙ S ≅ T ⋙ V) [IsIso (derivedComposite U S (T ⋙ V) e)]


variable {L : DerivedCategory X} {K : DerivedCategory Y} (I : InjectiveModel K)
    (J : InjectiveModel L) (a : K ⟶ (R U).obj L)

theorem reindex_value (f : I.complex ⟶ (H U).obj J.complex)
    (hf : Q.map f ≫ (values U J).hom = I.iso.hom ≫ a) :
    (values S I).hom ≫ (R S).map a ≫ (exactReindex U S T V e).hom.app L =
      Q.map ((H S).map f) ≫
        Q.map ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app J.complex) ≫
        (φ V).inv.app ((H T).obj J.complex) ≫ (D V).map (values T J).hom := by
  have hn : (R S).map ((R U).map J.iso.hom) ≫ (exactReindex U S T V e).hom.app L =
      (exactReindex U S T V e).hom.app (Q.obj J.complex) ≫ (D V).map ((R T).map J.iso.hom) :=
    (exactReindex U S T V e).hom.naturality J.iso.hom
  have hm : (modelUnit S).app I.complex ≫ (R S).map (Q.map f) =
      Q.map ((H S).map f) ≫ (modelUnit S).app ((H U).obj J.complex) :=
    ((modelUnit S).naturality f).symm
  rw [value_eq, Category.assoc, ← Functor.map_comp_assoc, ← hf, value_eq, value_eq,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hn,
    ← Category.assoc, hm, Category.assoc, reassoc_of% reindex_modelUnit U S T V e,
    Functor.map_comp]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
