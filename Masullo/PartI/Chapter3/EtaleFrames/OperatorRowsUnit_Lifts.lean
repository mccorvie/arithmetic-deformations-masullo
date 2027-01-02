module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Compatibility
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SheafUnit

/-!
# The coefficient square on bounded below resolutions

Paper: Complete I.3.5.3.1, pp. 102–103. A square from a degree-zero coefficient to a derived direct image lifts to a square commuting up to chain homotopy.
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
open DirectComparison.Refinement

local notation "σ" X:max => DerivedCategory.singleFunctorIsoCompQ X 0
local notation "sing" X:max => HomologicalComplex.single X (ComplexShape.up ℤ) 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation "Ch" X:max => CochainComplex X ℤ
local notation "RF" F:max => totalRightDerived F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]
    [IsGrothendieckAbelian.{1} X] [IsGrothendieckAbelian.{1} Y]
    (U : X ⥤ Y) [U.Additive]
    {K : DerivedCategory Y} {L : DerivedCategory X}
    (I : InjectiveModel K) (J : InjectiveModel L)
    (a : K ⟶ (RF U).obj L) {M : Y} {N : X} (ρ : M ⟶ U.obj N)
    (i : (sing _).obj M ⟶ I.complex) (j : (sing _).obj N ⟶ J.complex)

/-- The coefficient in degree zero followed by its chosen representative. -/
@[expose] def inputMap :
    (DerivedCategory.singleFunctor Y 0).obj M ⟶ K :=
  (σ Y).hom.app M ≫ Q.map i ≫ I.iso.hom

/-- A direct image model whose comparison is the derived unit on the resolution. -/
@[expose] def pushedModel [U.PreservesInjectiveObjects] :
    InjectiveModel ((RF U).obj L) where
  complex := (H U).obj J.complex
  bound := J.bound
  bounded := by
    have := J.bounded
    infer_instance
  injective n := U.injective_obj_of_injective (J.injective n)
  iso := values U J

theorem inputMap_push :
    singlePush U ρ ≫ (RF U).map (inputMap J j) =
      (σ Y).hom.app M ≫ Q.map ((sing _).map ρ ≫ (sg U).inv.app N ≫ (H U).map j) ≫
        (values U J).hom := by
  have e := singlePush_square U ρ (𝟙 ((sing _).obj M)) j
    ((sing _).map ρ ≫ (sg U).inv.app N ≫ (H U).map j) (Category.id_comp _)
  erw [inputMap, ← Category.assoc, Functor.map_comp, ← Category.assoc, e,
    Q.map_id, Category.comp_id, Category.assoc, Category.assoc, value_eq, modelUnit_eq]
  rfl

theorem exists_coefficient_lift [U.PreservesInjectiveObjects]
    (h : inputMap I i ≫ a = singlePush U ρ ≫ (RF U).map (inputMap J j)) :
    ∃ f : I.complex ⟶ (H U).obj J.complex,
      Q.map f ≫ (values U J).hom = I.iso.hom ≫ a ∧
        Nonempty (Homotopy (i ≫ f) ((sing _).map ρ ≫ (sg U).inv.app N ≫ (H U).map j)) := by
  obtain ⟨f, hf⟩ := (pushedModel U J).exists_lift I.complex (I.iso.hom ≫ a)
  refine ⟨f, hf, (pushedModel U J).lift_homotopy _ _ ?_⟩
  rw [inputMap_push, inputMap, Category.assoc, Category.assoc] at h
  erw [Q.map_comp, Category.assoc, hf]
  exact (cancel_epi ((σ Y).hom.app M)).mp h

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
