module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumnEvaluation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumnInput

/-!
# Evaluation after selecting a column

Paper: Complete I.3.5.3.1, pp. 102–103. Read the simultaneous cochains after selecting a
terminal column and use the Čech computation on that column.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

local notation "ac" B:max => alternatingCofaceMapComplex B
local notation "sing" B:max => HomologicalComplex.single B (up ℤ) 0
attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "forgetSheaf" => sheafToPresheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {D : Type 1} [Category.{0} D] {P₀ : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J A} (d : D)

open GlobalComparison FormalLeg.PushComposition
attribute [local instance] ordinaryLimits ordinaryAdditive

variable {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (I : InjectiveModel X)
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "R" F:max => Functor.mapDerivedCategory F

variable (a : Augments P₀ T) (covering : CechCovering J T P₀) (M : Sheaf J (ModuleCat.{1} A))
    (g : (sing (Sheaf J (ModuleCat.{1} A))).obj M ⟶ I.complex)

local notation "Alt" B:max => (ac B ⋙ embeddingUpNat.extendFunctor B)
variable {B : Cᵒᵖ ⥤ ModuleCat.{1} A} (v : B ⟶ M.obj)
variable {L : Type} [SmallCategory L] (w : L ⥤ Dᵒᵖ) (i : L)

local notation "N₁" => nerveAt P₀ (Opposite.unop (Functor.obj w i))
local notation "ev" => Functor.obj (CategoryTheory.evaluation L V) i
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "sel" => (w ⋙ Functor.flip (nerveModules B P₀) ⋙ Alt V)

/-- The value of the whole selected comparison, including the map from the presheaf. -/
theorem picked_map (ht : IsTerminal (T.obj (w.obj i).unop)) :
    (collectQEval sel i).inv ≫
      (R ev).map ((selectedRows w B P₀).hom ≫
        PointwiseEta.selected w T (w ⋙ T.op) (𝟙 _)
          (mapToSections I a covering ((sing _).map v ≫ presheafLift g))) ≫
      (Functor.mapDerivedCategoryCompIso (ρ (w ⋙ T.op)) ev).hom.app
        ((totalRightDerived forgetSheaf).obj X) =
    Q.map ((Alt V).map (Functor.whiskerLeft (N₁).rightOp v)) ≫
      fromCech (N₁).rightOp (covering.proj _) J A (covering.nerve _).power (cover_faces _ covering)
        (covers_top _ covering ht) M ≫
      (RΓ J A).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g ≫ I.iso.hom) ≫
      (terminalProjection J A ht).hom.app X := by
  let t := (w.obj i).unop
  refine (picked_eval w B P₀ i T (W := (totalRightDerived forgetSheaf).obj X)
    (mapToSections I a covering ((sing _).map v ≫ presheafLift g))).trans ?_
  have e := input_eval t I a covering M g v
  have k := column_calculation t I a covering M g (covering.proj t) ht (covering.nerve t).power
    (cover_faces t covering) (covers_top t covering ht)
  erw [← Category.assoc ((φ _).inv.app _), reassoc_of% e,
    Category.assoc (Q.map ((Alt V).map _)), Category.assoc (Q.map (mapChains _ _).hom),
    Category.assoc ((φ _).inv.app _), k]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
