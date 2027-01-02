module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumnValue
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePick

/-!
# Pullback to the Čech cover of a terminal column

Paper: Complete I.3.5.3.1, pp. 102–103. A covering column over a terminal object covers the
site. Compute the source map after restricting to this column.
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

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {D : Type 1} [Category.{0} D] {P₀ : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J A} (d : D)

local notation "E" => (Functor.obj (CategoryTheory.evaluation (Opposite D) V) (op d))
local notation "N₀" => (nerveAt P₀ d)

open GlobalComparison FormalLeg.PushComposition
attribute [local instance] ordinaryLimits ordinaryAdditive

variable {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (I : InjectiveModel X)
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "R" F:max => Functor.mapDerivedCategory F

variable (a : Augments P₀ T) (covering : CechCovering J T P₀) (M : Sheaf J (ModuleCat.{1} A))
    (g : (sing (Sheaf J (ModuleCat.{1} A))).obj M ⟶ I.complex)

theorem covers_top (ht : IsTerminal (T.obj d)) : J.CoversTop (fun _ : Unit => covering.cover d) := by
  rw [J.coversTop_iff_of_isTerminal _ ht]
  apply J.superset_covering _ (covering.covers d)
  erw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨(), ⟨𝟙 _⟩⟩

theorem cover_faces : faces (N₀).rightOp (covering.proj d) :=
  fun _ i j => (covering.nerve d).map (SimplexCategory.δ i) j

local notation "Alt" B:max => (ac B ⋙ embeddingUpNat.extendFunctor B)
variable {B : Cᵒᵖ ⥤ ModuleCat.{1} A} (v : B ⟶ M.obj)

theorem input_eval :
    Q.map (mapChains E (nerveModules B P₀)).hom ≫ (φ E).inv.app (cochains B P₀) ≫
      (R E).map (mapToSections I a covering ((sing _).map v ≫ presheafLift g)) =
    Q.map ((Alt V).map (Functor.whiskerLeft (N₀).rightOp v)) ≫
      Q.map (mapChains E (nerveModules M.obj P₀)).hom ≫ (φ E).inv.app (cochains M.obj P₀) ≫
      (R E).map (mapToSections I a covering (presheafLift g)) := by
  have he := congrArg Q.map (mapChains_diagram E (nerveModulesMap v P₀))
  rw [Q.map_comp, Q.map_comp] at he
  erw [pre I a covering (presheafLift g) v, (R E).map_comp, reassoc_of% factor_natural E,
    ← Category.assoc (Q.map (mapChains E (nerveModules B P₀)).hom), ← he, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
