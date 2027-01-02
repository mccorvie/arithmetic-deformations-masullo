module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeOrdinary
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Derived

/-!
# Projection onto a column of the ordinary Čech total complex

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the edge and the augmentation under the
projection to a single column of the Čech total complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ch" F:max => Functor.mapHomologicalComplex F (up ℤ)
local notation "sing" B:max => HomologicalComplex.single B (up ℤ) 0
attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J V
local notation "forgetSheaf" => sheafToPresheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {D : Type 1} [Category.{0} D] {P₀ : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J A} (d : D)

local notation "E" => (Functor.obj (CategoryTheory.evaluation (Opposite D) V) (op d))
local notation "N₀" => (nerveAt P₀ d)
local notation "Γ" => (sheafToPresheaf J V ⋙ lim)

variable {M : Sheaf J (ModuleCat.{1} A)} {K : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}

variable (P₀) in
theorem edge_column (g : (sing S).obj M ⟶ K) :
    edge ((evaluateSingle N₀ M.obj).hom ≫ (evaluate N₀ A).map (presheafLift g)) ≫
      totalAcross E (nerveSections ((ch forgetSheaf).obj K) P₀) =
    (mapChains E (nerveModules M.obj P₀)).hom ≫ (ch E).map (toNerve P₀ (presheafLift g)) := by
  refine edge_across E ((nerveSingle M.obj P₀).hom ≫ nerveSectionsMap P₀ (presheafLift g))
    ((evaluateSingle N₀ M.obj).hom ≫ (evaluate N₀ A).map (presheafLift g)) ?_
  intro n
  erw [onZero_lift, onZero_nerve, presheafLift_f]
  rfl

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A)]
    [(lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive]

/-- The map from global sections to the specified object of the site. -/
@[expose] def projection (x : C) :
    (Γ) ⟶ forgetSheaf ⋙ (CategoryTheory.evaluation Cᵒᵖ V).obj (op x) :=
  Functor.whiskerLeft forgetSheaf (lim.π (op x))

theorem row_column (a : Augments P₀ T) (K : Ch S) :
    (rowArrow (rows J N₀ A) (Γ) (rowUnit J N₀ A) K ≫ (totalIso N₀ K).hom) ≫
      totalAcross E (nerveSections ((ch forgetSheaf).obj K) P₀) =
    (NatTrans.mapHomologicalComplex (projection (J := J) (A := A) (T.obj d)) (up ℤ)).app K ≫
      (ch E).map (nerveToTotal ((ch forgetSheaf).obj K) a.app a.naturality) := by
  apply HomologicalComplex.hom_ext
  intro p
  erw [comp_f, totalIso_row, Category.assoc, entry_across E (nerveSections ((ch forgetSheaf).obj K) P₀) p 0 p (add_zero _), comp_f]
  change _ = limit.π (K.X p).obj (op (T.obj d)) ≫
    (E).map ((cechAugment (nerveAugmentation ((ch forgetSheaf).obj K) a.app a.naturality)).f p)
  erw [cechAugment_f, (E).map_comp (((nerveAugmentation ((ch forgetSheaf).obj K)
    a.app a.naturality).app ⦋0⦌).f p) _, ← Category.assoc (limit.π (K.X p).obj (op (T.obj d)))]
  exact congrArg (· ≫ (E).map (CoverRows.entry (nerveSections ((ch forgetSheaf).obj K) P₀)
    p 0 p (add_zero _))) (limit.w (K.X p).obj ((a.app (op ⦋0⦌)).app d).op).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
