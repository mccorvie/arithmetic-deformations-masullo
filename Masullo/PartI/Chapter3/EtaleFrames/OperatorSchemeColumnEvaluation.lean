module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumnValue
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumnRoof

/-!
# The ordinary Čech comparison at a terminal column

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the evaluated descent morphism with the
ordinary Čech map, using the same injective representative on the target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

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

local notation "E" => (Functor.obj (CategoryTheory.evaluation (Opposite D) V) (op d))
local notation "N₀" => (nerveAt P₀ d)
local notation "Γ" => (sheafToPresheaf J V ⋙ lim)

open GlobalComparison FormalLeg.PushComposition
attribute [local instance] ordinaryLimits ordinaryAdditive

variable {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (I : InjectiveModel X)
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "R" F:max => Functor.mapDerivedCategory F

variable (a : Augments P₀ T) (covering : CechCovering J T P₀) (M : Sheaf J (ModuleCat.{1} A))
    (g : (sing (Sheaf J (ModuleCat.{1} A))).obj M ⟶ I.complex)

local notation "resT" => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op T)

variable {U : C}
    (π : ∀ n : ℕ, Fin (n + 1) → (((nerveAt P₀ d).rightOp.obj ⦋n⦌).unop ⟶ U))

private theorem pack {B : Type*} [Category* B] {a b c d e f : B}
    {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d} {l : d ⟶ e} {m : e ⟶ f} {n : a ⟶ f}
    (h : i ≫ j ≫ k ≫ l ≫ m = n) : (i ≫ j ≫ k ≫ l) ≫ m = n := by
  rw [Category.assoc, Category.assoc, Category.assoc, h]

private theorem column_descent
    (hp : ∀ n, IsPower (π n)) (hd : faces (N₀).rightOp π) (hu : J.CoversTop (fun _ : Unit => U)) :
    Q.map (mapChains E (nerveModules M.obj P₀)).hom ≫
      (φ E).inv.app (cochains M.obj P₀) ≫
      (R E).map (Q.map (toNerve P₀ (presheafLift g)) ≫ (descent I a covering).inv) =
    letI := I.isKInjective
    (fromCech (N₀).rightOp π J A hp hd hu M ≫
      (RΓ J A).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g) ≫
      (eqToIso (RΓ_def J A)).hom.app _ ≫ (injectiveComputation (Γ) I.complex).inv) ≫
      Q.map ((NatTrans.mapHomologicalComplex (projection (J := J) (A := A) (T.obj d)) (up ℤ)).app I.complex) ≫
      (φ E).inv.app (complexSections I.presheaves T) := by
  have := I.isKInjective
  have := I.injective
  let l := (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g
  let z := fromCech (N₀).rightOp π J A hp hd hu M ≫ (RΓ J A).map l ≫
    (eqToIso (RΓ_def J A)).hom.app _ ≫ (injectiveComputation (Γ) I.complex).inv
  exact compareColumn E (toNerve P₀ (presheafLift g))
    (edge ((evaluateSingle N₀ M.obj).hom ≫ (evaluate N₀ A).map (presheafLift g)))
    (nerveToTotal I.presheaves a.app a.naturality) (descent I a covering) rfl
    (mapChains E (nerveModules M.obj P₀)).hom (totalAcross E (nerveSections I.presheaves P₀))
    _ _ z (edge_column P₀ d g) (row_column d a I.complex)
    (pack (fromCech_total J N₀ A π hp hd hu M g))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A column whose base is terminal
computes the original Čech map with the prescribed analytic resolution. -/
theorem column_calculation (ht : IsTerminal (T.obj d))
    (hp : ∀ n, IsPower (π n)) (hd : faces (N₀).rightOp π) (hu : J.CoversTop (fun _ : Unit => U)) :
    Q.map (mapChains E (nerveModules M.obj P₀)).hom ≫
      (φ E).inv.app (cochains M.obj P₀) ≫
      (R E).map (mapToSections I a covering (presheafLift g)) ≫
      (Functor.mapDerivedCategoryCompIso (resT) E).hom.app _ =
    fromCech (N₀).rightOp π J A hp hd hu M ≫
      (RΓ J A).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map g ≫ I.iso.hom) ≫
      (terminalProjection J A ht).hom.app X := by
  have e := column_descent d I a covering M g π hp hd hu
  unfold mapToSections
  erw [← Category.assoc (Q.map (toNerve P₀ (presheafLift g))) (descent I a covering).inv, (R E).map_comp _ (sections I T).hom,
    Category.assoc ((R E).map _) ((R E).map (sections I T).hom),
    ← Category.assoc ((φ E).inv.app _), reassoc_of% e]
  have := I.isKInjective
  have r := factor_comp_value (resT) E I.presheaves (CoverRows.values forgetSheaf I).hom
  erw [Category.assoc _ _ ((R E).map (sections I T).hom ≫ _),
    Category.assoc ((RΓ J A).map _), Category.assoc ((eqToIso (RΓ_def J A)).hom.app _),
    Category.assoc (injectiveComputation (Γ) I.complex).inv,
    Category.assoc (Q.map ((NatTrans.mapHomologicalComplex (projection (J := J) (A := A) (T.obj d)) (up ℤ)).app I.complex)),
    r, projection_value I ht, ← (RΓ J A).map_comp_assoc, Category.assoc _ (Q.map g) I.iso.hom]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
