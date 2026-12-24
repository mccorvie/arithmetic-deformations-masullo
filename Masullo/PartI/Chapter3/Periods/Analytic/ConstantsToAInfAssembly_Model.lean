module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Arrow
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Reduction

/-!
# The integral comparison morphism on the generic fibre
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open DerivedCategory.Plus
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers levelLex levelRex

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "R" => (ULift ℤ_[l.val] : Type 1)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "W" => periodTower S l.val F a (modelWittBase c D)


/-- Paper: BMS Theorem 5.7, p. 47. Derived limit of étale cohomology
of the constant sheaves with coefficients in ℤ/pᵏ. -/
@[expose] def etaleLimit : DerivedCategory (ModuleCat.{1} R) :=
  letI := finiteLimits (rigid_analytic D)
  ι.obj ((RlimModules R).obj ((derivedSections (levelwise (global S R))).obj (constantTower S l.val)))

/-- Derived limit on the Witt side, before identifying it with the
sections of the derived completion. -/
@[expose] def wittLimit : DerivedCategory (ModuleCat.{1} A) :=
  letI := finiteLimits (rigid_analytic D)
  ι.obj ((RlimModules A).obj ((derivedSections (levelwise (directImage S A ⋙ global S A))).obj W))

/-- The adjoint of the finite constants after taking their derived limit. -/
@[expose] def limitComparison : (extendConstants c).obj (etaleLimit c D) ⟶ wittLimit c D :=
  letI := finiteLimits (rigid_analytic D)
  adjointLimit (liftedScalars c) (liftedScalars_flat c)
    (sectionsArrow S l.val F a (modelWittBase c D) (liftedScalars c) (liftedScalars_flat c))

/-- Identify the limit of the cohomologies of Witt vectors with the
cohomology of the named completed period complex. -/
def targetIso : wittLimit c D ≅ (RΓ T A).obj (formalPeriodComplex c D) := by
  letI := finiteLimits (rigid_analytic D)
  let : (lim : (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let H : DerivedCategory.Plus (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤
      DerivedCategory (ModuleCat.{1} A) := lim.rightDerivedFunctorPlus ⋙ ι ⋙ RΓ T A
  exact (sectionsLimit T A (terminal_image S)).app W ≪≫
    H.mapIso (modelReduction c D).symm ≪≫ (RΓ T A).mapIso (eqToIso (period_eq c D).symm)

/-- Paper: BMS Theorem 5.7, p. 47. The canonical morphism from the
derived scalar extension of p-adic étale cohomology to the pro-étale
cohomology of the completed period sheaf. -/
@[expose] def canonicalArrow :
    (extendConstants c).obj (etaleLimit c D) ⟶ (RΓ T A).obj (formalPeriodComplex c D) :=
  limitComparison c D ≫ (targetIso c D).hom

/-- Defining factorization of `(targetIso c D).inv`. -/
theorem targetIso_inv_eq :
    letI := finiteLimits (rigid_analytic D)
    letI : (lim : (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    let H : DerivedCategory.Plus (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤
        DerivedCategory (ModuleCat.{1} A) := lim.rightDerivedFunctorPlus ⋙ ι ⋙ RΓ T A
    (targetIso c D).inv =
      (RΓ T A).map (eqToHom (period_eq c D)) ≫ H.map (modelReduction c D).hom ≫
        ((sectionsLimit T A (terminal_image S)).app W).inv := by
  let := finiteLimits (rigid_analytic D)
  let : (lim : (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Category.assoc _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
