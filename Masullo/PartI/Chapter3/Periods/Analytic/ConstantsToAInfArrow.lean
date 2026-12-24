module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Limit
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Localization

/-!
# Constants and the integral period sheaf

Paper: Complete I.3.5.3.2, p. 103 and BMS Theorem 5.7. The maps on the
generic fibre use the structural scalars of the model. The finite Witt
tower and the Koszul tower of the ordinary period module are kept separate.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open ProEtale TauCeti AnalyticSite Analytification AnalyticEtale
open AlgebraicGeometry (Scheme Spec)
open CochainComplex.DerivedExtensionScalars
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard enoughSheaves enoughTowers enoughModuleTowers
  Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

local notation "A" => (ULift (Ainf c) : Type 1)

section

variable {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)

local notation "S" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "F" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "G" => (Functor.op (toAdic (ModelCover.rigid D)) ⋙ adicPlus)

/-- The period-ring action on the Witt tower of the actual model. -/
@[expose] def modelWittBase :
    letI := finiteLimits (rigid_analytic D)
    (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf l.val F).obj :=
  letI := finiteLimits (rigid_analytic D)
  wittBase S G c (analyticScalars c (Specialization.scalars D) (rigid_analytic D))

/-- The base scalar homomorphism defining the Witt action is compatible
with pullback of integral functions along proper model morphisms. -/
theorem modelWittBase_pullback [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    letI := finiteLimits (rigid_analytic D)
    wittBase S G c (analyticScalars c
      ((adicPlus.map (D.map E .formal f hf).op).hom.comp (Specialization.scalars E))
      (rigid_analytic D)) = modelWittBase c D := by
  let := finiteLimits (rigid_analytic D)
  rw [Specialization.scalars_natural D E f hf]
  rfl

/-- Paper: BMS Theorem 5.7. The comparison with scalars extended at finite
precision, then passed to the derived inverse limit on the analytic fibre. -/
@[expose] def modelExtendedLimitArrow :
    letI := finiteLimits (rigid_analytic D)
    (RlimModules A).obj ((derivedSections (levelwise (global S A))).obj
      (extendedTower S l.val (liftedScalars c))) ⟶
    (RlimModules A).obj ((derivedSections
      (levelwise (directImage S A) ⋙ levelwise (global S A))).obj
      (periodTower S l.val F a (modelWittBase c D))) :=
  letI := finiteLimits (rigid_analytic D)
  extendedLimitArrow S l.val F a (modelWittBase c D) (liftedScalars c)

end

/-- Paper: BMS Theorem 5.7. Localization for the lifted coefficient ring
used in the analytic comparison. Any map with Witt-annihilated cone
cohomology becomes an isomorphism after extension to Ainf[1/μ]. -/
theorem period_invertMu_of_witt_annihilation
    (T : Triangle (DerivedCategory (ModuleCat.{1} A))) (hT : T ∈ distTriang _)
    (h : ∀ i : ℤ, ∀ x : A,
      (∀ n, ¬ IsUnit ((show WittVector l.val (PreTilt 𝒪[c.C] l.val) from x.down).coeff n)) →
      ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{1} A) i).obj T.obj₃, x • m = 0) :
    IsIso ((totalDerivedExtensionScalars.{1,1,1}
      (algebraMap A (Localization.Away (periodMu c)))).functor.map T.mor₁) :=
  isIso_of_cone_annihilator (periodMu c)
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (periodMu c)) (periodMu c))
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers (periodMu c))))
    T hT (fun i => h i (periodMu c) (mu_coeff_nonunit c.ε c.roots.1))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
