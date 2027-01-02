module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Undivided
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# The integral comparison on the normalized site model

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Use the proved equivalence
between the pair model and the functorial model of décalage. The source is actual q-crystalline
cohomology, and the target is décalage of the enlarged continuous complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open CategoryTheory.Limits Masullo.ADI.Scholze IntegralQPeriod
open PeriodChart Masullo.Foundations.ChartSite
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt B q)
local notation "P" => framePolynomial (QBase.period c) F
local notation "ι" => towerScalars c b U

open scoped Simplicial
open NormalizedLimit
variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "V" n:max => (d.env ⦋n⦌)
local notation "M" => levelModules (smallNerve Qb E P)
local notation "CC" => continuousCochains c b U
local notation "H" k:max => (Fin k → G)

attribute [local instance] HasDerivedCategory.standard

open DerivedCategory GlobalComparison

local notation "e" => ComplexShape.embeddingUpNat

theorem toNormalized_isIso : IsIso (toNormalized c F) := by
  have hi := smallRes_isIso Qb E P
  unfold toNormalized
  exact IsIso.comp_isIso' hi (normalizationLimit (smallNerve Qb E P)).isIso_inv

section
variable {R : Type} [CommRing R] (x : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- The comparison from the actual pair model to derived décalage,
in the universe of the site. -/
@[expose] def raisePair :
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj (etaObj x K)) ≅
      (largeModuleLEta R x).obj
        ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj K)) :=
  (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.mapIso
    ((moduleLEtaResolve x ≪≫ moduleLEtaFactors x).app K).symm ≪≫ liftDecalage x K

end

/-- The integral map to décalage of continuous cochains, for the whole list of units. -/
@[expose] def toContinuousEta :
    (qSections Qb).obj E ⟶ (largeModuleLEta W₀ μ).obj ((liftComplex W₀).obj CC) :=
  toNormalized c F ≫
    (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map (Q.map (kummer c F s)) ≫
    (raisePair μ ((CC).extend e)).hom

theorem toContinuousEta_isIso (h : QuasiIso (kummer c F s)) :
    IsIso (toContinuousEta c F s) := by
  have hi : IsIso (Q.map (kummer c F s)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr h
  let liftD := (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory
  have hj : IsIso (liftD.map (Q.map (kummer c F s))) :=
    @Functor.map_isIso _ _ _ _ _ _ liftD _ hi
  exact IsIso.comp_isIso' (toNormalized_isIso c F)
    (IsIso.comp_isIso' hj (raisePair μ ((CC).extend e)).isIso_hom)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
