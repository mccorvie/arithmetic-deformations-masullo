module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Kummer

/-!
# Agreement with direct evaluation before division

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. The unscaled map is exactly the
composite already used to compare the q-crystalline and continuous cochain complexes.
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

open AlgebraicTopology DerivedCategory

private theorem through {A : Type} [CommRing A]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} A} (f : X ⟶ Y)
    {L : CochainComplex (ModuleCat.{0} A) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ L)
    (z : (alternatingCofaceMapComplex _).obj (levelModules X) ⟶ L)
    (h : (alternatingCofaceMapComplex _).map (nerveModulesMap f) ≫ a = z) :
    nerveTotalMap f ≫ (normalizationLimit Y).inv ≫
        (liftComplex A).map (inclusion (levelModules Y) ≫ a) =
      (normalizationLimit X).inv ≫ (liftComplex A).map (inclusion (levelModules X) ≫ z) := by
  apply (cancel_epi (normalizationLimit X).hom).mp
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, ← normalizationLimit_natural,
    Category.assoc, Iso.hom_inv_id_assoc, liftNormalizedMap, ← Functor.map_comp,
    ← Category.assoc, inclusion_natural, Category.assoc, h]


/-- The normalized envelope model of the q-crystalline source. -/
@[expose] def toNormalized :
    (qSections Qb).obj E ⟶ (liftComplex W₀).obj (normComplex M) :=
  smallRes Qb E P ≫ (normalizationLimit (smallNerve Qb E P)).inv

theorem direct_eq :
    directContinuous c F s = toNormalized c F ≫
      (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory.map (Q.map (underlying c F s)) := by
  unfold directContinuous toNormalized
  erw [← toNerve_fac c F s, Category.assoc, nerveToContinuous_eq,
    through _ _ _ (evaluationComplex_fac c F s), ← Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
