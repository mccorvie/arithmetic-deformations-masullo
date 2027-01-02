module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Identification

/-!
# Reading the span in normalized coordinates

Paper: Complete I.3.5.3.1, pp. 102–103. The change of the target is proved invertible independently of the Kummer comparison.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Scholze Masullo.Foundations
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
open TauCeti TauCeti.Perfectoid BEPeriods
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section
variable {R : Type} [CommRing R] {X A B Y : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Read a derived arrow using complexes mapping to its two endpoints. -/
@[expose] def readArrow (a : X ⟶ A) (u : Q.obj A ⟶ Q.obj B)
    (b : Y ⟶ B) (hb : QuasiIso b) : Q.obj X ⟶ Q.obj Y := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr hb
  exact Q.map a ≫ u ≫ inv (Q.map b)

theorem readArrow_eq (a : X ⟶ A) (u : Q.obj A ⟶ Q.obj B)
    (b : Y ⟶ B) (hb : QuasiIso b) (f : X ⟶ Y)
    (hf : Q.map a ≫ u = Q.map f ≫ Q.map b) :
    readArrow a u b hb = Q.map f := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr hb
  unfold readArrow
  rw [← Category.assoc, hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "Qb" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) E (framePolynomial (QBase.period c) F)
local notation "M" => levelModules N
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "PC" => @IntegralQPeriod.coefficients p _ c pp E (tests c F s)
local notation "PM" => levelModules (@IntegralQPeriod.coefficients p _ c pp E (tests c F s))
local notation "CC" => continuousCochains c b U
local notation "μ" => BEPeriods.parameter c

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "W₀" => WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ))
local notation "μ₀" => (WittVector.teichmuller (p : ℕ) (Cyclo.ε c) - 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "cmp" => IntegralQPeriod.comparison c F s

open Masullo.ADI.Scholze
local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e

/-- The strict algebra span in the two complexes of the integral comparison. -/
@[expose] def normalizedRoof :
    Q.obj (Xₙ) ⟶ Q.obj (etaObj (R := W₀) μ₀ (Yₙ)) :=
  readArrow (envelopePath c F) (periodRoof c F s)
    ((etaComplex (R := W₀) μ₀).map (powerPath c F s)) (powerPath_eta_quasiIso c F s)

theorem normalizedRoof_eq :
    normalizedRoof c F s = Q.map (IntegralLift.kummer c F s) :=
  readArrow_eq _ _ _ _ _ (periodRoof_kummer c F s)

end Masullo.Complete.EInfinity.BEDecalage.Residue
