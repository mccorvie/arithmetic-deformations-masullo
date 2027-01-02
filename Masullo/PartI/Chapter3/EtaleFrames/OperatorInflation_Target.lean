module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Completeness
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Site

/-!
# Derived p-completeness after adjoining extra units

Paper: Complete I.3.5.3.1, pp. 102–103. Use the larger tower's Witt algebra and the proved continuous Koszul comparison. This calculation does not require a splitting of the units or a choice of new coordinates.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsInflationTarget : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly FixedCech
open Masullo.Foundations.ChartSite.NormalizedLimit
open DerivedCategory HomologicalComplex ComplexShape

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "I" => integralPresheaf S Γ


local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => onNerves c F s
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
local notation "t" => NatTrans.app (refineCech J R u) M

open ModMuBypass ModMuBypass.Coefficient
local notation "T" => PreTilt 𝒪[Cyclo.C c] q
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q T))
local notation "ha₀" => AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)


open PeriodChart
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W₁" => WittVector q (PreTilt (Completed c b V) q)
local notation "C₀" => continuousCochains c b U
local notation "C₁" => continuousCochains c b V
local notation "C₂" => HomologicalComplex.extend (C₁) ComplexShape.embeddingUpNat
local notation "upC" => CategoryTheory.Functor.mapHomologicalComplex (largeMod (Ainf c)) (ComplexShape.up ℕ)


theorem enlarged_complete :
    completeCohomology (q : W₀) (Q.obj C₂) := by
  letI := (towerScalars c b V).toAlgebra
  have hi := JacksonLog.completeTarget c F s
  have hd : TauCeti.IsDerivedComplete (JacksonLog.periodIdeal c) W₁ :=
    TauCeti.IsDerivedComplete.of_isAdicComplete
  have hq : (q : W₀) ∈ JacksonLog.periodIdeal c := Ideal.subset_span (Set.mem_insert ..)
  have hw := hd.of_le ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  have := (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (towerCochainMap_quasiIso c b V)
  let e := asIso (Q.map (HomologicalComplex.extendMap (towerCochainMap c b V)
    ComplexShape.embeddingUpNat))
  exact Inflation.complete_of_koszul c (towerDiff c b V) (towerDiff_commute c b V) hw _ e

def inflationRaise (B : Type) [CommRing B] (K : CochainComplex (ModuleCat.{0} B) ℕ) :
    (Q (C := ModuleCat.{1} (LargeRing B))).obj
        ((((largeMod B).mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat) ≅
      Q.obj (((largeMod B).mapHomologicalComplex (.up ℤ)).obj (K.extend embeddingUpNat)) :=
  Q.mapIso (mapHomologicalComplexExtendIso (largeMod B) K embeddingUpNat)

theorem enlarged_large_complete :
    completeCohomology (q : LargeRing (Ainf c))
      (Q.obj (((upC).obj C₁).extend embeddingUpNat)) := by
  have h := Coefficient.complete_raise C₂
    (inflationRaise (Ainf c) C₁) (enlarged_complete c F s)
  rw [map_natCast] at h
  exact h


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
