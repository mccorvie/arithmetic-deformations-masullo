module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Cochains
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Target

/-!
# Inflation is invertible after décalage

Paper: Complete I.3.5.3.1, pp. 102–103. Only the original frame is used in the weight calculation. An enlarged target needs p-completeness, and the almost comparison of the two augmentations supplies the remaining condition on the actual inflation.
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

local instance limitsInflationDecalage : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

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


local notation "u₀" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex (largeMod (Ainf c)) (ComplexShape.up ℕ))
  (frameInflate c F s)
local notation "κ" => CategoryTheory.Functor.map Q (extendMap u₀ embeddingUpNat)


theorem large_inflation (ha : ha₀) :
    IsIso ((moduleLEta (periodMu c)).map κ) := by
  let K := (C₀).extend embeddingUpNat
  let e := inflationRaise (Ainf c) C₀
  refine Coefficient.isIso_of_smallSource K e q
    (fun n => fractionalCharacter c n - (1 : WittVector q T))
    (periodMu c).down (fraction_rec c) ?_ κ
    (frameModMu c F).1 (frameModMu c F).2 (enlarged_large_complete c F s)
    (almost_inflation c F s ha)
  exact ⟨_, (dividedXi_mul c 0).symm.trans (mul_comm _ _)⟩

private theorem transportInflation (BaseRing : Type) [CommRing BaseRing] (μ : LargeRing BaseRing)
    {Source : DerivedCategory (ModuleCat.{1} BaseRing)}
    {Raised Target : DerivedCategory (ModuleCat.{1} (LargeRing BaseRing))}
    (e : Source ≅ (ModuleCat.restrictScalars.{1} (largeUp BaseRing)).mapDerivedCategory.obj Raised)
    (g : Raised ⟶ Target) (hi : IsIso ((moduleLEta μ).map g)) :
    IsIso ((largeModuleLEta BaseRing (largeDown BaseRing μ)).map
      (e.hom ≫ (ModuleCat.restrictScalars.{1} (largeUp BaseRing)).mapDerivedCategory.map g)) := by
  rw [Functor.map_comp, isIso_comp_left_iff]
  let Φ := (ModuleCat.restrictScalars.{1} (largeUp BaseRing)).mapDerivedCategory
  have hv : IsIso ((moduleLEta μ ⋙ Φ).map g) := Φ.map_isIso ((moduleLEta μ).map g)
  exact (NatIso.isIso_map_iff (largeModuleLEtaIso BaseRing μ) g).mpr hv

/-- The inflation on the named continuous complexes, in the module
universe used in the definition of the two comparison arrows. -/
theorem inflation_eta (ha : ha₀) :
    IsIso ((largeModuleLEta (Ainf c) (periodMu c).down).map
      ((liftComplex (Ainf c)).map (frameInflate c F s))) := by
  let η := largeModuleLEta (Ainf c) (periodMu c).down
  let i := PeriodCech.liftCochains (Ainf c) C₁
  refine (isIso_comp_right_iff _ (η.map i.hom)).mp ?_
  erw [← η.map_comp, PeriodCech.liftCochains_natural (Ainf c) (frameInflate c F s)]
  exact transportInflation (Ainf c) (periodMu c) (PeriodCech.liftCochains (Ainf c) C₀)
    κ (large_inflation c F s ha)


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
