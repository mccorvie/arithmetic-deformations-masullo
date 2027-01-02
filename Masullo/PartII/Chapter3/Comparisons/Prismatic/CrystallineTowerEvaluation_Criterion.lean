module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation

/-!
# The Čech–Alexander test for the actual PD thickenings

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. A single resolution and extension suffice in each precision. The criterion below is independent of the choice of both resolutions of the towers.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory


variable [Smooth f]
local notation "Charts" => chartEvaluation p N f

variable (p N f) in
/-- The strict Čech–Alexander comparison holds for one extension at precision n+1. -/
@[expose] def CechAt (n : ℕ) : Prop :=
  ∃ (L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))) (y : FibreExtension Charts n L),
    QuasiIso (cechAlexander y)

variable (J' : InjectiveResolution (pdPrecision p N f).positiveTower)
  (R : FibreResolution p N f)

/-- Evaluation on the actual PD thickenings, without auxiliary choices of frames or charts. -/
@[expose] def chartMap : fibreTower R ⟶ coherentPlus J' :=
  siteMap J' R Charts

theorem chartMapLevel_iff (n : ℕ) (H : InjectiveResolution (PD (n+1))) :
    IsIso (siteMapLevel J' R (chartMap J' R) n H) ↔ CechAt p N f n := by
  constructor
  · intro e
    let L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
        ModuleCat.restrictScalars (red (n+1))) := InjectiveResolution.of _
    obtain ⟨y⟩ := fibreExtension_nonempty Charts n L
    exact ⟨L, y, (siteMapLevel_isIso_iff J' R Charts n H L y).mp e⟩
  · rintro ⟨L, y, hy⟩
    exact (siteMapLevel_isIso_iff J' R Charts n H L y).mpr hy

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
