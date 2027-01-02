module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings

/-!
# Evaluation on the canonical PD thickenings

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The small crystalline site and its actual affine thickenings supply the input of the comparison of towers. No acyclicity of the Čech–Alexander augmentation is assumed in this construction.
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

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Use the affine spectra of the ordinary
PD envelopes at every positive precision on every chart and simplex to evaluate sections. -/
@[expose] def chartEvaluation [Smooth f] : ChartEvaluation p N f where
  thickenings := ChartThickening.thickenings p N f
  affine x := by
    change IsAffine (Spec (CommRingCat.of ((ChartThickening.levelRings p N f).obj x)))
    infer_instance
  functionsIso := ChartThickening.functionTowerIso p N f

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
