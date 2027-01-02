module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricSigma
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings

/-! Geometric Frobenius for the positive precision thickenings of the diagonal. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial
attribute [local instance] crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (C : DiagonalChart f) (a n : ℕ)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (Ideal.span {(p.val : S)})) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Q" => finitePDQuotient p N (n+1) (ordinaryPDAlgebra C a)
local notation "index" => (op n, C, ⦋a⦌)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A divided power endomorphism of
the positive precision quotient with the specified action on the augmentation
and on scalars gives a lift on the corresponding chart thickening. -/
@[expose] def levelGeometricLift {σ : S →+* S} (hσ : (γ).IsDPMorphism (γ) σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) (φ : Q →+* Q)
    (hdp : (levelPowers p N C a n).IsDPMorphism (levelPowers p N C a n) φ)
    (hc : ∀ x, levelAugmentation p N C a n (φ x) = levelAugmentation p N C a n x ^ p.val)
    (hb : ∀ d, φ (baseMap p N C a n d) = baseMap p N C a n (σ d)) :
    letI := crystallineBaseAlgebra p N
    GeometricLift (geometricSituation p γ special σ hσ h) ((family p N f).object index) :=
  letI := crystallineBaseAlgebra p N
  affineLift (σ := σ) (family p N f) index hσ h (levelAugmentation p N C a n)
    (ker_levelAugmentation p N C a n) φ hdp hc hb

/-- Under the chart identification of sections, geometric pullback is the
original endomorphism on the ordinary quotient. -/
theorem levelGeometricLift_sections {σ : S →+* S} (hσ : (γ).IsDPMorphism (γ) σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) (φ : Q →+* Q)
    (hdp : (levelPowers p N C a n).IsDPMorphism (levelPowers p N C a n) φ)
    (hc : ∀ x, levelAugmentation p N C a n (φ x) = levelAugmentation p N C a n x ^ p.val)
    (hb : ∀ d, φ (baseMap p N C a n d) = baseMap p N C a n (σ d)) (x : Q) :
    letI := crystallineBaseAlgebra p N
    (GlobalCrystallineSituation.structureSheaf (site p γ special)).map
        (levelGeometricLift p N C a n (σ := σ) hσ h φ hdp hc hb).hom.op
        ((family p N f).structureIso.hom.app index x) =
      (family p N f).structureIso.hom.app index (φ x) :=
  letI := crystallineBaseAlgebra p N
  affineLift_sections (σ := σ) (family p N f) index hσ h (levelAugmentation p N C a n)
    (ker_levelAugmentation p N C a n) φ hdp hc hb x

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
