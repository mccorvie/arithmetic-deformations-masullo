module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation_Sections

/-!
# Evaluation at finite precision

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The two directions of the actual chart comparison are mutually inverse at each positive precision.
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


local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
variable (J' : InjectiveResolution (pdPrecision p N f).positiveTower)
  (R : FibreResolution p N f)

private theorem cancel_triple {C : Type*} [Category* C] {a b c d : C}
    (e : a ≅ b) (f : b ≅ c) (g : c ≅ d) :
    (e.hom ≫ f.hom ≫ g.hom) ≫ (g.inv ≫ f.inv ≫ e.inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- The level map back to the site cancels the map given by the thickenings. -/
theorem chartComparison_cancel (h : ∀ n, CechAt p N f n) (n : ℕ)
    (H : InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    mapLevel J' R (chartComparison J' R h).hom n H ≫
      siteMapLevel J' R (chartMap J' R) n H = 𝟙 _ := by
  let := crystallineBaseAlgebra p N
  let e := (underlying ℕᵒᵖ (ModuleCat.{u+1} S)).mapIso (Plus.ι.mapIso (chartComparison J' R h))
  exact cancel_triple (pdLevelIso J' n H).symm (e.app (op n)) (siteLevelIso R n)

/-- The actual strict Čech–Alexander map at a level, in the normalization coming from any
extension of the given function map. -/
theorem chartComparison_cancel_strict (h : ∀ n, CechAt p N f n) (n : ℕ)
    (H : InjectiveResolution (PD (n+1)))
    {L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n L) :
    letI := crystallineBaseAlgebra p N
    mapLevel J' R (chartComparison J' R h).hom n H ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) L H).hom = 𝟙 _ := by
  let := crystallineBaseAlgebra p N
  rw [← siteMapLevel_eq J' R Charts n H L y]
  exact chartComparison_cancel J' R h n H

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
