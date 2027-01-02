module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation_Criterion

/-!
# A necessary and sufficient test for crystalline descent

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The comparison is fixed by evaluation before its invertibility is tested. The test on each precision needs just one extension.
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

variable (J' : InjectiveResolution (pdPrecision p N f).positiveTower)
  (R : FibreResolution p N f)

theorem chartMapLevel_isIso_of_isIso (h : IsIso (chartMap J' R)) (n : ℕ)
    (H : InjectiveResolution (PD (n+1))) :
    IsIso (siteMapLevel J' R (chartMap J' R) n H) := by
  let := crystallineBaseAlgebra p N
  let e := (underlying ℕᵒᵖ (ModuleCat.{u+1} S)).mapIso (Plus.ι.mapIso (asIso (chartMap J' R)))
  exact ((siteLevelIso R n).symm ≪≫ e.app (op n) ≪≫ pdLevelIso J' n H).isIso_hom

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The map of towers obtained from the actual
PD thickenings is an isomorphism exactly when the Čech–Alexander test holds at each level. -/
theorem chartMap_isIso_iff : IsIso (chartMap J' R) ↔ ∀ n, CechAt p N f n := by
  let H : ∀ n : ℕ, InjectiveResolution (PD (n+1)) := fun _ => InjectiveResolution.of _
  exact ⟨fun h n => (chartMapLevel_iff J' R n (H n)).mp
    (chartMapLevel_isIso_of_isIso J' R h n (H n)), fun h =>
      isIso_of_siteMapLevel J' R (chartMap J' R) H
        fun n => (chartMapLevel_iff J' R n (H n)).mpr (h n)⟩

/-- From the finite Čech–Alexander tests to an isomorphism of towers. -/
@[expose] def chartComparison (h : ∀ n, CechAt p N f n) : coherentPlus J' ≅ fibreTower R :=
  letI := (chartMap_isIso_iff J' R).mpr h
  (asIso (chartMap J' R)).symm

theorem chartComparison_inv (h : ∀ n, CechAt p N f n) :
    (chartComparison J' R h).inv = chartMap J' R := rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
