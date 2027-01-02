module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation_Precision

/-!
# Marked crystalline sections and their maps

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The comparison on sections commutes with all label-preserving changes. At each level it is normalized by the strict Čech–Alexander map.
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

namespace MarkedFamily
variable {M M' : MarkedFamily p N f} (K : InjectiveResolution M.fibreModules)

theorem chartSections_natural (h : ∀ n, CechAt p N f n)
    {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    {K' : InjectiveResolution M'.fibreModules}
    (x : InjectiveResolution.Hom K K' (fibreModuleMap a)) :
    largeMap x ≫ (chartSections K' h).hom = (chartSections K h).hom :=
  crystallineIso_natural (standardChartResolution p N f) (standardFibreResolution p N f)
    K (chartComparison _ _ h) ha x

private theorem cancel_paste {C : Type*} [Category* C] {a b c d e : C}
    {u : a ⟶ b} {v : b ⟶ c} {l : a ⟶ d} {s : d ⟶ e} {r : e ⟶ c} {t : c ⟶ e}
    (h : u ≫ v = l ≫ s ≫ r) (k : r ≫ t = 𝟙 _) : u ≫ v ≫ t = l ≫ s := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, k, Category.comp_id]

/-- Evaluation of the comparison in every finite precision, with the actual extension of the
restriction of functions. This characterizes the direction of the level comparison. -/
theorem chartSections_precision (h : ∀ n, CechAt p N f n) (n : ℕ)
    (L : InjectiveResolution (M.quotientModules (n+1))) (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n T) :
    letI := crystallineBaseAlgebra p N
    (chartSections K h).hom ≫ leg p γ special n ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) T H).hom =
      M.sectionLeg n K L ≫ (res (red (n+1))).map (M.levelSectionIso n L H).hom := by
  let := crystallineBaseAlgebra p N
  let J' := standardChartResolution p N f
  let R := standardFibreResolution p N f
  exact cancel_paste (crystallineIso_leg J' R K (chartComparison J' R h) n L H)
    (chartComparison_cancel_strict J' R h n H y)

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
