module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerEvaluation_Tower

/-!
# The comparison from marked sections to the actual crystalline site

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Keep the map of towers fixed by evaluation on ordinary PD thickenings. The only descent hypothesis at this stage is the finite Čech–Alexander comparison.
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
/-- Use the same structure-sheaf resolution as for the crystalline limit theorem. -/
@[expose] def standardFibreResolution : FibreResolution p N f :=
  letI := crystallineBaseAlgebra p N
  resolution p γ special

variable (p N f) in
/-- A resolution of the positive tower of PD quotients. -/
@[expose] def standardChartResolution :
    InjectiveResolution (pdPrecision p N f).positiveTower := InjectiveResolution.of _

variable [Smooth f]
local notation "Charts" => chartEvaluation p N f


/-- One good extension of the evaluation map forces every extension at this precision to be a
quasi-isomorphism. -/
theorem CechAt.quasiIso {n : ℕ} (h : CechAt p N f n)
    {L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n L) :
    QuasiIso (cechAlexander y) := by
  let J' := standardChartResolution p N f
  let R := standardFibreResolution p N f
  let H : InjectiveResolution (PD (n+1)) := InjectiveResolution.of _
  exact (siteMapLevel_isIso_iff J' R Charts n H L y).mp ((chartMapLevel_iff J' R n H).mpr h)

namespace MarkedFamily
variable {M M' : MarkedFamily p N f} (K : InjectiveResolution M.fibreModules)

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The canonical comparison from the derived
sections of a marked family to crystalline sections, conditional on finite Čech descent. -/
@[expose] def chartSections (h : ∀ n, CechAt p N f n) :
    letI := crystallineBaseAlgebra p N
    M.sections K ≅ crystallineSections p γ special (Ideal.mem_span_singleton_self _) :=
  crystallineIso (standardChartResolution p N f) (standardFibreResolution p N f)
    K (chartComparison _ _ h)

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
