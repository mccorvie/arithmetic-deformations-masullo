module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedPresentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTwistedFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCharts_Lifts

/-!
# Frobenius on the canonical comparison from the twisted special fibre
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory TauCeti
open Masullo.Foundations.PrismaticSite Prismatic
open CrystallineTower CrystallineTower.Marked CrystallineTower.CechClosureAbelian
open MarkedDescent MarkedDescent.StringMaps
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)
  (K : InjectiveResolution M.fibreModules)

local notation "𝐐" => crystallineBP p N
local notation "Y" => MarkedFamily.twistedTarget f p N
local notation "σ" => basePhi p N
local notation "Δ" => StringMaps.action 𝐐 Y σ (crystalline_phi p N)

/-- The Frobenius square for every marked presentation, prior to passage
to the crystalline site. -/
theorem presentation_frobenius :
    (markedPresentation M K).hom ≫ largeProjection σ M.fibreModulePhi K K =
      (Δ) ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (markedPresentation M K).hom := by
  have h := twisted_model_phi M K
  erw [twisted_model] at h
  exact h

/-- Paper: Complete II.3.8.2.1, p. 208. The second comparison in (II.3.8.2.3)
intertwines Frobenius provided the geometric comparison on the marked fibre
does. The domain action is deltaFrob transported by crystalline_phi. -/
theorem canonicalComparison_frobenius
    (geom : (canonicalCrystallineIso K).hom ≫ chartCrystallineAction p N f =
      largeProjection σ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (canonicalCrystallineIso K).hom) :
    (canonicalComparison p N f).hom ≫ chartCrystallineAction p N f =
      (Δ) ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (canonicalComparison p N f).hom := by
  rw [canonicalComparison_eq M K]
  change ((markedPresentation M K).hom ≫ (canonicalCrystallineIso K).hom) ≫ _ =
    (Δ) ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
      ((markedPresentation M K).hom ≫ (canonicalCrystallineIso K).hom)
  erw [Category.assoc, geom, ← Category.assoc, presentation_frobenius, Category.assoc,
    ← Functor.map_comp]
  rfl

end Masullo.ADIV.PrimeComparison.CanonicalComparison
