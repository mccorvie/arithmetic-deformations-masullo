module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_ChartFamilies
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_LimitComparison

/-!
# Prismatic sections on a marked family

Paper: Complete Theorem II.3.8.2.1, p. 208. Compute sections of the actual Adams pullback by one derived limit over charts and simplices.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

open CrystallineTower.Marked NerveRoos ChaoticNerve HodgeTateChart
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

variable {i j k : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ}
local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "u₀" a:arg => CategoryTheory.Functor.map (charts f) a
local notation "m₀" a:arg => move p N (u₀ a)
local notation "𝐏" => completedBP p N
local notation "B" => CompletedBase G p

local notation "Y" i:arg => adamsOver p N (IsAffineOpen.fromSpec (DiagonalChart.affine (C i)) ≫ f)

open Masullo.ADIV.Interpolation.HodgeTateSpectral _root_.Masullo.ADIV.PrimeComparison.CechCochains DerivedCategory

/-- The prismatic section diagram is the diagram of alternating cochains of the
marked Adams diagonals, in the derived category of modules on the index category. -/
theorem markedModels :
    Nonempty (Plus.ι.obj (sectionDiagram (𝐏) (targets p f N)) ≅
      largeObject B (cofaceModels (charts f ⋙ M.charts))) := by
  obtain ⟨a⟩ := (chartFamily M).coherent
  obtain ⟨b⟩ := comparison (charts f) (evaluation M) (evaluate_quasiIso M)
  exact ⟨a ≪≫ b⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The actual prismatic complex
of the Adams pullback is computed by the marked diagrams, including their
restrictions. The isomorphism is asserted here without a claim of uniqueness. -/
theorem markedSections :
    Nonempty (RGammaDelta (𝐏) (adamsOver p N f) ≅
      (ModuleCat.uliftFunctor.{u + 1,u} B).mapDerivedCategory.obj
        (derivedRow (M.algebras ⋙ forgetMod B))) := by
  let e : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ≌ DiagonalChart f :=
    (opOpEquivalence (AsSmall.{u + 1} (DiagonalChart f))).trans AsSmall.equiv.symm
  obtain ⟨a⟩ := limitModel B e M.charts (sectionDiagram (𝐏) (targets p f N)) (markedModels M)
  exact ⟨sections p f N ≪≫ a⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
