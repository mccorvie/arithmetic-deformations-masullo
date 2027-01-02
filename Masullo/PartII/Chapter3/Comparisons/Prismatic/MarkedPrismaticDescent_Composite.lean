module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Crystalline

/-!
# The primewise composite

Paper: Complete Theorem II.3.8.2.1, p. 208. The base-change equivalence is composed with the comparison on arbitrary smooth schemes. This asserts existence at the level of objects in D(S).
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


open Crystalline Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] crystallineBaseFactPrime

variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "IB" => Ideal.map (toCompletedBase J.prism p) J.prism.I
local notation "S" => B ⧸ IB
local notation "π" => crystallineProjection p J.normalization
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase J.prism p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p J.normalization
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd (J.structureMap f) (Spec.map (CommRingCat.ofHom κ))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The composite of the two
equivalences in (II.3.8.2.3) for any smooth scheme over the given base. -/
theorem globalPrimewiseCrystalline [Smooth f] :
    Nonempty ((ext π).obj (KpB f N k p J) ≅
      @crystallineSections p S _ Iₚ γ _ special (crystallineBaseAlgebra p J.normalization)
        (Ideal.mem_span_singleton_self _)) := by
  let := instCocontinuous_of_bs_3_12 (π)
  have : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr inferInstance
  obtain ⟨a⟩ := globalCrystallineComparison (p := p) (N := J.normalization)
    (f := J.structureMap f)
  exact ⟨globalPrimewiseProjection p f N k J ≪≫ a⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
