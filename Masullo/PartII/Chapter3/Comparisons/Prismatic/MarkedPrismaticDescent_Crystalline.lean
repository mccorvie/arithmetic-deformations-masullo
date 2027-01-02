module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_TwistedFibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections

/-!
# The second equivalence of the crystalline comparison

Paper: Complete Theorem II.3.8.2.1, p. 208. This gives existence for arbitrary smooth schemes over the reduced base. Compatibility with Frobenius, multiplication and the identification of a canonical arrow are separate questions.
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

open Crystalline
attribute [local instance] crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} {N : Normalization G} (M : MarkedFamily p N f)

open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π₀" => crystallineProjection p N
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))

local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))

/-- The reduced chart diagram may be computed with the same injective resolution
as the comparison with the crystalline tower. -/
theorem markedTwistSections (K : InjectiveResolution M.fibreModules) :
    Nonempty (RGammaDelta 𝐐 𝐓 ≅ M.sections K) := by
  obtain ⟨a⟩ := markedTwist M
  obtain ⟨b⟩ := derivedRow_resolution M.fibreModules K
  exact ⟨a ≪≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso b⟩

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The second equivalence in
(II.3.8.2.3), from the prismatic cohomology of the Frobenius twist to
crystalline cohomology of the untwisted fibre, as objects of D(S). -/
theorem globalCrystallineComparison :
    Nonempty (RGammaDelta 𝐐 𝐓 ≅
      @crystallineSections p S _ Iₚ γ _ special (crystallineBaseAlgebra p N)
        (Ideal.mem_span_singleton_self _)) := by
  obtain ⟨M⟩ := markedFamily_nonempty p N f
  obtain ⟨a⟩ := markedTwistSections M M.fibreResolution
  obtain ⟨b⟩ := M.sections_crystalline_nonempty
  exact ⟨a ≪≫ b⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
