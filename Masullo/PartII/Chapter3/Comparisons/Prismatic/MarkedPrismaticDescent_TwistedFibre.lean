module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_MarkedFibre

/-!
# Prismatic sections of the Frobenius twist

Paper: Complete Theorem II.3.8.2.1, p. 208. Use the geometric base-change map to identify the middle term with the marked Cartier fibre.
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

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The prismatic term of the
Frobenius twist computed by the reduced marked algebras over all charts and
simplices. The separate calculation of this limit by the crystalline tower is
required to identify it with crystalline cohomology. -/
theorem markedTwist :
    Nonempty (RGammaDelta 𝐐 𝐓 ≅
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
        (derivedRow (M.fibre ⋙ forgetMod S))) := by
  let := instCocontinuous_of_bs_3_12 (π₀)
  obtain ⟨a⟩ := markedFibre M
  let b := globalProjectionComparison p N f (Iso.refl (RGammaDelta 𝐏 (adamsOver p N f)))
  exact ⟨b.symm ≪≫ a⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
