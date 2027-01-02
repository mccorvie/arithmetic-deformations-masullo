module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionChoices
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence

/-!
# The chosen primewise projection under changes of presentation

Paper: Complete Theorem II.3.8.2.1, p. 208. The induced identifications on the reduced source are the maps of marked cochains from the primewise comparison.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open ProjectionBC ProjectionDescent
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard descentFactPrime

universe u

section Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : AllOrders.Normalized G}
  {k k₁ k₂ : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N}

local notation "𝐁" => CompletedBase J.prism p
local notation "𝐏" => completedBP p J.normalization
local notation "𝐐" => crystallineBP p J.normalization
local notation "π" => crystallineProjection p J.normalization
local notation "f̂" => J.structureMap f
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p J.normalization)
  (pullback.snd f̂ (Spec.map (CommRingCat.ofHom (ordinaryResidue p J.prism))))

variable (p f N k J) in
/-- The comparison obtained on the chosen charts recovers the named first map. -/
theorem chosen_projection [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)] :
    projectionOnCharts (markedCharts f N k p J) =
      globalPrimewiseProjection p f N k J := by
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  have h := congrArg (globalProjectionComparison p J.normalization f̂)
    (alphaCharts_markedCharts f N k p J)
  refine h.trans <| Iso.ext ?_
  exact (globalProjectionComparison_hom p J.normalization f̂ (adamsAlphaB f N k p J)).trans
    (globalPrimewiseProjection_hom p f N k J).symm

variable (p f N k J) in
/-- The reduced source is identified with the cochains from any other
system of marked charts. The result is independent of the chosen isomorphism. -/
theorem globalPrimewiseProjection_charts [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    (M : MarkedCharts f N k₁ p J) (ρ : (markedCharts f N k p J).test ≅ M.test) :
    (ext π).mapIso ((total 𝐁).mapIso (chartAlgebraIso ρ)) ≪≫ projectionOnCharts M =
      globalPrimewiseProjection p f N k J :=
  (projectionOnCharts_iso ρ).trans (chosen_projection (p := p) (k := k) (J := J) (f := f))

variable (p f N J k₁ k₂) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Independence of the first map
from the choice of fractions under the identification of the marked cochains. -/
theorem globalPrimewiseProjection_fractions [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)] :
    (ext π).mapIso (chartTransition (markedCharts f N k₁ p J) (markedCharts f N k₂ p J)) ≪≫
      globalPrimewiseProjection p f N k₂ J = globalPrimewiseProjection p f N k₁ J := by
  rw [← chosen_projection, ← chosen_projection]
  exact projectionOnCharts_transition _ _

end Charts

/-- The normalized joint completion is unique. The same identification
carries the entire first comparison, including both endpoints. -/
theorem globalPrimewiseProjection_joint (p : Nat.Primes)
    {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
    (k : AllOrders.Choice) (J J₁ : JointCompletion N) [Smooth f] :
    letI := instCocontinuous_of_bs_3_12 (crystallineProjection p J.normalization)
    letI := instCocontinuous_of_bs_3_12 (crystallineProjection p J₁.normalization)
    HEq (globalPrimewiseProjection p f N k J) (globalPrimewiseProjection p f N k J₁) := by
  obtain rfl := jointCompletion_unique J J₁
  exact HEq.rfl

end Masullo.ADIV.PrimeComparison.Prismatic
