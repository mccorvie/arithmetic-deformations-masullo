module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Charts

/-!
# Choice independence under crystalline base change

Paper: Complete Theorem II.3.8.2.1, p. 208. The first comparison respects the change of marked models, before and after extension of scalars.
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


private theorem map_change {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {Z K L : C} {Y : D} (α : Z ≅ K) (β : Z ≅ L) (e : K ≅ L) (he : α ≪≫ e = β)
    (a : F.obj K ≅ Y) (b : F.obj L ≅ Y)
    (h : F.map α.hom ≫ a.hom = F.map β.hom ≫ b.hom) :
    F.mapIso e ≪≫ b = a := by
  apply Iso.ext
  apply (cancel_epi (F.mapIso α).hom).mp
  rw [Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, ← Iso.trans_hom, he]
  exact h.symm

section Comparison

variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
local notation "𝐁" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π" => crystallineProjection p N

/-- Changing the model on the source of the first arrow has the prescribed
effect after crystalline base change. -/
theorem globalProjectionComparison_change
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K L : DerivedCategory (ModuleCat.{u+1} 𝐁)}
    (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K)
    (β : RGammaDelta 𝐏 (adamsOver p N f) ≅ L) (e : K ≅ L) (he : α ≪≫ e = β) :
    (ext π).mapIso e ≪≫ globalProjectionComparison p N f β =
      globalProjectionComparison p N f α :=
  map_change (ext π) α β e he (globalProjectionComparison p N f α)
    (globalProjectionComparison p N f β)
    ((globalProjectionComparison_factor p N f α).trans
      (globalProjectionComparison_factor p N f β).symm)

end Comparison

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

/-- Compute the first comparison using any marked system, including the
change of basis of the cochains on the system. -/
@[expose] def projectionOnCharts [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    (M : MarkedCharts f N k p J) :
    (ext π).obj ((total 𝐁).obj (chartAlgebra M)) ≅ RGammaDelta 𝐐 𝐓 := by
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  exact globalProjectionComparison p J.normalization f̂ (alphaCharts M)

theorem projectionOnCharts_transition [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    (M : MarkedCharts f N k₁ p J) (M' : MarkedCharts f N k₂ p J) :
    (ext π).mapIso (chartTransition M M') ≪≫ projectionOnCharts M' =
      projectionOnCharts M := by
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  exact globalProjectionComparison_change p J.normalization f̂ _ _ _
    (alphaCharts_transition M M')

theorem projectionOnCharts_iso [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {M : MarkedCharts f N k₁ p J} {M' : MarkedCharts f N k₂ p J} (ρ : M.test ≅ M'.test) :
    (ext π).mapIso ((total 𝐁).mapIso (chartAlgebraIso ρ)) ≪≫ projectionOnCharts M' =
      projectionOnCharts M := by
  rw [← chartTransition_eq ρ]
  exact projectionOnCharts_transition M M'

end Charts

end Masullo.ADIV.PrimeComparison.Prismatic
