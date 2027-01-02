module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Restriction

/-!
# Coherent affine targets for prismatic descent

Paper: Complete Theorem II.3.8.2.1, p. 208. Each chart restriction comes from the actual pullback along the corresponding map on spectra.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

variable {i j k : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ}
local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "u₀" a:arg => CategoryTheory.Functor.map (charts f) a
local notation "m₀" a:arg => move p N (u₀ a)
local notation "𝐏" => completedBP p N
local notation "B" => CompletedBase G p

theorem move_id (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    m₀ (𝟙 i) = 𝟙 _ := by
  apply (cancel_mono (asSpectrum p N i).hom).mp
  refine (asSpectrum_natural p N (𝟙 i)).trans ?_
  rw [(targets p f N).map_id, Category.id_comp]
  exact Category.comp_id _

theorem move_comp (a : i ⟶ j) (b : j ⟶ k) :
    m₀ (a ≫ b) = m₀ b ≫ m₀ a := by
  apply (cancel_mono (asSpectrum p N i).hom).mp
  refine (asSpectrum_natural p N (a ≫ b)).trans ?_
  rw [(targets p f N).map_comp, Category.assoc, asSpectrum_natural,
    ← Category.assoc, asSpectrum_natural, Category.assoc]
  rfl

/-- The Adams pullbacks of the spectra of the section rings. -/
@[expose] def spectra : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ⥤ (PadicFormalTarget 𝐏)ᵒᵖ where
  obj i := op (adamsOver p N ((C i).affine.fromSpec ≫ f))
  map a := (m₀ a).op
  map_id i := congrArg Quiver.Hom.op (move_id p N i)
  map_comp a b := congrArg Quiver.Hom.op (move_comp p N a b)

/-- An isomorphism of the coherent families of formal targets. -/
def targetsIso : targets p f N ≅ spectra (f := f) p N :=
  NatIso.ofComponents (fun i => (asSpectrum p N i).op) fun a =>
    congrArg Quiver.Hom.op (asSpectrum_natural p N a).symm

end Masullo.ADIV.PrimeComparison.MarkedDescent
