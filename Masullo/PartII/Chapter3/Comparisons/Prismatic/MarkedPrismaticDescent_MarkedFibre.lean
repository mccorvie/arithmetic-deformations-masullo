module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_FibreReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_FlatCoefficients
import Mathlib.RingTheory.Regular.Flat

/-!
# Reduction to the marked crystalline diagram

Paper: Complete Theorem II.3.8.2.1, p. 208. Pass from prismatic sections to the derived limit of the algebraic Cartier fibres.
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

theorem marked_coefficients_flat (C : DiagonalChart f) (a : SimplexCategory) :
    ((algebraMap B ((M.diagram C).algebras.obj a)).comp (algebraMap A B)).Flat :=
  marked_flat (M.diagram C) (M.adams C) a (C.envelope_flat a.len N)

theorem marked_regular (d : A) (hd : IsLeftRegular d)
    (i : DiagonalChart f × SimplexCategory) :
    IsSMulRegular ((M.algebras ⋙ forgetMod B).obj i) (toCompletedBase G p d) := by
  let T := (M.diagram i.1).algebras.obj i.2
  let := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have : Module.Flat A T := marked_coefficients_flat M i.1 i.2
  have h : IsLeftRegular (algebraMap B T (toCompletedBase G p d)) :=
    hd.isSMulRegular.of_flat («S» := T)
  change IsSMulRegular T (toCompletedBase G p d)
  intro x y hxy
  apply h
  exact (Algebra.smul_def (toCompletedBase G p d) x).symm.trans
    (hxy.trans (Algebra.smul_def (toCompletedBase G p d) y))

theorem marked_kernel :
    IB = ⊥ ∨ ∃ t : B, IsLeftRegular t ∧ IB = Ideal.span {t} ∧
      ∀ i, IsSMulRegular ((M.algebras ⋙ forgetMod B).obj i) t := by
  rcases N.principal with h | ⟨d, hd, he⟩
  · exact Or.inl (by rw [h, Ideal.map_bot])
  · have : IsNoetherianRing A := N.noetherian
    have : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
    exact Or.inr ⟨toCompletedBase G p d, hd.isSMulRegular.of_flat («S» := B),
      by rw [he, Ideal.map_span, Set.image_singleton], marked_regular M d hd⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reduce prismatic sections of the
Adams pullback by the projection onto the crystalline base. -/
theorem markedFibre :
    Nonempty ((ext π₀).obj (RGammaDelta 𝐏 (adamsOver p N f)) ≅
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
        (derivedRow (M.fibre ⋙ forgetMod S))) := by
  obtain ⟨a⟩ := markedSections M
  obtain ⟨b⟩ := fibreReduction IB M.algebras (marked_kernel M)
  exact ⟨(ext π₀).mapIso a ≪≫ b⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
