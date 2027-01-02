module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UntwistKernel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Away

/-!
# Local calculation of the integral kernel

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Divide by the prescribed parameter in the rational tilt, use the
idempotent splitting there, and return to the integral tilt by
injectivity of localization on sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker

variable {p : ℕ} [hp : Fact p.Prime]


open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot AnalyticLocalRootsError AnalyticSurjection
open scoped nonZeroDivisors

variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}
    [HasSheafify J CommRingCat.{1}] [J.WEqualsLocallyBijective CommRingCat.{1}]
    (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

local notation "Q" => awaySheaf F s



theorem integral_detect (h : ∀ V, (p : (Q).obj.obj V) = 0)
    (hz : LocallyNontrivial Q) (n : ℕ) (V : E) (z : ℤ)
    (he : s.val (op V) ^ n * z = 0) :
    (z : ZMod p) = 0 ∨ (⊥ : Sieve V) ∈ J V :=
  (detect_residue ((toAwaySheaf F s).hom.app (op V)).hom _ (away_isUnit F s V) n z (h (op V)) he).imp_right (hz V)

theorem integral_kernel (h : ∀ V, (p : (Q).obj.obj V) = 0)
    (hi : LocallyTrivialIdempotents Q) (hs : ∀ V, s.val V ∈ (F.obj.obj V)⁰)
    (n : ℕ) (U : E) (x : F.obj.obj (op U))
    (hx : x ^ p - s.val (op U) ^ (n * (p-1)) * x = 0) :
    ∃ R ∈ J U, ∀ ⦃V : E⦄ (g : V ⟶ U), R g →
      ∃ z : ℤ, s.val (op V) ^ n * z = (F.obj.map g.op).hom x := by
  obtain ⟨y,hy,he⟩ := untwist_root ((toAwaySheaf F s).hom.app (op U)).hom _ (away_isUnit F s U) n x hx
  obtain ⟨R,hR,hl⟩ := fixed_local p h hi y hy
  refine ⟨R,hR,?_⟩
  intro V g hg
  obtain ⟨a,ha⟩ := hl g hg
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  have hw := congrArg ((Q).obj.map g.op).hom he
  rw [map_mul, map_pow, ha, residueHom_intCast, away_natural, s.map_val, away_natural] at hw
  refine ⟨z, toAwaySheaf_injective F s hs V ?_⟩
  rw [map_mul, map_pow, map_intCast]
  exact hw

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
