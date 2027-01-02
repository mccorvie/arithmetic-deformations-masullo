module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateAdamsImage_Base
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams

/-!
# The base of the Adams pullback modulo p

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Every pth power on the base at precision one lifts along the Adams scalar map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  [Fact p.val.Prime] (N : Normalization G)

local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => (Ideal.span {(p.val : C)}) ^ (0 + 1)

/-- The actual composition on coefficients at level zero. -/
@[expose] def adamsZero : A ⧸ G.I →+* C ⧸ L :=
  (Ideal.Quotient.mk L).comp (completedResidue G p)

theorem adamsZero_p : (p.val : C ⧸ L) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (L)), Ideal.Quotient.eq_zero_iff_mem,
    Nat.zero_add, pow_one]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem adamsZero_power (t : C ⧸ L) :
    ∃ x, adamsZero p N x = t ^ p.val := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact completedResiduePower p N (Ideal.Quotient.mk L) (adamsZero_p p N) y

end Masullo.ADIV.PrimeComparison.HodgeTateChart
