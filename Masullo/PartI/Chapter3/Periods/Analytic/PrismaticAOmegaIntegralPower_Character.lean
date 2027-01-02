module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.IsAlgClosed
import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

/-!
# The Kummer character is one modulo μ

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. For any group element, its
multiplier on one coordinate comes from a compatible system of roots of unity in the coefficient
ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open TauCeti.Perfectoid

variable {d : ℕ} (g : gamma p.val d 𝒪[c.C]) (i : Fin d)

theorem compatible (n : ℕ) :
    (g.val (n+1) i).val.val ^ q = (g.val n i).val.val :=
  (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (g.property n i))

/-- A single coordinate of a Kummer translation as an element of the tilt. -/
@[expose] def characterTilt : PreTilt O q :=
  PreTilt.ofRoots (fun n => (g.val n i).val.val) (compatible c g i)

theorem untilt_character : (characterTilt c g i).untilt = 1 := by
  rw [characterTilt, PreTilt.untilt_ofRoots]
  have h := (Units.val_pow_eq_pow_val (g.val 0 i).val (q^0)).symm.trans
    (congrArg Units.val (g.val 0 i).property)
  exact (pow_one _).symm.trans ((congrArg (fun k : ℕ => (g.val 0 i).val.val ^ k)
    (pow_zero q).symm).trans h)

theorem character_divisible :
    μ ∣ WittVector.teichmuller q (characterTilt c g i) - 1 := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have he : c.ε.IsPrimitiveRootSystem := ⟨c.roots.1, c.roots.2⟩
  rw [← mu_eq]
  exact PreTilt.mu_dvd_teichmuller_sub_one c.ε he.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    (untilt_character c g i)

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
