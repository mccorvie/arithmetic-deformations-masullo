module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Limit

/-!
# The shifted inclusion as a map of period modules

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the truncation argument of TiltedCechTotalComparison_Tower
with its period-ring linearity and the first truncation as quotient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow
open scoped nonZeroDivisors

variable (p : ℕ) [hp : Fact p.Prime] {R : Type 1} [CommRing R] [PerfectRing R p]


private theorem regular (hz : (p : R) = 0) (n : ℕ) :
    Function.Injective fun x : WittVector p R => p ^ n • x := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact fun _ _ _ => WittVector.ext fun _ => h.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  intro x y e
  dsimp only at e
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at e
  have hreg : (p : WittVector p R) ^ n ∈ (WittVector p R)⁰ :=
    pow_mem WittVector.p_mem_nonZeroDivisors n
  exact (mul_cancel_left_mem_nonZeroDivisors hreg).mp e

private theorem truncate_zero (hz : (p : R) = 0) (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n x = 0 ↔ ∃ y, p ^ n • y = x := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact iff_of_true (TruncatedWittVector.ext fun _ => h.elim _ _)
      ⟨0, WittVector.ext fun _ => h.elim _ _⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  rw [← RingHom.mem_ker, WittVector.ker_truncate, Ideal.mem_span_singleton]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  exact exists_congr fun _ => eq_comm

private theorem mul_lift (hz : (p : R) = 0) (n : ℕ) :
    ∃ f : TruncatedWittVector p n R →+ TruncatedWittVector p (n+1) R,
      ∀ x : WittVector p R, f (WittVector.truncate n x) =
        WittVector.truncate (n+1) (p • x) := by
  let a := (WittVector.truncate (p := p) (R := R) n).toAddMonoidHom
  let b := p • (WittVector.truncate (p := p) (R := R) (n+1)).toAddMonoidHom
  have h : a.ker ≤ b.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (truncate_zero p hz n x).mp hx
    change p • WittVector.truncate (n+1) (p ^ n • y) = 0
    rw [← map_nsmul, ← mul_smul, ← pow_succ']
    exact (truncate_zero p hz (n+1) _).mpr ⟨y,rfl⟩
  have hs : Function.Surjective a := WittVector.truncate_surjective p n R
  refine ⟨a.liftOfSurjective hs ⟨b,h⟩, fun x => ?_⟩
  rw [map_nsmul]
  exact a.liftOfRightInverse_comp_apply (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨b,h⟩ x

private theorem mul_injective (hz : (p : R) = 0) (n : ℕ)
    (f : TruncatedWittVector p n R →+ TruncatedWittVector p (n+1) R)
    (hf : ∀ x : WittVector p R, f (WittVector.truncate n x) =
      WittVector.truncate (n+1) (p • x)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x h
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n R x
  rw [hf, truncate_zero p hz] at h
  obtain ⟨z,hz'⟩ := h
  rw [pow_succ', mul_smul] at hz'
  have hinj := regular p hz 1
  rw [pow_one] at hinj
  exact (truncate_zero p hz n y).mpr ⟨z,hinj hz'⟩


variable {A : Type 1} [CommRing A] (b : A →+* WittVector p R)

local notation "W(" k ")" => via (RingHom.comp (WittVector.truncate k) b)

/-- The map into the next Witt module carries a section to the
truncation of its multiple, in the specified module structures. -/
theorem inclusion (hz : (p : R) = 0) (k : ℕ) :
    ∃ f : W(k) ⟶ W(k+1),
      (∀ x : WittVector p R, f (WittVector.truncate k x) =
        WittVector.truncate (k+1) (p • x)) ∧ Function.Injective f := by
  obtain ⟨g,hg⟩ := mul_lift p hz k
  let := ((WittVector.truncate k).comp b).toModule
  let := ((WittVector.truncate (k+1)).comp b).toModule
  let f : W(k) ⟶ W(k+1) := ModuleCat.ofHom
    { g with
      map_smul' := fun r x => by
        obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p k R x
        change g (WittVector.truncate k (b r) * WittVector.truncate k y) =
          WittVector.truncate (k+1) (b r) * g (WittVector.truncate k y)
        rw [← map_mul, hg, hg, ← map_mul, mul_smul_comm] }
  exact ⟨f, hg, mul_injective p hz k g hg⟩

/-- The kernel of the first truncation is obtained by multiplying
lifts by p. This includes sections of the zero ring. -/
theorem first_zero (hz : (p : R) = 0) (x : WittVector p R) :
    WittVector.truncate 1 x = 0 ↔ ∃ y, p • y = x := by
  simpa only [pow_one] using truncate_zero p hz 1 x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc
