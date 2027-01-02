module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BasisDenominators

/-!
# A uniform exponent from finite approximation

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A single finite approximation with bounded quotient gives uniform control of
all the denominators appearing in the comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open Module

universe u v w z
variable {A : Type u} [CommRing A] {Y : Type w} [AddCommGroup Y] [Module A Y]
    (t : A) (N : Submodule A Y)

/-- Finite approximation by an integral submodule, in a fixed cohomological
degree. The exponent and the submodule can depend on the degree. -/
@[expose] def finiteApproximation (Y : Type w) [AddCommGroup Y] [Module A Y] : Prop :=
  ∃ P : Submodule A Y, P.FG ∧ ∃ n : ℕ, ∀ y : Y, t ^ n • y ∈ P

/-- If every class is killed by a power of t modulo N, and a finite
approximation exists, there is a common power for the whole quotient. -/
theorem uniform_power (hf : finiteApproximation t Y)
    (hd : ∀ y : Y, ∃ n : ℕ, t ^ n • y ∈ N) :
    ∃ m : ℕ, ∀ y : Y, t ^ m • y ∈ N := by
  obtain ⟨P,⟨s,rfl⟩,n,hn⟩ := hf
  choose e he using hd
  let m := s.sup e
  refine ⟨m+n, fun y => ?_⟩
  rw [pow_add, mul_smul]
  refine Submodule.span_induction (p := fun x _ => t ^ m • x ∈ N) ?_ ?_ ?_ ?_ (hn y)
  · intro x hx
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) (show x ∈ s from hx))
    rw [show m = d + e x from hd.trans (Nat.add_comm _ _), pow_add, mul_smul]
    exact N.smul_mem _ (he x)
  · rw [smul_zero]
    exact N.zero_mem
  · intro x z _ _ hx hz
    rw [smul_add]
    exact N.add_mem hx hz
  · intro a x _ hx
    rw [smul_comm]
    exact N.smul_mem _ hx

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
