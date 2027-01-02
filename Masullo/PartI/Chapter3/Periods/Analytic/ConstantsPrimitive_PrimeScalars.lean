module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittScalars

/-!
# The ordinary tilt action in length one

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
On an abelian group killed by p, the Teichmüller action is additive
because the difference of any two lifts is divisible by p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TauCeti

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "W" => WittVector p O
local notation "A" => (ULift W : Type 1)
local notation "τ" => WittVector.teichmuller p

variable (Y : Type 1) [AddCommGroup Y] [Module (ULift.{1} (WittVector p O)) Y]

theorem reduction_smul (hy : ∀ y : Y, p • y = 0) (a : A) (y : Y) :
    (ULift.up (τ (reduction O a)) : A) • y = a • y := by
  rw [← sub_eq_zero, ← sub_smul]
  obtain ⟨b,hb⟩ := reduction_kernel O (ULift.up (τ (reduction O a)) - a)
    (by rw [map_sub, reduction_tau, sub_self])
  rw [hb, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hy, smul_zero]

/-- Regard a p-torsion module over lifted Witt vectors as a module for
the first coefficient ring. The action is given by Teichmüller lifts. -/
@[expose, instance_reducible] def primeModule (hy : ∀ y : Y, p • y = 0) : Module O Y :=
  let _ : SMul O Y := ⟨fun x y => (ULift.up (τ x) : A) • y⟩
  Function.Surjective.moduleLeft (reduction (p := p) O)
    (fun x => ⟨ULift.up (τ x), reduction_tau O x⟩) (reduction_smul O Y hy)

/-- On the first coefficient module the Witt semilinear endomorphism is
semilinear over the ordinary p-power map. -/
@[expose] def primeFrobenius (hy : ∀ y : Y, p • y = 0)
    (F : Y →+ Y) (h : ∀ (a : A) y, F (a • y) = wittPhi O a • F y) :
    let _ := primeModule O Y hy
    Y →ₛₗ[frobenius O p] Y := by
  let _ := primeModule O Y hy
  refine { F with map_smul' := fun x y => ?_ }
  change F ((ULift.up (τ x) : A) • y) = (ULift.up (τ (x ^ p)) : A) • F y
  rw [h, wittPhi_tau, map_pow]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
