module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Levels

/-!
# Powers on the levels of a commutative injection algebra

Paper: Complete I.3.5.3.1, pp. 102–103. Control the external products with the exponent n ↦ max n 0.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

/-- Divisibility by the indicated nonnegative power. -/
@[expose] def powers (i : ℤ) (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (μ^i.toNat • (LinearMap.id : M →ₗ[R] M))

theorem powers_iff (i : ℤ) (M : ModuleCat.{0} R) (x : M) :
    x ∈ powers μ i M ↔ ∃ y : M, μ^i.toNat • y = x := Iff.rfl

theorem powers_map {i : ℤ} {M N : ModuleCat.{0} R} (f : M ⟶ N) {x : M}
    (h : x ∈ powers μ i M) : f.hom x ∈ powers μ i N := by
  obtain ⟨y,rfl⟩ := (powers_iff μ i M x).mp h
  exact (powers_iff μ i N _).mpr ⟨f.hom y,(map_smul _ _ _).symm⟩

theorem powers_cast {K : CochainComplex (ModuleCat.{0} R) ℤ} {p q : ℤ} (e : p = q)
    {x : K.X p} (h : x ∈ powers μ p (K.X p)) :
    (K.XIsoOfEq e).hom x ∈ powers μ q (K.X q) := by
  subst q
  exact h

theorem powers_mul {I J : FintypeCat.{0}} {p q : ℤ}
    {x : (A.level I).X p} {y : (A.level J).X q}
    (hx : x ∈ powers μ p ((A.level I).X p)) (hy : y ∈ powers μ q ((A.level J).X q)) :
    A.mul I J p q x y ∈ powers μ (p+q) ((A.level joinI(I,J)).X (p+q)) := by
  obtain ⟨a,rfl⟩ := (powers_iff μ p _ x).mp hx
  obtain ⟨b,rfl⟩ := (powers_iff μ q _ y).mp hy
  have h : (p+q).toNat ≤ p.toNat + q.toNat := by omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  apply (powers_iff _ _ _ _).mpr
  refine ⟨μ^m • A.mul I J p q a b, ?_⟩
  rw [map_smul (A.mul I J p q), LinearMap.smul_apply, map_smul, ← mul_smul, ← mul_smul, ← pow_add,
    ← pow_add, hm]

end Masullo.Complete.EInfinity.Levels
