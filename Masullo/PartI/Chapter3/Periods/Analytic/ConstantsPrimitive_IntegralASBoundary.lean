module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASImage

/-!
# Eliminating the integral connecting homomorphisms

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply a change of denominator to an element in the kernel on constants.
The higher denominator represents the same boundary by an element in
the image of the integral operator.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open scoped TensorProduct

variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] [CharP O p]
    {Y : Type 1} [AddCommGroup Y] [Module O Y] (s : O)
    (F : Y →ₛₗ[frobenius O p] Y)

variable (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [CharP K p]

local notation "ι" => toGeneric (O := O) K
local notation "a" => algebraMap O K s
local notation "T" => genericFrobenius K F


/-- A family of connecting maps in exact integral sequences whose
transition on constants is the identity has zero image if the generic
Artin–Schreier operator in the preceding degree is onto. -/
theorem artinSchreierAt_boundary (hs : s ≠ 0) (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    (hsur : Function.Surjective (fun v : K ⊗[O] Y => T v - v))
    {X : Type 1} [Zero X] (δ : ℕ → Y → X)
    (ht : ∀ n m z, δ (n + m) (s ^ (m * p) • z) = δ n z)
    (hw : ∀ n y, δ n (artinSchreierAt s F n y) = 0)
    (n : ℕ) (z : Y) : δ n z = 0 := by
  obtain ⟨m,y,hy⟩ := artinSchreierAt_image s F K hs hd hsur n z
  rw [← ht n m z, ← hy, hw]

theorem artinSchreierAt_injective (hs : s ≠ 0) (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    (hsur : Function.Surjective (fun v : K ⊗[O] Y => T v - v))
    {X Z : Type 1} [AddCommGroup X] [AddCommGroup Z] [Module O Z]
    (j : X →+ Z) (δ : ℕ → Y → X)
    (ht : ∀ n m z, δ (n + m) (s ^ (m * p) • z) = δ n z)
    (hw : ∀ n y, δ n (artinSchreierAt s F n y) = 0)
    (he : ∀ (n : ℕ) x, s ^ n • j x = 0 → ∃ z, δ n z = x) :
    Function.Injective (fun x : X => ι (j x)) := by
  let b := (toGeneric (O := O) (Y := Z) K).toAddMonoidHom.comp j
  apply (injective_iff_map_eq_zero b).mpr
  intro x hx
  obtain ⟨n,hn⟩ := toGeneric_torsion K s hd (j x) hx
  obtain ⟨z,hz⟩ := he n x hn
  exact hz.symm.trans (artinSchreierAt_boundary s F K hs hd hsur δ ht hw n z)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
