module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_GenericPrecision
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Simultaneous precision for tuple calculations
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable {R U : Type u} [CommRing R] [CommRing U]
variable [Algebra A R] [Algebra V U] [Algebra R U] [Algebra A U]
variable [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]

/-- Simultaneous approximation of a tuple and of finitely many
continuous expressions in that tuple. -/
theorem approximate_tuple (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    {ι κ : Type*} [Fintype κ] (x : ι → U) (F : κ → (ι → U) → U)
    (h : ∀ j, Controlled p V x (F j)) :
    ∃ r : ι → R, (∀ i, Within p V 1 (algebraMap R U (r i) - x i)) ∧
      ∀ j, Within p V 1 (F j (algebraMap R U ∘ r) - F j x) := by
  classical
  choose m hm using fun j => h j 1
  let k := Finset.univ.sup m + 1
  have approx (i : ι) : ∃ r : R, Within p V k (algebraMap R U r - x i) := by
    obtain ⟨r, hr⟩ := generic_dense (R := R) p hd k (x i)
    have ht := (Within.zero p V k (U := U)).sub hr
    rw [zero_sub, neg_sub] at ht
    exact ⟨r, ht⟩
  choose r hr using approx
  refine ⟨r, fun i => (hr i).lower (Nat.succ_pos _), fun j => hm j _ (fun i => ?_)⟩
  exact (hr i).lower (le_trans (Finset.le_sup (f := m) (Finset.mem_univ j)) (Nat.le_succ _))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
