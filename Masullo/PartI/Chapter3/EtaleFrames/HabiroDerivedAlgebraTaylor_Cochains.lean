module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Tower
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup

import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Alternating cochains of the power quotients

Paper: Complete I.3.2.1.4, p. 85. The strict cochain projections
are the power quotients in all degrees, including the extension by zero.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTower

open CategoryTheory Limits Opposite
variable {R : Type} [CommRing R] (t : R)
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg

open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADIV.PrimeComparison
open scoped Simplicial

private theorem negative (X : Nerve) (i : ℤ) (hi : i < 0) : Subsingleton ((A X).X i) :=
  ModuleCat.isZero_iff_subsingleton.mp (((affineCochains R).obj X).isZero_extend_X
    ComplexShape.embeddingUpNat i (by
      intro j hj
      rw [ComplexShape.embeddingUpNat_f] at hj
      omega))

theorem regular (X : Nerve) (hX : ∀ a, IsSMulRegular (X.obj a) t) (i : ℤ) :
    IsSMulRegular ((A X).X i) t := by
  rcases lt_or_ge i 0 with h|h
  · exact fun _ _ _ => (negative X i h).elim _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact ((cochain X n).isSMulRegular_congr t).mp (hX ⦋n⦌)

theorem cochain_quotient (X : Nerve) (r : ℕ) (i : ℤ) :
    let f := (Amap ((reductions t X).π.app (op r))).f i
    Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, t^r • y = x := by
  rcases lt_or_ge i 0 with h|h
  · have hs := negative X i h
    have ht := negative (level t X r) i h
    exact ⟨fun _ => ⟨0, ht.elim _ _⟩, fun x =>
      ⟨fun _ => ⟨0, hs.elim _ _⟩, fun _ => ht.elim _ _⟩⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  let q := (reductions t X).π.app (op r)
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := (cochain (level t X r) n).surjective y
    obtain ⟨x, rfl⟩ := project_surj t r (X.obj ⦋n⦌) z
    exact ⟨cochain X n x, Amap_cochain X q n x⟩
  · intro x
    obtain ⟨z, rfl⟩ := (cochain X n).surjective x
    change (Amap q).f n (cochain X n z) = 0 ↔ _
    erw [Amap_cochain X q n z, map_eq_zero_iff _ (cochain (level t X r) n).injective]
    refine (project_zero t r (X.obj ⦋n⦌) z).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨cochain X n y, (map_smul (cochain X n) _ _).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := (cochain X n).surjective y
      exact ⟨u, (cochain X n).injective ((map_smul (cochain X n) _ _).trans hy)⟩

end Masullo.Complete.EInfinity.PrincipalTower
