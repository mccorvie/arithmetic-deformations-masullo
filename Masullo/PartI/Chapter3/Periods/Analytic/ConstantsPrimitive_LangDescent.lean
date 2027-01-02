module

public import StacksFrontier.LinearAlgebra.SemilinearFrobeniusFixedPoints

/-!
# Fixed vectors of the localized comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Recover a set of additive generators from the fixed space after localization.
This step does not require a choice of prime-field module structure on the source.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open Module

universe u v w
variable {K : Type v} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₛₗ[iterateFrobenius K p 1] V)

/-- Surjectivity of the additive Artin–Schreier operator in arbitrary finite
dimension, with the convention Frobenius minus identity. -/
theorem sub_surjective (hT : Function.Injective T) :
    Function.Surjective (fun v => T v - v) := by
  obtain ⟨b, hb⟩ := Stacks.Lang.exists_basis_fixed p 1 (by decide) T hT
  intro v
  choose a ha using fun i => Stacks.Lang.exists_artinSchreier p 1 (by decide)
    (-b.equivFun v i)
  refine ⟨b.equivFun.symm a, ?_⟩
  apply b.equivFun.injective
  rw [map_sub, Stacks.Lang.equivFun_apply_pow p 1 T b hb, b.equivFun.apply_symm_apply,
    b.equivFun.apply_symm_apply]
  funext i
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm]
    apply sub_eq_iff_eq_add.mp
    rw [sub_eq_add_neg]
    exact ha i)

omit [IsAlgClosed K] [FiniteDimensional K V] in
private theorem fixed_coordinates {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (hb : ∀ i, T (b i) = b i) (v : V) (hv : T v = v) (i : ι) :
    ∃ n : ℕ, (n : K) = b.equivFun v i := by
  have h := congrArg (fun w => b.equivFun w i)
    ((Stacks.Lang.equivFun_apply_pow p 1 T b hb v).symm.trans hv)
  rw [b.equivFun.apply_symm_apply, pow_one] at h
  let f := ZMod.castHom (dvd_refl p) K
  have hm : b.equivFun v i ∈ f.fieldRange := by
    rw [show f.fieldRange = ⊥ from ZMod.fieldRange_castHom_eq_bot p]
    exact (Subfield.mem_bot_iff_pow_eq_self K p).mpr h
  obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp hm
  exact ⟨z.val, (by rw [← hz]; exact (ZMod.cast_eq_val z).symm)⟩

/-- Any additive group identified with the fixed subgroup admits additive
generators giving a basis of the ambient vector space over the full field. -/
theorem fixed_generators {X : Type u} [AddCommGroup X] (hT : Function.Injective T)
    (j : X →+ V) (hj : Function.Injective j) (hfix : ∀ x, T (j x) = j x)
    (hlift : ∀ v, T v = v → ∃ x, j x = v) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (a : Fin (finrank K V) → X),
      (∀ i, j (a i) = b i) ∧ (∀ x : X, ∃ n : Fin (finrank K V) → ℕ,
        x = ∑ i, n i • a i) := by
  obtain ⟨b, hb⟩ := Stacks.Lang.exists_basis_fixed p 1 (by decide) T hT
  choose a ha using fun i => hlift (b i) (hb i)
  refine ⟨b, a, ha, fun x => ?_⟩
  choose n hn using fixed_coordinates p T b hb (j x) (hfix x)
  refine ⟨n, hj ?_⟩
  rw [map_sum]
  refine (b.sum_equivFun (j x)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_nsmul, ha, ← hn, Nat.cast_smul_eq_nsmul]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
