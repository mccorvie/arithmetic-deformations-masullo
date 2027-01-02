module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The joint completion of the base is unique

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204, and (II.3.7.1.1). The comparison starts from
a λ-structure on the `I`-adic completion `Â` extending that of `A`. Such a structure is unique:
the Adams operations are continuous, hence determined on `A`, and they determine the λ-operations
since `Â` is torsion-free. The Cartier ideals and their generators are the images of those of `A`.
Thus `JointCompletion N` has a single element, and nothing in the comparison depends on it.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open TauCeti Masullo.ADIV.CompletedSupplements

universe u

section Lambda

variable {R : Type u} [CommRing R]

/-- On a torsion-free ring the Adams operations determine the λ-operations, by Newton's
recurrence. -/
theorem preLambda_ext_of_adams [IsAddTorsionFree R] (L M : PreLambdaStructure R)
    (h : ∀ n, n ≠ 0 → ∀ x, L.adams n x = M.adams n x) : L = M := by
  have key : ∀ n x, L.lambda n x = M.lambda n x := by
    intro n x
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · rw [L.lambda_zero, M.lambda_zero]
      have hs : ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * L.lambda i x * L.adams (n - i) x =
          ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * M.lambda i x * M.adams (n - i) x := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ico.mp hi
        rw [ih i hi'.2, h _ (Nat.sub_ne_zero_of_lt hi'.2)]
      have he := h n hn x
      rw [L.adams_eq_sum, M.adams_eq_sum, hs, add_right_inj, mul_assoc, mul_assoc] at he
      have hu : IsUnit ((-1 : R) ^ (n + 1)) := isUnit_one.neg.pow _
      have he' := hu.mul_left_cancel he
      rw [← nsmul_eq_mul, ← nsmul_eq_mul] at he'
      exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) he'
  cases L
  cases M
  congr
  exact funext fun n => funext fun x => key n x

/-- Ring endomorphisms of a separated ring which preserve the ideal are determined by their
values on a subring with dense image. -/
theorem endomorphism_ext_of_dense {A : Type u} [CommRing A] (i : A →+* R) (I : Ideal R)
    [IsHausdorff I R] (hi : ∀ (n : ℕ) (x : R), ∃ a : A, x - i a ∈ I ^ n) (φ ψ : R →+* R)
    (hφ : I.map φ ≤ I) (hψ : I.map ψ ≤ I) (h : ∀ a, φ (i a) = ψ (i a)) : φ = ψ := by
  refine RingHom.ext fun x => sub_eq_zero.mp ?_
  refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, ha⟩ := hi n x
  have hm (θ : R →+* R) (hθ : I.map θ ≤ I) : θ (x - i a) ∈ I ^ n := by
    have := Ideal.mem_map_of_mem θ ha
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hθ n this
  have hd : φ x - ψ x = φ (x - i a) - ψ (x - i a) := by
    rw [map_sub, map_sub, h]
    abel
  rw [hd]
  exact sub_mem (hm φ hφ) (hm ψ hψ)

end Lambda

section Dense

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

/-- Every element of the completion is congruent to an element of `A` modulo each power of the
extended ideal. -/
theorem completedBase_dense (n : ℕ) (x : AdicCompletion I A) :
    ∃ a : A, x - algebraMap A (AdicCompletion I A) a ∈
      I.map (algebraMap A (AdicCompletion I A)) ^ n := by
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I A n x)
  refine ⟨a, ?_⟩
  have h : x - algebraMap A (AdicCompletion I A) a ∈
      (I ^ n • ⊤ : Submodule A (AdicCompletion I A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian I), LinearMap.mem_ker,
      map_sub, sub_eq_zero]
    exact ha.symm
  rw [← Ideal.map_pow]
  rw [Ideal.smul_top_eq_map] at h
  exact h

end Dense

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

/-- The completed base is torsion-free, by flatness over the Noetherian ring `A`. -/
theorem completedBase_torsionFree (N : AllOrders.Normalized G) :
    IsAddTorsionFree (AdicCompletion G.I A) := by
  have := N.noetherian
  have := N.torsionFree
  have : Module.Flat A (AdicCompletion G.I A) := AdicCompletion.flat_of_isNoetherian G.I
  refine ⟨fun {n} hn {x y} _ hxy => ?_⟩
  have hr : IsRegular (n : A) := (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
    fun a b hab => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hab)
  apply Module.Flat.isSMulRegular_of_isRegular (M := AdicCompletion G.I A) hr
  change (n : A) • x = (n : A) • y
  simpa only [Nat.cast_smul_eq_nsmul] using hxy

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and (II.3.7.1.1). The global prism on `Â`
extending the one on `A` does not depend on the joint completion, nor on the chosen generators
of the Cartier ideals. -/
theorem jointCompletion_prism_eq {N N₁ : AllOrders.Normalized G} (J : JointCompletion N)
    (J₁ : JointCompletion N₁) : J.prism = J₁.prism := by
  have := completedBase_torsionFree N
  have hI : J.prism.I = J₁.prism.I := J.ideal_eq.trans J₁.ideal_eq.symm
  have : IsAdicComplete J.prism.I (AdicCompletion G.I A) := J.normalization.complete
  have hdense (n : ℕ) (x : AdicCompletion G.I A) :
      ∃ a : A, x - algebraMap A (AdicCompletion G.I A) a ∈ J.prism.I ^ n := by
    have := N.noetherian
    rw [J.ideal_eq]
    exact completedBase_dense G.I n x
  have hψ (n : ℕ) (hn : n ≠ 0) :
      J.prism.special.adamsRingHom hn = J₁.prism.special.adamsRingHom hn := by
    refine endomorphism_ext_of_dense (algebraMap A (AdicCompletion G.I A)) J.prism.I hdense _ _
      (J.normalization.adams_I n hn) (hI ▸ J₁.normalization.adams_I n hn) fun a => ?_
    rw [J.prism.special.coe_adamsRingHom, J₁.prism.special.coe_adamsRingHom, J.adams n hn,
      J₁.adams n hn]
  have hL : J.prism.lambda = J₁.prism.lambda := by
    refine preLambda_ext_of_adams _ _ fun n hn x => ?_
    rw [← J.prism.special.coe_adamsRingHom hn, ← J₁.prism.special.coe_adamsRingHom hn, hψ n hn]
  have hJ : J.prism.J = J₁.prism.J := by
    funext p
    have h (N₂ : AllOrders.Normalized G) (J₂ : JointCompletion N₂) :
        J₂.prism.J p = (G.J p.val).map (algebraMap A (AdicCompletion G.I A)) := by
      rw [← J₂.normalization.generates, J₂.orders, ← N₂.generates p.val p.property.one_lt,
        Ideal.map_span, Set.image_singleton]
    exact (h N J).trans (h N₁ J₁).symm
  revert hL hI hJ
  generalize J.prism = P
  generalize J₁.prism = Q
  cases P
  cases Q
  rintro rfl rfl rfl
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A normalized all-orders prism has only one joint
completion. -/
theorem jointCompletion_unique {N : AllOrders.Normalized G} (J J₁ : JointCompletion N) :
    J = J₁ := by
  have h := jointCompletion_prism_eq J J₁
  obtain ⟨P, M, hI, ha, ho⟩ := J
  obtain ⟨P₁, M₁, hI₁, ha₁, ho₁⟩ := J₁
  obtain rfl : P = P₁ := h
  obtain rfl : M = M₁ :=
    (Normalization.eq_iff M M₁).mpr (funext fun p => (ho p).trans (ho₁ p).symm)
  rfl

/-- The joint completions of a normalized prism form a subsingleton. -/
instance instSubsingletonJointCompletion (N : AllOrders.Normalized G) :
    Subsingleton (JointCompletion N) := ⟨jointCompletion_unique⟩

end Masullo.ADIV.PrimewiseComparisonUncompleted
