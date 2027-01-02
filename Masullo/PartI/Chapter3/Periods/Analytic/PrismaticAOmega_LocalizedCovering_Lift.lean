module

public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Lifting joint injectivity along a regular element

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77, and Proposition 9.14. Let
`p` and `a` be elements of a ring `k`. We consider quotients `N / aN` of `k`-modules.

* `injective_of_regular`: a linear map with `p`-separated source and `p`-regular target is injective
  if it is injective modulo `p`.
* `pair_injective`: the same for a pair of maps `N ⟶ N'` and `N ⟶ N''` modulo `a`. The hypothesis is
  joint injectivity modulo `(p, a)`.
* `quotient_regular`, `quotient_complete`: if the Koszul relations of `(p, ξ)` on a `(p, ξ)`-complete
  module `N` are trivial and `a` divides a power of `ξ` modulo `p`, then `N / aN` is `p`-regular and
  `p`-adically complete.
-/

public section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open TauCeti
open scoped Pointwise

variable {k : Type} [CommRing k]

section Lift

/-- A linear map from a `p`-adically separated module to a module on which `p` is regular is
injective if it is injective modulo `p`. -/
theorem injective_of_regular {P P' : Type} [AddCommGroup P] [Module k P] [AddCommGroup P']
    [Module k P'] (p : k) [IsHausdorff (Ideal.span {p}) P] (hp : IsSMulRegular P' p)
    (u : P →ₗ[k] P') (h : ∀ y, u y ∈ p • (⊤ : Submodule k P') → y ∈ p • (⊤ : Submodule k P)) :
    Function.Injective u := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hn (n : ℕ) : ∃ z, y = p ^ n • z ∧ u z = 0 := by
    induction n with
    | zero => exact ⟨y, by rw [pow_zero, one_smul], hy⟩
    | succ n ih =>
      obtain ⟨z, rfl, hz⟩ := ih
      obtain ⟨z', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        (h z (by rw [hz]; exact Submodule.zero_mem _))
      refine ⟨z', by rw [pow_succ, mul_smul], hp ?_⟩
      change p • u z' = p • 0
      rw [← map_smul, hz, smul_zero]
  refine IsHausdorff.haus' (I := Ideal.span {p}) y fun n => ?_
  obtain ⟨z, hz, -⟩ := hn n
  rw [SModEq.zero, hz]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self p) n)
    Submodule.mem_top

variable {N N' N'' : Type} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
  [AddCommGroup N''] [Module k N'']

private theorem mem_scalar {a : k} {y : N} : y ∈ a • (⊤ : Submodule k N) ↔ ∃ z, a • z = y := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

private theorem mem_pair {p a : k} {y : N} :
    y ∈ Ideal.span {p, a} • (⊤ : Submodule k N) ↔ ∃ z z', y = p • z + a • z' := by
  rw [Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hz, _, hz', rfl⟩
    obtain ⟨z, rfl⟩ := mem_scalar.mp hz
    obtain ⟨z', rfl⟩ := mem_scalar.mp hz'
    exact ⟨z, z', rfl⟩
  · rintro ⟨z, z', rfl⟩
    exact ⟨_, mem_scalar.mpr ⟨z, rfl⟩, _, mem_scalar.mpr ⟨z', rfl⟩, rfl⟩

private theorem mem_quotient {p a : k} {y : N} (h : (Submodule.Quotient.mk y : QuotSMulTop a N) ∈
    p • (⊤ : Submodule k (QuotSMulTop a N))) : y ∈ Ideal.span {p, a} • (⊤ : Submodule k N) := by
  obtain ⟨z, hz⟩ := mem_scalar.mp h
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hz
  obtain ⟨z', hz'⟩ := mem_scalar.mp hz
  exact mem_pair.mpr ⟨z, z', by rw [hz', add_sub_cancel]⟩

/-- Paper: BMS Lemma 9.13, pp. 76–77, and Proposition 9.14. Lifting of joint injectivity. Suppose that
a pair of maps is jointly injective modulo `(p, a)`, that `p` is regular on the quotients of the two
targets by `a`, and that the quotient of the source by `a` is `p`-adically separated. Then the pair
is jointly injective modulo `a`. -/
theorem pair_injective (p a : k) (u : N →ₗ[k] N') (u' : N →ₗ[k] N'')
    [IsHausdorff (Ideal.span {p}) (QuotSMulTop a N)] (hN' : IsSMulRegular (QuotSMulTop a N') p)
    (hN'' : IsSMulRegular (QuotSMulTop a N'') p)
    (h : ∀ y, u y ∈ Ideal.span {p, a} • (⊤ : Submodule k N') →
      u' y ∈ Ideal.span {p, a} • (⊤ : Submodule k N'') →
        y ∈ Ideal.span {p, a} • (⊤ : Submodule k N)) :
    Function.Injective ((QuotSMulTop.map a u).prod (QuotSMulTop.map a u')) := by
  refine injective_of_regular p (fun x y hxy => ?_) _ fun y hy => ?_
  · exact Prod.ext (hN' (congrArg Prod.fst hxy)) (hN'' (congrArg Prod.snd hxy))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨⟨z, z'⟩, hz⟩ := mem_scalar.mp hy
    obtain ⟨b, b', hb⟩ := mem_pair.mp (h y
      (mem_quotient (mem_scalar.mpr ⟨z, congrArg Prod.fst hz⟩))
      (mem_quotient (mem_scalar.mpr ⟨z', congrArg Prod.snd hz⟩)))
    refine mem_scalar.mpr ⟨Submodule.Quotient.mk b, ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
    exact mem_scalar.mpr ⟨b', by rw [hb, add_sub_cancel_left]⟩

end Lift

section Regular

variable {N : Type} [AddCommGroup N] [Module k N] {p ξ : k}

/-- If the Koszul relations of `(p, ξ)` on a `(p, ξ)`-separated module are trivial, then `p` is
regular. -/
theorem regular_of_relation [IsHausdorff (Ideal.span {p, ξ}) N]
    (rel : ∀ x y : N, p • x + ξ • y = 0 → ∃ z, x = ξ • z ∧ y = -(p • z)) :
    IsSMulRegular N p := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  have hn (n : ℕ) : ∃ z, x = ξ ^ n • z ∧ p • z = 0 := by
    induction n with
    | zero => exact ⟨x, by rw [pow_zero, one_smul], hx⟩
    | succ n ih =>
      obtain ⟨z, rfl, hz⟩ := ih
      obtain ⟨z', rfl, hz'⟩ := rel z 0 (by rw [hz, smul_zero, add_zero])
      exact ⟨z', by rw [pow_succ, mul_smul], neg_eq_zero.mp hz'.symm⟩
  refine IsHausdorff.haus' (I := Ideal.span {p, ξ}) x fun n => ?_
  obtain ⟨z, hz, -⟩ := hn n
  rw [SModEq.zero, hz]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)
    Submodule.mem_top

private theorem power_mem
    (rel : ∀ x y : N, p • x + ξ • y = 0 → ∃ z, x = ξ • z ∧ y = -(p • z)) (n : ℕ) (x y : N)
    (h : ξ ^ n • y = p • x) : ∃ z, y = p • z := by
  induction n generalizing x with
  | zero => exact ⟨x, by rw [← h, pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨z, -, hz⟩ := rel (-x) (ξ ^ n • y) (by
      rw [smul_smul, ← pow_succ', h, smul_neg, neg_add_cancel])
    exact ih (-z) (by rw [hz, smul_neg])

variable {a : k} {m : ℕ}

/-- Paper: BMS Lemma 9.13, pp. 76–77. If the Koszul relations of `(p, ξ)` on a `(p, ξ)`-separated
module `N` are trivial, and if `a` divides a power of `ξ` modulo `p`, then `p` is regular on the
quotient of `N` by `a`. -/
theorem quotient_regular [IsHausdorff (Ideal.span {p, ξ}) N]
    (rel : ∀ x y : N, p • x + ξ • y = 0 → ∃ z, x = ξ • z ∧ y = -(p • z))
    (ha : ξ ^ m ∈ Ideal.span {p, a}) : IsSMulRegular (QuotSMulTop a N) p := by
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ p).mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := mem_scalar.mp hx
  obtain ⟨b, b', hb⟩ := Ideal.mem_span_pair.mp ha
  obtain ⟨z, rfl⟩ := power_mem rel m (b • y + b' • x) y (by
    rw [← hb, add_smul, mul_smul, mul_smul, hy, smul_add, smul_comm p b, smul_comm p b'])
  exact mem_scalar.mpr ⟨z, regular_of_relation rel (by
    change p • a • z = p • x
    rw [smul_comm, hy])⟩

/-- Paper: BMS Lemma 9.13, pp. 76–77. Under the same conditions on a `(p, ξ)`-complete module `N` the
quotient by `a` is `p`-adically complete, in particular separated. -/
theorem quotient_complete [IsAdicComplete (Ideal.span {p, ξ}) N]
    (rel : ∀ x y : N, p • x + ξ • y = 0 → ∃ z, x = ξ • z ∧ y = -(p • z))
    (ha : ξ ^ m ∈ Ideal.span {p, a}) :
    IsAdicComplete (Ideal.span {p}) (QuotSMulTop a N) :=
  ((IsDerivedComplete.of_isAdicComplete (I := Ideal.span {p, ξ}) (M := N)).of_le
    (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
    |>.isAdicComplete_quotSMulTop_of_isSMulRegular (quotient_regular rel ha)

end Regular

end Masullo.Foundations.PrismaticSite.LocalizedWeights
