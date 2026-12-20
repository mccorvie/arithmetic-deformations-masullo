module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Bridge
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Reduction
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Mathlib.RingTheory.Smooth.Basic

/-! Complete, Part II, Chapter 1.

Lemma II.1.5.2.1, p. 153 and Lemma II.1.6.2.1, p. 155. Reduction modulo a power of `Jₙ` for
`n > 1` before completing, and completeness of the affine Čech–Alexander complex for the
scalar ideals `Iˢ𝔣ₛ` at a fixed generating set.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline SimplexCategory
open scoped TensorProduct Pointwise Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}
section CartierHelpers
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}

private theorem cartier_h_weight_shift (d : ℕ → A) (r n s : ℕ) (hn : 2 ≤ n) (hs : 0 < s) :
    ∃ u : A, MixedOrders.weight d (r + n * s) = MixedOrders.weight d r * d n ^ s * u := by
  unfold MixedOrders.weight
  have h1 : ∏ m ∈ Finset.Icc 2 (r + n * s), d m ^ (r / m + if m = n then s else 0) ∣
      ∏ m ∈ Finset.Icc 2 (r + n * s), d m ^ ((r + n * s) / m) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun m hm => pow_dvd_pow _ ?_
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    split_ifs with h
    · subst h
      rw [show r + m * s = r + s * m by ring, Nat.add_mul_div_right _ _ hm0]
    · exact Nat.div_le_div_right (Nat.le_add_right _ _)
  have h2 : ∏ m ∈ Finset.Icc 2 (r + n * s), d m ^ (r / m + if m = n then s else 0) =
      (∏ m ∈ Finset.Icc 2 r, d m ^ (r / m)) * d n ^ s := by
    simp only [pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    · symm
      refine Finset.prod_subset (Finset.Icc_subset_Icc le_rfl (Nat.le_add_right _ _)) ?_
      intro m hm hm'
      have : r < m := by
        simp only [Finset.mem_Icc, not_and, not_le] at hm'
        have := (Finset.mem_Icc.mp hm).1
        exact hm' this
      rw [Nat.div_eq_of_lt this, pow_zero]
    · have hmem : n ∈ Finset.Icc 2 (r + n * s) := Finset.mem_Icc.mpr ⟨hn, by nlinarith⟩
      simp only [pow_ite, pow_zero]
      rw [Finset.prod_ite_eq']
      simp only [hmem, ↓reduceIte]
  obtain ⟨u, hu⟩ := h1
  exact ⟨u, by rw [hu, h2]⟩

private theorem cartier_h_b_shift (N : Normalized G) (r n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    ∃ u : A, N.b (r + n * s) = N.b r * N.d n ^ s * u :=
  cartier_h_weight_shift N.d r n s hn hs

private theorem cartier_h_cancel {B : Type*} [CommRing B] {c : B} (hc : IsLeftRegular c)
    {x z : B} (h : c * x = c * z) : x = z := hc h

private theorem cartier_h_tau_zero {N : Normalized G} (U : Presentation G R σ) {r s : ℕ}
    (h : r ≤ s)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms))
    (hz : U.tau N s z = 0) : U.tau N r z = 0 := by
  let q := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right h : U.K ^ s ≤ U.K ^ r))
  have he : q.toRingHom.comp (U.tau N s) = U.tau N r := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, Presentation.tau_algebraMap]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  rw [← he, RingHom.comp_apply, hz, map_zero]

end CartierHelpers

section Cartier
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. For c = dₙˢ with n > 1 we have G_{r+ns} ⊆ cGᵣ, so
by cancellation in S⁻¹P the colon ideals (G_{r+ns} : c) are cofinal with the Gᵣ. -/
theorem Presentation.cartier_colonShrinks (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    (U.system N ch).ColonShrinks (algebraMap A F (N.d n ^ s)) := by
  have hreg : IsLeftRegular (algebraMap A F (N.d n ^ s)) := by
    have hu : IsUnit (algebraMap A (Localization
        (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) (N.d n ^ s)) := by
      rw [map_pow]
      refine IsUnit.pow _ ?_
      rw [IsScalarTower.algebraMap_apply A (MvPolynomial σ A)]
      exact IsLocalization.map_units _
        (⟨algebraMap A (MvPolynomial σ A) (N.d n), N.d n, Submonoid.subset_closure
          (Or.inr ⟨n, hn, rfl⟩), rfl⟩ :
          Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
    intro x y hxy
    apply Subtype.ext
    exact hu.isRegular.left (congrArg Subtype.val hxy)
  intro r
  refine ⟨r + n * s, Nat.le_add_right _ _, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  obtain ⟨u, hu⟩ := cartier_h_b_shift N (r + 1) n s hn hs
  have hb : (r + n * s) + 1 = (r + 1) + n * s := by ring
  have hxy' : algebraMap A F (N.d n ^ s) * x =
      algebraMap A F (N.d n ^ s) * (algebraMap A F (N.b (r + 1)) * (algebraMap A F u * y)) := by
    rw [hb, hu, map_mul, map_mul] at hxy
    calc _ = _ := hxy.symm
      _ = _ := by ring
  have hx' := cartier_h_cancel hreg hxy'
  rw [hx']
  refine (mem_weightedKernel_iff _ _ _).mpr ⟨algebraMap A F u * y, ?_, rfl⟩
  have hy' : U.eta N ch (r + 1) y = 0 :=
    cartier_h_tau_zero (N := N) U (by omega) y.val hy
  rw [map_mul, hy', mul_zero]

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. Multiplication by c = dₙˢ is injective on the
factorial completion D. -/
theorem Presentation.cartier_regular (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    Function.Injective ((U.system N ch).of (algebraMap A F (N.d n ^ s)) * ·) :=
  (U.system N ch).regular_of_colonShrinks _ (U.cartier_colonShrinks N ch n s hn hs)

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The same colon bound on the scalar tower Iʳ𝔣ᵣ,
where dₙ occurs in bᵣ with multiplicity ⌊r/n⌋. -/
theorem Normalized.scalar_colonShrinks (N : Normalized G) (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    N.coefficients.ColonShrinks (N.d n ^ s) := by
  have hreg : IsLeftRegular (N.d n ^ s) := (N.regular n hn).pow s
  intro r
  refine ⟨r + n * s, Nat.le_add_right _ _, fun x hx => ?_⟩
  change N.d n ^ s * x ∈ G.I ^ (r + n * s + 1) * factorialIdeal G (r + n * s + 1) at hx
  change x ∈ G.I ^ (r + 1) * factorialIdeal G (r + 1)
  rcases N.principal with hI | ⟨h, _, hI⟩
  · rw [hI, Ideal.bot_pow (Nat.succ_ne_zero _), Ideal.bot_mul,
      Ideal.mem_bot] at hx
    rw [hI, Ideal.bot_pow (Nat.succ_ne_zero _), Ideal.bot_mul, Ideal.mem_bot]
    exact hreg (hx.trans (mul_zero _).symm)
  · rw [hI, Ideal.span_singleton_pow, N.factorialIdeal_eq, Ideal.span_singleton_mul_span_singleton,
      Ideal.mem_span_singleton'] at hx
    rw [hI, Ideal.span_singleton_pow, N.factorialIdeal_eq, Ideal.span_singleton_mul_span_singleton,
      Ideal.mem_span_singleton']
    obtain ⟨y, hy⟩ := hx
    obtain ⟨u, hu⟩ := cartier_h_b_shift N (r + 1) n s hn hs
    have hb : (r + n * s) + 1 = (r + 1) + n * s := by ring
    rw [hb, hu] at hy
    refine ⟨h ^ (n * s) * u * y, ?_⟩
    apply cartier_h_cancel hreg
    rw [← hy]
    ring

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. Multiplication by c = dₙˢ is injective on the
coefficient ring H_A. -/
theorem Normalized.scalar_regular (N : Normalized G) (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    Function.Injective (N.coefficients.of (N.d n ^ s) * ·) :=
  N.coefficients.regular_of_colonShrinks _ (N.scalar_colonShrinks n s hn hs)

section Maps
variable {T : Type*} [CommRing T] (S : Masullo.System T) (cc : T)

/-- Paper: Complete Equation (II.1.5.2.1), p. 153. The natural map from the quotient of the ring
by c to the quotient of its factorial completion by c. -/
@[expose] def quotientLimitMap :
    T ⧸ Ideal.span {cc} →+* S.limit ⧸ Ideal.span {S.of cc} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {S.of cc})).comp S.of) fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- Paper: Complete Equation (II.1.5.2.1), p. 153. The natural map sends a class to the class of
its constant family. -/
theorem quotientLimitMap_mk (x : T) :
    quotientLimitMap S cc (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (S.of x) := by rfl

end Maps

section CartierBijective

private theorem cartier_h_bijective {T : Type*} [CommRing T] (S : Masullo.System T) (c : T)
    (hc : S.ColonShrinks c) (r0 : ℕ) (hl : ∀ n, r0 ≤ n → S.level n ≤ Ideal.span {c}) :
    Function.Bijective (quotientLimitMap S c) := by
  set S' := S.addIdeal (Ideal.span {c}) with hS'
  have hlev : ∀ n, r0 ≤ n → S'.level n = Ideal.span {c} := fun n hn =>
    sup_eq_right.mpr (hl n hn)
  have hΦ := (S.quotientAddIdealEquiv c hc).bijective
  have hcomp : (S.quotientAddIdealEquiv c hc) ∘ (quotientLimitMap S c) ∘ Ideal.Quotient.mk _ =
      S'.of := by
    funext t
    simp only [Function.comp_apply]
    rw [quotientLimitMap_mk, S.quotientAddIdealEquiv_mk, S.addIdealMap_of]
  rw [← Function.Bijective.of_comp_iff' hΦ]
  refine ⟨?_, ?_⟩
  · change Function.Injective ((S.quotientAddIdealEquiv c hc).toRingHom.comp
      (quotientLimitMap S c))
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 : S'.of t = 0 := by
      rw [← hcomp]
      exact hz
    have h2 : (S'.of t).val r0 = 0 := by rw [h1]; rfl
    have h3 : t ∈ S'.level r0 := Ideal.Quotient.eq_zero_iff_mem.mp h2
    rw [hlev r0 le_rfl] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  · intro x
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.val r0)
    refine ⟨Ideal.Quotient.mk _ t, ?_⟩
    have : S'.of t = x := by
      apply Subtype.ext
      funext n
      show Ideal.Quotient.mk _ t = x.val n
      rcases le_total n r0 with hn | hn
      · rw [← S'.compat x hn, ← ht, Ideal.Quotient.factor_mk]
      · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
        have h1 := S'.compat x hn
        rw [← hb, Ideal.Quotient.factor_mk, ← ht, Ideal.Quotient.eq] at h1
        rw [← hb, Ideal.Quotient.eq]
        rw [hlev r0 le_rfl] at h1
        rw [hlev n hn]
        exact (Ideal.neg_mem_iff _).mp (by simpa using h1)
    rw [← this, ← hcomp]
    rfl

end CartierBijective

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The first comparison of (II.1.5.2.1):
F/cF ≅ D/cD for c = dₙˢ, n > 1. -/
theorem Presentation.cartier_bijective (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    Function.Bijective
      (quotientLimitMap (U.system N ch) (algebraMap A F (N.d n ^ s))) := by
  refine cartier_h_bijective _ _ (U.cartier_colonShrinks N ch n s hn hs) (n * s) ?_
  intro k hk x hx
  obtain ⟨y, -, hxy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  have hk' : k + 1 = (k + 1 - n * s) + n * s := by omega
  obtain ⟨u, hu⟩ := cartier_h_b_shift N (k + 1 - n * s) n s hn hs
  rw [← hxy, hk', hu]
  exact Ideal.mem_span_singleton.mpr
    (Dvd.dvd.mul_right (map_dvd (algebraMap A _)
      (Dvd.dvd.mul_right (dvd_mul_left _ _) _)) y)

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The second comparison of (II.1.5.2.1):
A/cA ≅ H_A/cH_A. -/
theorem Normalized.scalar_bijective (N : Normalized G) (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    Function.Bijective (quotientLimitMap N.coefficients (N.d n ^ s)) := by
  refine cartier_h_bijective N.coefficients (N.d n ^ s) (N.scalar_colonShrinks n s hn hs) (n * s) ?_
  intro k hk x hx
  have hx0 : x ∈ G.I ^ (k + 1) * factorialIdeal G (k + 1) := hx
  have hx' : x ∈ factorialIdeal G (k + 1) := (Ideal.mul_le_right (I := G.I ^ (k + 1)) (J := factorialIdeal G (k + 1))) hx0
  rw [N.factorialIdeal_eq, Ideal.mem_span_singleton'] at hx'
  obtain ⟨y, hy⟩ := hx'
  have hk' : k + 1 = (k + 1 - n * s) + n * s := by omega
  obtain ⟨u, hu⟩ := cartier_h_b_shift N (k + 1 - n * s) n s hn hs
  rw [hk', hu] at hy
  rw [← hy]
  exact Ideal.mem_span_singleton'.mpr ⟨N.b (k + 1 - n * s) * u * y, by ring⟩

end Cartier

section CartierDerived
open CochainComplex.DerivedExtensionScalars
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The hypotheses of the reduction criterion are met
by the regular scalar c = dₙˢ. -/
theorem Presentation.cartier_hypotheses (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    FactorialLimit.ReductionHypotheses (U.system N ch) (Ideal.span {N.d n ^ s} : Ideal A) :=
  Or.inr ⟨N.d n ^ s, (N.regular n hn).pow s, rfl, by
    exact U.cartier_colonShrinks N ch n s hn hs⟩

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The same hypotheses on the scalar tower. -/
theorem Normalized.scalar_hypotheses (N : Normalized G) (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    FactorialLimit.ReductionHypotheses N.coefficients (Ideal.span {N.d n ^ s} : Ideal A) :=
  Or.inr ⟨N.d n ^ s, (N.regular n hn).pow s, rfl, by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      N.scalar_colonShrinks n s hn hs⟩

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. The free resolution [A →^c A] shows that the same
formulas compute derived reduction of D over A. -/
theorem Presentation.cartier_derived (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    letI := FactorialLimit.limitAlgebra (U.system N ch) A
    IsIso ((totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk (Ideal.span {N.d n ^ s} : Ideal A))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (U.system N ch).limit))) :=
  FactorialLimit.derived_discrete _ _ (U.cartier_hypotheses N ch n s hn hs)

/-- Paper: Complete Lemma II.1.5.2.1, p. 153. Derived reduction of the coefficient ring H_A by
c = dₙˢ is computed by the ordinary quotient. -/
theorem Normalized.scalar_derived (N : Normalized G) (n s : ℕ) (hn : 1 < n) (hs : 0 < s) :
    letI := FactorialLimit.limitAlgebra N.coefficients A
    IsIso ((totalDerivedExtensionScalars.{u, u, 0}
        (Ideal.Quotient.mk (Ideal.span {N.d n ^ s} : Ideal A))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A N.coefficients.limit))) :=
  FactorialLimit.derived_discrete _ _ (N.scalar_hypotheses n s hn hs)

end CartierDerived

section RecurrenceHelpers

/-- The recurrence `xₛ - uₛ xₛ₊₁ = yₛ` has a unique solution for every right side. -/
private def gps322_Solves (c : ℕ → A) (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ y : ℕ → M, ∃! x : ℕ → M, ∀ s, x s - c s • x (s + 1) = y s

private theorem gps322_solves_unique {c : ℕ → A} {M : Type*} [AddCommGroup M] [Module A M]
    (h : gps322_Solves c M) {x x' : ℕ → M}
    (hx : ∀ s, x s - c s • x (s + 1) = x' s - c s • x' (s + 1)) : x = x' :=
  (h fun s => x' s - c s • x' (s + 1)).unique hx fun _ => rfl

private theorem gps322_solves_zero {c : ℕ → A} {M : Type*} [AddCommGroup M] [Module A M]
    (h : gps322_Solves c M) {x : ℕ → M} (hx : ∀ s, x s = c s • x (s + 1)) (s : ℕ) : x s = 0 :=
  congrFun (gps322_solves_unique h (x := x) (x' := fun _ => 0) fun s => by
    rw [smul_zero, sub_zero, sub_eq_zero]; exact hx s) s

private theorem gps322_solves_of_subsingleton (c : ℕ → A) (M : Type*) [AddCommGroup M] [Module A M]
    [Subsingleton M] : gps322_Solves c M :=
  fun y => ⟨y, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

private theorem gps322_solves_of_equiv {c : ℕ → A} {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M') (h : gps322_Solves c M) :
    gps322_Solves c M' := by
  intro y
  obtain ⟨x, hx, -⟩ := h fun s => e.symm (y s)
  refine ⟨fun s => e (x s), fun s => ?_, fun x' hx' => funext fun s => ?_⟩
  · dsimp only
    rw [← map_smul, ← map_sub, hx, e.apply_symm_apply]
  · have := gps322_solves_unique h (x := fun s => e.symm (x' s)) (x' := x) fun s => by
      rw [← map_smul, ← map_sub, hx', hx]
    rw [← congrFun this s, e.apply_symm_apply]

/-- A submodule cut out by maps into modules with unique solutions inherits them. -/
private theorem gps322_solves_submodule {c : ℕ → A} {M : Type*} [AddCommGroup M] [Module A M]
    {ι : Type*} {M' : ι → Type*} [∀ i, AddCommGroup (M' i)] [∀ i, Module A (M' i)]
    (f : ∀ i, M →ₗ[A] M' i) (K : Submodule A M) (hK : ∀ x, x ∈ K ↔ ∀ i, f i x = 0)
    (h : gps322_Solves c M) (h' : ∀ i, gps322_Solves c (M' i)) : gps322_Solves c K := by
  intro y
  obtain ⟨x, hx, -⟩ := h fun s => (y s).val
  have hm (s : ℕ) : x s ∈ K := by
    rw [hK]
    intro i
    refine gps322_solves_zero (h' i) (x := fun s => f i (x s)) (fun s => ?_) s
    rw [← map_smul, ← sub_eq_zero, ← map_sub, hx]
    exact (hK _).mp (y s).property i
  refine ⟨fun s => ⟨x s, hm s⟩, fun s => Subtype.ext (hx s), fun x' hx' => funext fun s =>
    Subtype.ext ?_⟩
  exact congrFun (gps322_solves_unique h (x := fun s => (x' s).val) (x' := x) fun s =>
    (congrArg Subtype.val (hx' s)).trans (hx s).symm) s

/-- The product `cₛ ⋯ cₛ₊ₖ₋₁`. -/
private def gps322_prod (c : ℕ → A) (s k : ℕ) : A := ∏ i ∈ Finset.range k, c (s + i)

private theorem gps322_prod_succ' (c : ℕ → A) (s k : ℕ) :
    gps322_prod c s (k + 1) = c s * gps322_prod c (s + 1) k := by
  rw [gps322_prod, Finset.prod_range_succ', mul_comm, Nat.add_zero, gps322_prod]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [add_right_comm, add_assoc])

/-- If `k` consecutive factors annihilate the module then the recurrence is solved by a finite
sum. -/
private theorem gps322_solves_of_annihilated (c : ℕ → A) (M : Type*) [AddCommGroup M] [Module A M]
    (k : ℕ) (hk : ∀ s, ∀ z : M, gps322_prod c s k • z = 0) : gps322_Solves c M := by
  have hiter (x : ℕ → M) (hx : ∀ s, x s = c s • x (s + 1)) (j : ℕ) :
      ∀ s, x s = gps322_prod c s j • x (s + j) := by
    induction j with
    | zero => intro s; rw [gps322_prod, Finset.prod_range_zero, one_smul, add_zero]
    | succ j ih =>
      intro s
      rw [gps322_prod_succ', mul_smul, hx s, ih (s + 1), add_right_comm, add_assoc]
  intro y
  refine ⟨fun s => ∑ j ∈ Finset.range k, gps322_prod c s j • y (s + j), fun s => ?_,
    fun x hx => ?_⟩
  · dsimp only
    rw [Finset.smul_sum]
    have h1 : ∑ j ∈ Finset.range k, c s • gps322_prod c (s + 1) j • y (s + 1 + j) =
        ∑ j ∈ Finset.range k, gps322_prod c s (j + 1) • y (s + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [gps322_prod_succ', mul_smul, add_right_comm, add_assoc]
    rw [h1, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun j => gps322_prod c s j • y (s + j)) k, hk, sub_zero, add_zero,
      gps322_prod, Finset.prod_range_zero, one_smul]
  · set x₀ : ℕ → M := fun s => ∑ j ∈ Finset.range k, gps322_prod c s j • y (s + j) with hx₀
    have h0 : ∀ s, x₀ s - c s • x₀ (s + 1) = y s := by
      intro s
      simp only [hx₀]
      rw [Finset.smul_sum]
      have h1 : ∑ j ∈ Finset.range k, c s • gps322_prod c (s + 1) j • y (s + 1 + j) =
          ∑ j ∈ Finset.range k, gps322_prod c s (j + 1) • y (s + (j + 1)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [gps322_prod_succ', mul_smul, add_right_comm, add_assoc]
      rw [h1, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun j => gps322_prod c s j • y (s + j)) k, hk, sub_zero, add_zero,
        gps322_prod, Finset.prod_range_zero, one_smul]
    funext s
    have hd := hiter (fun s => x s - x₀ s) (fun s => by
      have h1 := hx s
      have h2 := h0 s
      rw [← h1] at h2
      rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
      exact h2.symm) k s
    exact sub_eq_zero.mp (hd.trans (hk s _))

/-- The limit of a tower of rings whose levels have unique solutions has unique solutions. -/
private theorem gps322_solves_limit {F : Type*} [CommRing F] (T : Masullo.System F) [Algebra A F]
    (c : ℕ → A) (h : ∀ n, gps322_Solves c (F ⧸ T.level n)) :
    letI := (T.of.comp (algebraMap A F)).toAlgebra
    gps322_Solves c T.limit := by
  let : Algebra A T.limit := (T.of.comp (algebraMap A F)).toAlgebra
  have hval (a : A) (z : T.limit) (n : ℕ) : (a • z).val n = a • z.val n := by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hstep (a : A) (n : ℕ) (z : F ⧸ T.level (n + 1)) : T.step n (a • z) = a • T.step n z := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  intro y
  choose x hx _ using fun n => h n fun s => (y s).val n
  have hmem (z : ∀ n, F ⧸ T.level n) : z ∈ T.limit ↔ ∀ n, T.step n (z (n + 1)) = z n := by
    unfold Masullo.System.limit
    exact TauCeti.mem_ringTowerLimit
  have hc (n : ℕ) : (fun s => T.step n (x (n + 1) s)) = x n :=
    gps322_solves_unique (h n) fun s => by
      rw [← hstep, ← map_sub, hx, hx]
      exact (hmem _).mp (y s).property n
  refine ⟨fun s => ⟨fun n => x n s, (hmem _).mpr fun n => congrFun (hc n) s⟩, fun s => ?_,
    fun x' hx' => funext fun s => Subtype.ext (funext fun n => ?_)⟩
  · refine Subtype.ext (funext fun n => ?_)
    refine (congrArg (x n s - ·) (hval _ _ n)).trans (hx n s)
  · refine congrFun (gps322_solves_unique (h n) (x := fun s => (x' s).val n) (x' := x n)
      fun s => ?_) s
    rw [hx, ← hx' s, ← hval]
    rfl

end RecurrenceHelpers

section ScalarHelpers

private theorem gps322_weight_mul_dvd (d : ℕ → A) (r s : ℕ) :
    MixedOrders.weight d r * MixedOrders.weight d s ∣ MixedOrders.weight d (r + s) := by
  have hext (t : ℕ) (ht : t ≤ r + s) : MixedOrders.weight d t =
      ∏ m ∈ Finset.Icc 2 (r + s), d m ^ (t / m) := by
    unfold MixedOrders.weight
    refine Finset.prod_subset (Finset.Icc_subset_Icc le_rfl ht) fun m hm hm' => ?_
    have : t < m := by
      simp only [Finset.mem_Icc, not_and, not_le] at hm hm'
      exact hm' hm.1
    rw [Nat.div_eq_of_lt this, pow_zero]
  rw [hext r (Nat.le_add_right _ _), hext s (Nat.le_add_left _ _), hext (r + s) le_rfl,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun m _ => ?_
  rw [← pow_add]
  exact pow_dvd_pow _ Nat.div_add_div_le_add_div

/-- The generator `hˢ⁺¹bₛ₊₁` of the scalar ideal at level `s`. -/
private def gps322_gen (N : Normalized G) (h : A) (s : ℕ) : A := h ^ (s + 1) * N.b (s + 1)

private theorem gps322_gen_level (N : Normalized G) {h : A} (hI : G.I = Ideal.span {h}) (s : ℕ) :
    N.coefficients.level s = Ideal.span {gps322_gen N h s} := by
  change G.I ^ (s + 1) * factorialIdeal G (s + 1) = _
  rw [hI, N.factorialIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  rfl

private theorem gps322_gen_regular (N : Normalized G) {h : A} (hh : IsLeftRegular h) (s : ℕ) :
    IsLeftRegular (gps322_gen N h s) := by
  refine (hh.pow _).mul ?_
  unfold Normalized.b MixedOrders.weight
  refine Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb => ha.mul hb)
    (fun _ _ e => by simpa only [one_mul] using e) fun m hm => ?_
  exact (N.regular m (Finset.mem_Icc.mp hm).1).pow _

private theorem gps322_gen_dvd (N : Normalized G) (h : A) (s : ℕ) :
    gps322_gen N h s ∣ gps322_gen N h (s + 1) :=
  mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (MixedOrders.weight_dvd N.d (Nat.le_succ _))

/-- The quotient of consecutive generators. -/
private def gps322_ratio (N : Normalized G) (h : A) (s : ℕ) : A := (gps322_gen_dvd N h s).choose

private theorem gps322_gen_succ (N : Normalized G) (h : A) (s : ℕ) :
    gps322_gen N h (s + 1) = gps322_gen N h s * gps322_ratio N h s :=
  (gps322_gen_dvd N h s).choose_spec

private theorem gps322_gen_add (N : Normalized G) (h : A) (s k : ℕ) :
    gps322_gen N h (s + k) = gps322_gen N h s *
      ∏ i ∈ Finset.range k, gps322_ratio N h (s + i) := by
  induction k with
  | zero => rw [Finset.prod_range_zero, mul_one, add_zero]
  | succ k ih => rw [← add_assoc, gps322_gen_succ, ih, Finset.prod_range_succ, mul_assoc]

private theorem gps322_dvd_prod (N : Normalized G) {h : A} (hh : IsLeftRegular h) (s k : ℕ) :
    h ^ k * N.b k ∣ ∏ i ∈ Finset.range k, gps322_ratio N h (s + i) := by
  obtain ⟨v, hv⟩ := gps322_weight_mul_dvd N.d (s + 1) k
  refine ⟨v, gps322_gen_regular N hh s ?_⟩
  change gps322_gen N h s * _ = gps322_gen N h s * _
  rw [← gps322_gen_add, gps322_gen, gps322_gen, show s + k + 1 = s + 1 + k by ring]
  change _ * MixedOrders.weight N.d (s + 1 + k) = _ * MixedOrders.weight N.d (s + 1) *
    (_ * MixedOrders.weight N.d k * v)
  rw [hv]
  ring

private theorem gps322_smul_level {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type*}
    (U : Presentation G R σ) (N : Normalized G) (ch : Choice) {h : A} (hI : h ∈ G.I)
    (n : ℕ) {c : A} (hc : h ^ (n + 1) * N.b (n + 1) ∣ c)
    (z : adams N σ ch U.K ⧸ (U.system N ch).level n) : c • z = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨v, rfl⟩ := hc
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk _ (algebraMap A _ _) * _ = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  refine (mem_weightedKernel_iff _ _ _).mpr ⟨algebraMap A _ (h ^ (n + 1)) * (algebraMap A _ v * t),
    ?_, ?_⟩
  · rw [map_mul]
    refine mul_eq_zero_of_left ?_ _
    have h1 : U.eta N ch (n + 1) (algebraMap A _ (h ^ (n + 1))) =
        U.polyJet (n + 1) (algebraMap A _ (h ^ (n + 1))) := by
      rw [← U.tau_algebraMap N]
      refine congrArg (U.tau N (n + 1)) ?_
      exact IsScalarTower.algebraMap_apply A (MvPolynomial σ A) _ _
    rw [h1, Presentation.polyJet, RingHom.comp_apply, map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
    exact Ideal.pow_mem_pow (U.base_le_K (Ideal.mem_map_of_mem _ hI)) _
  · rw [map_mul, map_mul]
    ring

end ScalarHelpers

section StrictLimitHelpers
open CategoryTheory.Pretriangulated

private theorem gps322_product_coord (X : ℕ → CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    Function.Bijective fun (p : (∏ᶜ X).X n) (s : ℕ) => (Pi.π X s).f n p := by
  let H := HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.up ℤ) n
  let e := asIso (piComparison H X) ≪≫ ModuleCat.piIsoPi fun s => H.obj (X s)
  have he (p : (∏ᶜ X).X n) (s : ℕ) : e.hom p s = (Pi.π X s).f n p := by
    have h1 : e.hom p s = Pi.π (fun s => H.obj (X s)) s (piComparison H X p) :=
      ModuleCat.piIsoPi_hom_ker_subtype_apply _ _ _
    rw [h1]
    exact ConcreteCategory.congr_hom (piComparison_comp_π H X s) p
  have hb : Function.Bijective e.hom := e.toLinearEquiv.bijective
  have hf : (fun (p : (∏ᶜ X).X n) (s : ℕ) => (Pi.π X s).f n p) = e.hom :=
    funext fun p => funext fun s => (he p s).symm
  rw [hf]
  exact hb

/-- A tower of complexes whose Milnor sequence is exact in every degree has the expected
derived limit, with the given projections. -/
private theorem gps322_strict_limit (E : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ)
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (j : ∀ s, C ⟶ E.obj ⟨s⟩)
    (hj : ∀ s, j (s + 1) ≫ E.map (homOfLE (Nat.le_succ s)).op = j s)
    (hinj : ∀ n, Function.Injective ((j 0).f n))
    (hker : ∀ n (x : ∀ s, (E.obj ⟨s⟩).X n),
      (∀ s, x s = (E.map (homOfLE (Nat.le_succ s)).op).f n (x (s + 1))) →
        ∃ c, ∀ s, (j s).f n c = x s)
    (hsurj : ∀ n (y : ∀ s, (E.obj ⟨s⟩).X n), ∃ x : ∀ s, (E.obj ⟨s⟩).X n,
      ∀ s, x s - (E.map (homOfLE (Nat.le_succ s)).op).f n (x (s + 1)) = y s) :
    NoetherianAdicCompletion.IsDerivedLimitWithProjections (E ⋙ DerivedCategory.Q)
      (DerivedCategory.Q.obj C) (fun s => DerivedCategory.Q.map (j s)) := by
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let X := fun s : ℕ => E.obj ⟨s⟩
  let t := fun s : ℕ => E.map (homOfLE (Nat.le_succ s)).op
  let d : ∏ᶜ X ⟶ ∏ᶜ X := Pi.lift fun s => Pi.π X s - Pi.π X (s + 1) ≫ t s
  let f : C ⟶ ∏ᶜ X := Pi.lift j
  have hf (s : ℕ) : f ≫ Pi.π X s = j s := Pi.lift_comp_π _ _
  have hd (s : ℕ) : d ≫ Pi.π X s = Pi.π X s - Pi.π X (s + 1) ≫ t s := Pi.lift_comp_π _ _
  have hfd : f ≫ d = 0 := by
    refine Pi.hom_ext _ _ fun s => ?_
    rw [Category.assoc, hd, Preadditive.comp_sub, hf, ← Category.assoc, hf, hj, sub_self,
      zero_comp]
  have hfe (n : ℤ) (c : C.X n) (s : ℕ) : (Pi.π X s).f n (f.f n c) = (j s).f n c :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hf s) n) c
  have hde (n : ℤ) (p : (∏ᶜ X).X n) (s : ℕ) : (Pi.π X s).f n (d.f n p) =
      (Pi.π X s).f n p - (t s).f n ((Pi.π X (s + 1)).f n p) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hd s) n) p
  let S := ShortComplex.mk f d hfd
  have hS : S.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
    have hco := gps322_product_coord X n
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · refine (ShortComplex.moduleCat_exact_iff _).mpr fun p hp => ?_
      obtain ⟨c, hc⟩ := hker n (fun s => (Pi.π X s).f n p) fun s => by
        have h1 := hde n p s
        have h2 : d.f n p = 0 := hp
        rw [h2, map_zero] at h1
        exact (sub_eq_zero.mp h1.symm)
      exact ⟨c, hco.1 (funext fun s => (hfe n c s).trans (hc s))⟩
    · refine (ModuleCat.mono_iff_injective _).mpr fun c c' h => ?_
      have h' : f.f n c = f.f n c' := h
      refine hinj n ?_
      rw [← hfe, ← hfe, h']
    · refine (ModuleCat.epi_iff_surjective _).mpr fun y => ?_
      obtain ⟨x, hx⟩ := hsurj n fun s => (Pi.π X s).f n y
      obtain ⟨p, hp⟩ := hco.2 x
      have hp' (s : ℕ) : (Pi.π X s).f n p = x s := congrFun hp s
      refine ⟨p, hco.1 (funext fun s => ?_)⟩
      refine (hde n p s).trans ?_
      rw [hp', hp']
      exact hx s
  let e := PreservesProduct.iso DerivedCategory.Q X
  have he (s : ℕ) : e.hom ≫ Pi.π (fun s => DerivedCategory.Q.obj (X s)) s =
      DerivedCategory.Q.map (Pi.π X s) := piComparison_comp_π _ _ _
  let T : Triangle (DerivedCategory (ModuleCat.{u} A)) :=
    Triangle.mk (Pi.lift fun s => DerivedCategory.Q.map (j s))
      (Pi.lift fun s : ℕ => Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) s -
        Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) (s + 1) ≫
          (E ⋙ DerivedCategory.Q).map (homOfLE (Nat.le_succ s)).op)
      (e.inv ≫ DerivedCategory.triangleOfSESδ hS)
  have hT₁ (s : ℕ) : T.mor₁ ≫ Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) s =
      DerivedCategory.Q.map (j s) := Pi.lift_comp_π _ _
  have hT₂ (s : ℕ) : T.mor₂ ≫ Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) s =
      Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) s -
        Pi.π (fun s : ℕ => (E ⋙ DerivedCategory.Q).obj ⟨s⟩) (s + 1) ≫
          (E ⋙ DerivedCategory.Q).map (homOfLE (Nat.le_succ s)).op := Pi.lift_comp_π _ _
  have hc₁ : DerivedCategory.Q.map f ≫ e.hom = T.mor₁ := by
    refine Pi.hom_ext _ _ fun s => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map f ≫ ·) (he s)).trans ?_)
    rw [← Functor.map_comp, hf]
    exact (hT₁ s).symm
  have hc₂ : DerivedCategory.Q.map d ≫ e.hom = e.hom ≫ T.mor₂ := by
    refine Pi.hom_ext _ _ fun s => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map d ≫ ·) (he s)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (hT₂ s))).symm
    rw [← Functor.map_comp, hd, Functor.map_sub, Functor.map_comp]
    refine Eq.trans ?_ (Preadditive.comp_sub _ _ _).symm
    exact congrArg₂ (· - ·) (he s).symm
      ((congrArg (· ≫ DerivedCategory.Q.map (t s)) (he (s + 1))).symm.trans (Category.assoc _ _ _))
  refine ⟨e.inv ≫ DerivedCategory.triangleOfSESδ hS,
    isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) T
      (Triangle.isoMk (DerivedCategory.triangleOfSES hS) T (Iso.refl _) e e
        (hc₁.trans (Category.id_comp _).symm) hc₂ ?_).symm⟩
  change DerivedCategory.triangleOfSESδ hS ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) =
    e.hom ≫ e.inv ≫ DerivedCategory.triangleOfSESδ hS
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Solving the Milnor difference on an extension of a tower with unique solutions by a constant
tower. -/
private theorem gps322_extension_solve {C W : Type*} {E : ℕ → Type*} [AddCommGroup C]
    [AddCommGroup W] [∀ s, AddCommGroup (E s)] [Module A W] (c : ℕ → A)
    (t : ∀ s, E (s + 1) →+ E s) (j : ∀ s, C →+ E s) (q : ∀ s, E s →+ W)
    (hj : ∀ s x, t s (j (s + 1) x) = j s x) (hq : ∀ s x, q s (t s x) = c s • q (s + 1) x)
    (hinj : ∀ s, Function.Injective (j s)) (hex : ∀ s, Function.Exact (j s) (q s))
    (hsurj : ∀ s, Function.Surjective (q s))
    (hW : ∀ y : ℕ → W, ∃! x : ℕ → W, ∀ s, x s - c s • x (s + 1) = y s) :
    (∀ x : ∀ s, E s, (∀ s, x s = t s (x (s + 1))) → ∃ z, ∀ s, j s z = x s) ∧
      ∀ y : ∀ s, E s, ∃ x : ∀ s, E s, ∀ s, x s - t s (x (s + 1)) = y s := by
  constructor
  · intro x hx
    have h0 : (fun s => q s (x s)) = fun _ => 0 := (hW fun _ => 0).unique
      (fun s => by rw [← hq, ← hx, sub_self]) fun s => by rw [smul_zero, sub_zero]
    choose z hz using fun s => (hex s (x s)).mp (congrFun h0 s)
    have hs (s : ℕ) : z s = z 0 := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [← ih]
        refine hinj s ?_
        rw [← hj, hz, hz, ← hx]
    exact ⟨z 0, fun s => by rw [← hs s, hz]⟩
  · intro y
    obtain ⟨w, hw, -⟩ := hW fun s => q s (y s)
    choose x hx using fun s => hsurj s (w s)
    have hy (s : ℕ) : ∃ z, j s z = y s - (x s - t s (x (s + 1))) := by
      refine (hex s _).mp ?_
      rw [map_sub, map_sub, hq, hx, hx, hw, sub_self]
    choose z hz using hy
    let v : ℕ → C := fun s => -∑ i ∈ Finset.range s, z i
    have hv (s : ℕ) : v s - v (s + 1) = z s := by
      simp only [v, Finset.sum_range_succ]
      abel
    refine ⟨fun s => x s + j s (v s), fun s => ?_⟩
    dsimp only
    rw [map_add, hj, add_sub_add_comm, ← map_sub, hv, hz]
    abel

end StrictLimitHelpers

section ConeHelpers
open MonoidalCategory CochainComplex

/-- The short complex `A → A → A/K` given by multiplication by `a`, in degree zero. -/
private def gps322_short (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul A A a)) (ModuleCat.ofHom K.mkQ) (by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (Submodule.Quotient.mk_eq_zero K).mpr ?_
    rw [hK]
    exact Ideal.mem_span_singleton'.mpr ⟨x, mul_comm _ _⟩)

private theorem gps322_short_exact (a : A) (K : Ideal A) (hK : K = Ideal.span {a})
    (ha : IsLeftRegular a) : (gps322_short a K hK).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine (ShortComplex.moduleCat_exact_iff _).mpr fun (x : A) hx => ?_
    have h0 : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
    have h1 : x ∈ Ideal.span {a} := hK ▸ h0
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
    exact ⟨y, show a * y = x from (mul_comm _ _).trans hy⟩
  · exact (ModuleCat.mono_iff_injective _).mpr fun x y h => ha h
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective K)

/-- The transition map between two such short complexes. -/
private def gps322_shortMap {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    gps322_short a' K' hK' ⟶ gps322_short a K hK where
  τ₁ := ModuleCat.ofHom (LinearMap.lsmul A A c)
  τ₂ := 𝟙 _
  τ₃ := NoetherianAdicCompletion.quotientFactor hle
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x : A =>
    show a * (c * x) = a' * x by rw [h, mul_assoc])
  comm₂₃ := rfl

private abbrev gps322_complexShort (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  (gps322_short a K hK).map (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0)

private theorem gps322_complexShort_exact (a : A) (K : Ideal A) (hK : K = Ideal.span {a})
    (ha : IsLeftRegular a) : (gps322_complexShort a K hK).ShortExact :=
  (gps322_short_exact a K hK ha).map_of_exact _

/-- The two-term resolution of `A/(a)`. -/
private abbrev gps322_cone (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  mappingCone (gps322_complexShort a K hK).f

private theorem gps322_cone_comm {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    (gps322_complexShort a' K' hK').f ≫
        (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
          (gps322_shortMap h hK hK' hle).τ₂ =
      (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
          (gps322_shortMap h hK hK' hle).τ₁ ≫ (gps322_complexShort a K hK).f :=
  ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapShortComplex.map
    (gps322_shortMap h hK hK' hle)).comm₁₂.symm

/-- The transition map between two-term resolutions. -/
private def gps322_coneMap {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    gps322_cone a' K' hK' ⟶ gps322_cone a K hK :=
  mappingCone.map _ _ _ _ (gps322_cone_comm h hK hK' hle)

/-- The quotient map of the two-term resolution. -/
private def gps322_desc (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    gps322_cone a K hK ⟶ (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A (A ⧸ K)) :=
  mappingCone.descShortComplex (gps322_complexShort a K hK)

/-- The inclusion of degree zero in the two-term resolution. -/
private def gps322_inr (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ) ⟶ gps322_cone a K hK :=
  mappingCone.inr (gps322_complexShort a K hK).f

/-- The projection of the two-term resolution to its term in degree `-1`. -/
private def gps322_proj (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    gps322_cone a K hK ⟶ (((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧) :=
  (mappingCone.triangle (gps322_complexShort a K hK).f).mor₃

private theorem gps322_coneMap_desc {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    gps322_coneMap h hK hK' hle ≫ gps322_desc a K hK = gps322_desc a' K' hK' ≫
        (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
          (NoetherianAdicCompletion.quotientFactor hle) :=
  mappingCone.map_descShortComplex _ _
    ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapShortComplex.map
      (gps322_shortMap h hK hK' hle))

private theorem gps322_inr_desc (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    gps322_inr a K hK ≫ gps322_desc a K hK =
      (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
        (ModuleCat.ofHom K.mkQ) :=
  mappingCone.inr_descShortComplex _

private theorem gps322_inr_coneMap {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    gps322_inr a' K' hK' ≫ gps322_coneMap h hK hK' hle = gps322_inr a K hK := by
  refine (mappingCone.triangleMap _ _ _ _ (gps322_cone_comm h hK hK' hle)).comm₂.trans ?_
  exact (congrArg (· ≫ (mappingCone.triangle (gps322_complexShort a K hK).f).mor₂)
    (CategoryTheory.Functor.map_id (HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0) (ModuleCat.of A A))).trans (Category.id_comp _)

/-- Multiplication by a scalar on the term in degree `-1`. -/
private def gps322_shiftSmul (c : A) :
    (((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A A))⟦(1 : ℤ)⟧) ⟶ (((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧) :=
  (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).map
    ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
      (ModuleCat.ofHom (LinearMap.lsmul A A c)))

private theorem gps322_singleSmul_f (c : A) (m : ℤ) :
    ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
      (ModuleCat.ofHom (LinearMap.lsmul A A c))).f m = c • 𝟙 _ := by
  by_cases hm : m = 0
  · subst hm
    rw [HomologicalComplex.single_map_f_self]
    have h1 : ModuleCat.ofHom (LinearMap.lsmul A A c) = c • 𝟙 (ModuleCat.of A A) := rfl
    rw [h1, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (ModuleCat.of A A) m hm).eq_of_src _ _

private theorem gps322_shiftSmul_f (c : A) (p : ℤ) : (gps322_shiftSmul c).f p = c • 𝟙 _ :=
  gps322_singleSmul_f c (p + 1)

private theorem gps322_coneMap_proj {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    gps322_coneMap h hK hK' hle ≫ gps322_proj a K hK =
      gps322_proj a' K' hK' ≫ gps322_shiftSmul c :=
  (mappingCone.triangleMap _ _ _ _ (gps322_cone_comm h hK hK' hle)).comm₃.symm

private theorem gps322_cone_shortExact (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    (mappingCone.triangleRotateShortComplex (gps322_complexShort a K hK).f).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (mappingCone.triangleRotateShortComplexSplitting (gps322_complexShort a K hK).f n).shortExact

private theorem gps322_flat_single (n : ℤ) : Module.Flat A
    (((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A A)).X n) := by
  by_cases hn : n = 0
  · subst hn
    exact Module.Flat.of_linearEquiv (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of A A)).toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A A) n hn)
    infer_instance

private theorem gps322_kFlat_single : CochainComplex.KFlat
    ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A)) :=
  CochainComplex.KFlatHomotopyTensor.kFlat_unit

private theorem gps322_flat_shift (n : ℤ) : Module.Flat A
    ((((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A A))⟦(1 : ℤ)⟧).X n) :=
  gps322_flat_single (n + 1)

private theorem gps322_kFlat_cone (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    (gps322_cone a K hK).KFlat := by
  refine KFlatTwoOutOfThree.kFlat_X₂
    (mappingCone.triangleRotateShortComplex (gps322_complexShort a K hK).f)
    (gps322_cone_shortExact a K hK) gps322_flat_shift gps322_kFlat_single ?_
  have h1 : CochainComplex.IsStrictlyLE ((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A)) 0 := inferInstance
  have h2 : CochainComplex.IsStrictlyLE (((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧) (-1) :=
    CochainComplex.isStrictlyLE_shift _ 0 1 (-1) (by norm_num)
  have h3 := gps322_flat_shift (A := A)
  exact CochainComplex.KFlat.kFlat_of_flat (((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧) (-1)

end ConeHelpers

section TensorHelpers
open MonoidalCategory CochainComplex

private theorem gps322_whisker_smul (C K : CochainComplex (ModuleCat.{u} A) ℤ) (g : K ⟶ K) (c : A)
    (hg : ∀ p, g.f p = c • 𝟙 _) (n : ℤ) :
    ((tensorLeft C).map g).f n = c • 𝟙 _ := by
  refine HomologicalComplex.mapBifunctor.hom_ext (fun p q h => ?_)
  refine (HomologicalComplex.ι_mapBifunctorMap _ _ _ _ _ _ _ _).trans ?_
  have h1 : C.X p ◁ g.f q = c • 𝟙 _ := by
    rw [hg, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  refine (congrArg (· ≫ _) (CategoryTheory.congr_app
    ((curriedTensor (ModuleCat.{u} A)).map_id (C.X p)) (K.X q))).trans ?_
  refine (Category.id_comp _).trans ((congrArg (· ≫ _) h1).trans ?_)
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  exact congrArg (c • ·) (Category.comp_id _).symm

private theorem gps322_shift_solves {c : ℕ → A} (C : CochainComplex (ModuleCat.{u} A) ℤ)
    (hC : ∀ n, gps322_Solves c (C.X n)) (n : ℤ) :
    gps322_Solves c ((C ⊗ (((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧)).X n) := by
  let e : (C ⊗ (((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧)) ≅ C⟦(1 : ℤ)⟧ :=
    CochainComplex.mapBifunctorShift₂Iso C _ (curriedTensor (ModuleCat.{u} A)) 1 ≪≫
      (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).mapIso (ρ_ C)
  have h1 : gps322_Solves c ((C⟦(1 : ℤ)⟧).X n) := hC (n + 1)
  exact gps322_solves_of_equiv
    ((HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.up ℤ) n).mapIso e).toLinearEquiv.symm h1

private theorem gps322_exists_comparison (T : CochainComplex.DerivedTensor.DerivedTensorProduct A)
    (C : CochainComplex (ModuleCat.{u} A) ℤ) :
    ∃ e : ∀ X : CochainComplex (ModuleCat.{u} A) ℤ, X.KFlat →
        ((T.tensor.obj (DerivedCategory.Q.obj C)).obj (DerivedCategory.Q.obj X) ⟶
          DerivedCategory.Q.obj (C ⊗ X)),
      (∀ X hX, IsIso (e X hX)) ∧
      (∀ X Y hX hY (g : X ⟶ Y),
        (T.tensor.obj (DerivedCategory.Q.obj C)).map (DerivedCategory.Q.map g) ≫ e Y hY =
          e X hX ≫ DerivedCategory.Q.map (C ◁ g)) ∧
      ∀ h, e (𝟙_ _) h ≫ DerivedCategory.Q.map (ρ_ C).hom =
        T.rightUnitor.hom.app (DerivedCategory.Q.obj C) := by
  obtain ⟨P, q, hP, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} C
  have hQq : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have hiso (X : CochainComplex (ModuleCat.{u} A) ℤ) (hX : X.KFlat) :
      IsIso (DerivedCategory.Q.map (q ▷ X)) := by
    have h := CochainComplex.KFlat.kFlat_tright_preserves_quasiIso X hX
      ((HomotopyCategory.quotient _ _).map q)
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff q).2 hq)
    rw [MorphismProperty.inverseImage_iff] at h
    have h' : HomotopyCategory.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ _).map (q ▷ X)) := h
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 h')
  have hcancel {X Y Z : DerivedCategory (ModuleCat.{u} A)} (f : X ⟶ Y) [IsIso f] {g h : Y ⟶ Z}
      (H : f ≫ g = f ≫ h) : g = h := (cancel_epi f).mp H
  have hnat (X Y : CochainComplex (ModuleCat.{u} A) ℤ) (hX : X.KFlat) (hY : Y.KFlat)
      (g : X ⟶ Y) : (T.tensor.obj (DerivedCategory.Q.obj P)).map (DerivedCategory.Q.map g) ≫
        (T.comparison P Y hP hY).hom =
          (T.comparison P X hP hX).hom ≫ DerivedCategory.Q.map (P ◁ g) := by
    have h := T.comparison_naturality (𝟙 P) g hP hP hX hY
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h
    refine h.trans (congrArg (fun f => _ ≫ DerivedCategory.Q.map f) ?_)
    exact id_tensorHom P g
  refine ⟨fun X hX => inv ((T.tensor.map (DerivedCategory.Q.map q)).app (DerivedCategory.Q.obj X)) ≫
    (T.comparison P X hP hX).hom ≫ DerivedCategory.Q.map (q ▷ X), fun X hX => ?_,
    fun X Y hX hY g => ?_, fun h => ?_⟩
  · have := hiso X hX
    infer_instance
  · refine hcancel ((T.tensor.map (DerivedCategory.Q.map q)).app (DerivedCategory.Q.obj X)) ?_
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, hnat X Y hX hY g, Category.assoc, Category.assoc, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, whisker_exchange]
  · refine hcancel ((T.tensor.map (DerivedCategory.Q.map q)).app (DerivedCategory.Q.obj (𝟙_ _))) ?_
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
      rightUnitor_naturality, Functor.map_comp, ← Category.assoc,
      T.rightUnitor_comparison P hP h]
    exact (T.rightUnitor.hom.naturality (DerivedCategory.Q.map q)).symm

private theorem gps322_extendSingle_naturality {X Y : ModuleCat.{u} A} (f : X ⟶ Y) :
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map f ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat Y 0 0 rfl).inv =
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat X 0 0 rfl).inv ≫
        HomologicalComplex.extendMap ((ChainComplex.single₀ (ModuleCat.{u} A)).map f)
          ComplexShape.embeddingDownNat := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  refine HomologicalComplex.to_single_hom_ext ?_
  simp only [HomologicalComplex.comp_f, HomologicalComplex.extendSingleIso_hom_f,
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingDownNat.f 0 = 0 from rfl),
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

end TensorHelpers

section Cech
open SimplexCategory NoetherianAdicCompletion CochainComplex.DerivedTensor
open scoped Simplicial
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]

/-- Paper: Complete Definition II.1.6.1.1, p. 155. A finite subset V ⊂ R generating R as an
A₀-algebra, where R is a smooth (in particular finitely presented) A₀-algebra as fixed in
§II.1.3.1, p. 141. -/
structure Generators (G : Prism A) (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R] where
  elems : Finset R
  adjoin : Algebra.adjoin (A ⧸ G.I) (↑elems : Set R) = ⊤
  smooth : Algebra.Smooth (A ⧸ G.I) R

variable (N : Normalized G) (ch : Choice)

namespace Generators
variable (V : Generators G R)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The a + 1 copies of the variables hit exactly
the chosen generators. -/
theorem range_val (a : ℕ) :
    Set.range (fun i : Fin (a + 1) × {v // v ∈ V.elems} => i.2.val) = (↑V.elems : Set R) := by
  refine Set.eq_of_subset_of_subset ?_ fun x hx => ⟨(0, ⟨x, hx⟩), rfl⟩
  rintro _ ⟨⟨_, v⟩, rfl⟩
  exact v.property

/-- Paper: Complete Definition II.1.6.1.1, p. 155. In degree a the presentation with a + 1 copies
of the variables, T_{j,v} ↦ v for 0 ≤ j ≤ a. -/
@[expose] def presentation (a : ℕ) :
    Presentation G R (Fin (a + 1) × {v // v ∈ V.elems}) where
  finite := inferInstance
  gen i := i.2.val
  adjoin := (congrArg (Algebra.adjoin (A ⧸ G.I)) (V.range_val a)).trans V.adjoin
  smooth := V.smooth

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variable at position j and generator v
evaluates to v. -/
theorem presentation_gen (a : ℕ) (i : Fin (a + 1) × {v // v ∈ V.elems}) :
    (V.presentation a).gen i = i.2.val := by rfl

/-- Paper: Complete Definition II.1.6.1.1, p. 155. An order-preserving θ : [a] → [a'] acts on the
rings by T_{j,v} ↦ T_{θ(j),v}. -/
@[expose] def substitution {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    Substitution (V.presentation a) (V.presentation b) :=
  Substitution.rename (AlgHom.id (A ⧸ G.I) R) (fun i => (θ.toOrderHom i.1, i.2)) fun _ => rfl

/-- Paper: Complete Definition II.1.6.1.1, p. 155. That substitution renames the variables. -/
theorem substitution_hom {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (V.substitution θ).hom =
      MvPolynomial.rename (fun i => (θ.toOrderHom i.1, i.2)) := by rfl

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The induced map of the h-factorial completions
D^a_{U,V} of the successive diagonals. -/
@[expose] def completionMap {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    ((V.presentation a).system N ch).limit →+* ((V.presentation b).system N ch).limit :=
  ((V.presentation a).system N ch).map ((V.presentation b).system N ch)
    ((V.substitution θ).map N ch).toRingHom id monotone_id
    fun n => (V.substitution θ).weighted_le_comap N ch (n + 1)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The completion in degree a as an A-module. -/
@[expose] def completionModule (a : ℕ) : ModuleCat.{u} A :=
  letI := FactorialLimit.limitAlgebra ((V.presentation a).system N ch) A
  ModuleCat.of A ((V.presentation a).system N ch).limit

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The cosimplicial algebra of completed
envelopes D^•_{U,V}, recorded by a cosimplicial A-module together with the identification of
its terms with the completions and the compatibility with the substitutions.
Reconstruction: the cosimplicial structure is bundled rather than constructed, so that the
completeness lemma can be stated before the strict composition of the substitutions is
formalized. -/
structure CechDatum where
  diagram : CosimplicialObject (ModuleCat.{u} A)
  iso (a : ℕ) : diagram.obj ⦋a⦌ ≅ V.completionModule N ch a
  compat {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (x : diagram.obj ⦋a⦌) :
    (iso b).hom (diagram.map θ x) = V.completionMap N ch θ ((iso a).hom x)

section CechFunctorHelpers

private theorem gps322_loc_id {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type*}
    {U : Presentation G R σ} (s : Substitution U U) (hs : ∀ x, s.hom x = x) (M : Submonoid A)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) M)) : s.loc M z = z := by
  refine RingHom.congr_fun (f := (s.loc M).toRingHom) (g := RingHom.id _)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) M)
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Substitution.loc_algebraMap, hs, RingHom.id_apply]

private theorem gps322_loc_comp {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra (A ⧸ G.I) R₁] [Algebra (A ⧸ G.I) R₂] [Algebra (A ⧸ G.I) R₃] {σ₁ σ₂ σ₃ : Type*}
    {U₁ : Presentation G R₁ σ₁} {U₂ : Presentation G R₂ σ₂} {U₃ : Presentation G R₃ σ₃}
    (s : Substitution U₁ U₂) (t : Substitution U₂ U₃) (r : Substitution U₁ U₃)
    (h : ∀ x, r.hom x = t.hom (s.hom x)) (M : Submonoid A)
    (z : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ₁ A) M)) :
    r.loc M z = t.loc M (s.loc M z) := by
  refine RingHom.congr_fun (f := (r.loc M).toRingHom)
    (g := (t.loc M).toRingHom.comp (s.loc M).toRingHom)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ₁ A) M)
      (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Substitution.loc_algebraMap, h]

private theorem gps322_completionMap_val {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (x : ((V.presentation a).system N ch).limit) (n : ℕ)
    (t : adams N _ ch (V.presentation a).K) (ht : Ideal.Quotient.mk _ t = x.val n) :
    (V.completionMap N ch θ x).val n = Ideal.Quotient.mk _ ((V.substitution θ).map N ch t) := by
  change Ideal.quotientMap _ _ _ (x.val n) = _
  rw [← ht]
  exact Ideal.quotientMap_mk

private theorem gps322_completionMap_id (a : ℕ) (x : ((V.presentation a).system N ch).limit) :
    V.completionMap N ch (𝟙 (⦋a⦌ : SimplexCategory)) x = x := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [gps322_completionMap_val N ch V _ x n t ht, ← ht]
  refine congrArg _ (Subtype.ext ?_)
  rw [Substitution.map_val]
  refine gps322_loc_id _ (fun y => ?_) _ _
  rw [Generators.substitution_hom]
  exact MvPolynomial.rename_id_apply y

private theorem gps322_completionMap_comp {a b c : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (η : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌) (x : ((V.presentation a).system N ch).limit) :
    V.completionMap N ch (θ ≫ η) x = V.completionMap N ch η (V.completionMap N ch θ x) := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [gps322_completionMap_val N ch V _ x n t ht,
    gps322_completionMap_val N ch V η _ n _ (gps322_completionMap_val N ch V θ x n t ht).symm]
  refine congrArg _ (Subtype.ext ?_)
  rw [Substitution.map_val, Substitution.map_val, Substitution.map_val]
  refine gps322_loc_comp _ _ _ (fun y => ?_) _ _
  rw [Generators.substitution_hom, Generators.substitution_hom, Generators.substitution_hom,
    MvPolynomial.rename_rename]
  rfl

private theorem gps322_completionMap_of {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (c : A) :
    V.completionMap N ch θ (((V.presentation a).system N ch).of (algebraMap A _ c)) =
      ((V.presentation b).system N ch).of (algebraMap A _ c) := by
  refine Subtype.ext (funext fun n => ?_)
  rw [gps322_completionMap_val N ch V θ _ n (algebraMap A _ c) rfl]
  exact congrArg _ (((V.substitution θ).map N ch).commutes c)

/-- The map of completed modules attached to an operator of simplices. -/
private def gps322_moduleMap {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    V.completionModule N ch a ⟶ V.completionModule N ch b :=
  letI := FactorialLimit.limitAlgebra ((V.presentation a).system N ch) A
  letI := FactorialLimit.limitAlgebra ((V.presentation b).system N ch) A
  ModuleCat.ofHom
    { toFun := V.completionMap N ch θ
      map_add' := (V.completionMap N ch θ).map_add
      map_smul' := fun c x =>
        ((V.completionMap N ch θ).map_mul _ x).trans
          (congrArg (· * V.completionMap N ch θ x) (gps322_completionMap_of N ch V θ c)) }

/-- The cosimplicial module of completed envelopes. -/
private def gps322_diagram : CosimplicialObject (ModuleCat.{u} A) where
  obj Δ := V.completionModule N ch Δ.len
  map {Δ Δ'} θ := gps322_moduleMap N ch V (a := Δ.len) (b := Δ'.len) θ
  map_id Δ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    gps322_completionMap_id N ch V Δ.len x)
  map_comp {Δ₁ Δ₂ Δ₃} θ η := ModuleCat.hom_ext (LinearMap.ext fun x =>
    gps322_completionMap_comp N ch V (a := Δ₁.len) (b := Δ₂.len) (c := Δ₃.len) θ η x)

end CechFunctorHelpers

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The substitutions compose strictly, so the
completions of the successive diagonals form a cosimplicial algebra.
-- TODO(later): needs the strict functoriality of the renamings on the Adams algebras. -/
theorem exists_cechDatum : Nonempty (V.CechDatum N ch) :=
  ⟨{ diagram := gps322_diagram N ch V
     iso := fun _ => Iso.refl _
     compat := fun _ _ => rfl }⟩

namespace CechDatum
variable {V N ch} (dat : V.CechDatum N ch)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. Totalization of the cosimplicial algebra by
normalized cochains: the affine Čech–Alexander complex C_{H_A,V}(R). -/
@[expose] def complex : CochainComplex (ModuleCat.{u} A) ℕ :=
  Masullo.ADIII.normalizedCosimplicialComplex.obj dat.diagram

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The affine Čech–Alexander complex as an object
of the derived category of A-modules. -/
@[expose] def object : DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj (dat.complex.extend ComplexShape.embeddingUpNat)

end CechDatum
end Generators

/-- Paper: Complete Lemma II.1.6.2.1, p. 155. The quotient map A[0] → (A/K)[0] in the derived
category. -/
@[expose] def derivedQuotientMap (K : Ideal A) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      derivedQuotient K :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (ModuleCat.ofHom K.mkQ) ≫
    DerivedCategory.Q.map (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
      (ModuleCat.of A (A ⧸ K)) 0 0 (by simp)).inv

/-- Paper: Complete Lemma II.1.6.2.1, p. 155. The tower of the scalar quotients A/(Iˢ𝔣ₛ) in the
derived category. -/
@[expose] def scalarQuotientSystem : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  Functor.ofOpSequence (X := fun n => derivedQuotient (N.coefficients.level n))
    fun n => derivedQuotientFactor
      (show N.coefficients.level (n + 1) ≤ N.coefficients.level n from
        N.coefficients.anti (Nat.le_succ n))

/-- Paper: Complete Lemma II.1.6.2.1, p. 155. Its term at s is the quotient by the sth scalar
ideal. -/
theorem scalarQuotientSystem_obj (n : ℕ) :
    (scalarQuotientSystem N).obj ⟨n⟩ = derivedQuotient (N.coefficients.level n) := by rfl

/-- Paper: Complete Equation (II.1.6.2.1), p. 155 (notation) and (II.1.6.2.2). The tower of derived
reductions C ⊗ᴸ_A A/(Iˢ𝔣ₛ). -/
@[expose] def scalarTower (K : DerivedCategory (ModuleCat.{u} A)) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  scalarQuotientSystem N ⋙ (canonicalDerivedTensorProduct A).tensor.obj K

/-- Paper: Complete Equation (II.1.6.2.2), p. 155. The canonical map of (II.1.6.2.2) from C to
each of its derived reductions. -/
@[expose] def scalarProjection (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    K ⟶ (scalarTower N K).obj ⟨n⟩ :=
  (canonicalDerivedTensorProduct A).rightUnitor.inv.app K ≫
    ((canonicalDerivedTensorProduct A).tensor.obj K).map
      (derivedQuotientMap (N.coefficients.level n))

section AssemblyHelpers
open MonoidalCategory CochainComplex CochainComplex.DerivedTensor

/-- The two-term resolution of `A/(a)` mapped to the complex representing the derived quotient. -/
private def gps322_resolution (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    gps322_cone a K hK ⟶ ((ChainComplex.single₀ (ModuleCat.{u} A)).obj
      (ModuleCat.of A (A ⧸ K))).extend ComplexShape.embeddingDownNat :=
  gps322_desc a K hK ≫ (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
      (ModuleCat.of A (A ⧸ K)) 0 0 rfl).inv

private theorem gps322_resolution_isIso (a : A) (K : Ideal A) (hK : K = Ideal.span {a})
    (ha : IsLeftRegular a) : IsIso (DerivedCategory.Q.map (gps322_resolution a K hK)) := by
  have h1 : IsIso (DerivedCategory.Q.map (gps322_desc a K hK)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (mappingCone.quasiIso_descShortComplex (gps322_complexShort_exact a K hK ha))
  have h2 : DerivedCategory.Q.map (gps322_resolution a K hK) =
      DerivedCategory.Q.map (gps322_desc a K hK) ≫ DerivedCategory.Q.map
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
          (ModuleCat.of A (A ⧸ K)) 0 0 rfl).inv := DerivedCategory.Q.map_comp _ _
  rw [h2]
  infer_instance

private theorem gps322_resolution_naturality {a a' c : A} (h : a' = a * c) {K K' : Ideal A}
    (hK : K = Ideal.span {a}) (hK' : K' = Ideal.span {a'}) (hle : K' ≤ K) :
    DerivedCategory.Q.map (gps322_coneMap h hK hK' hle) ≫
        DerivedCategory.Q.map (gps322_resolution a K hK) =
      DerivedCategory.Q.map (gps322_resolution a' K' hK') ≫
        NoetherianAdicCompletion.derivedQuotientFactor hle := by
  refine ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map ?_)).trans
    (DerivedCategory.Q.map_comp _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (gps322_coneMap_desc h hK hK' hle)).trans ((Category.assoc _ _ _).trans
      ((congrArg (gps322_desc a' K' hK' ≫ ·) (gps322_extendSingle_naturality _)).trans
        (Category.assoc _ _ _).symm)))

private theorem gps322_inr_resolution (a : A) (K : Ideal A) (hK : K = Ideal.span {a}) :
    DerivedCategory.Q.map (gps322_inr a K hK) ≫
        DerivedCategory.Q.map (gps322_resolution a K hK) = derivedQuotientMap K := by
  refine ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map ?_)).trans
    (DerivedCategory.Q.map_comp _ _)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (gps322_inr_desc a K hK))

/-- The tower of two-term resolutions. -/
private def gps322_coneTower {h : A} (hI : G.I = Ideal.span {h}) :
    ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  Functor.ofOpSequence
    (X := fun s => gps322_cone (gps322_gen N h s) _ (gps322_gen_level N hI s))
    fun s => gps322_coneMap (gps322_gen_succ N h s) (gps322_gen_level N hI s)
      (gps322_gen_level N hI (s + 1)) (N.coefficients.anti (Nat.le_succ s))

private theorem gps322_coneTower_map {h : A} (hI : G.I = Ideal.span {h}) (s : ℕ) :
    (gps322_coneTower N hI).map (homOfLE (Nat.le_succ s)).op =
      gps322_coneMap (gps322_gen_succ N h s) (gps322_gen_level N hI s)
        (gps322_gen_level N hI (s + 1)) (N.coefficients.anti (Nat.le_succ s)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

/-- The inclusion of `C` in its tensor product with a resolution. -/
private def gps322_unit {h : A} (hI : G.I = Ideal.span {h})
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (s : ℕ) :
    C ⟶ (gps322_coneTower N hI ⋙ tensorLeft C).obj ⟨s⟩ :=
  (ρ_ C).inv ≫ C ◁ gps322_inr (gps322_gen N h s) _ (gps322_gen_level N hI s)

private theorem gps322_strict_tower {h : A} (hI : G.I = Ideal.span {h})
    (C : CochainComplex (ModuleCat.{u} A) ℤ)
    (hC : ∀ n, gps322_Solves (gps322_ratio N h) (C.X n)) :
    NoetherianAdicCompletion.IsDerivedLimitWithProjections
      ((gps322_coneTower N hI ⋙ tensorLeft C) ⋙ DerivedCategory.Q) (DerivedCategory.Q.obj C)
      (fun s => DerivedCategory.Q.map (gps322_unit N hI C s)) := by
  let E := gps322_coneTower N hI ⋙ tensorLeft C
  let pr := fun s : ℕ => C ◁ gps322_proj (gps322_gen N h s) _ (gps322_gen_level N hI s)
  have hses (s : ℕ) := KFlatTwoOutOfThree.tensor_shortExact C _
    (gps322_cone_shortExact (gps322_gen N h s) _ (gps322_gen_level N hI s)) gps322_flat_shift
  have hsesn (s : ℕ) (n : ℤ) := (hses s).map_of_exact
    (HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.up ℤ) n)
  have hj (s : ℕ) : gps322_unit N hI C (s + 1) ≫ E.map (homOfLE (Nat.le_succ s)).op =
      gps322_unit N hI C s := by
    have h1 : E.map (homOfLE (Nat.le_succ s)).op = C ◁ gps322_coneMap (gps322_gen_succ N h s)
        (gps322_gen_level N hI s) (gps322_gen_level N hI (s + 1))
        (N.coefficients.anti (Nat.le_succ s)) :=
      congrArg (C ◁ ·) (gps322_coneTower_map N hI s)
    refine (congrArg (_ ≫ ·) h1).trans ((Category.assoc _ _ _).trans
      (congrArg ((ρ_ C).inv ≫ ·) ?_))
    exact ((whiskerLeft_comp _ _ _).symm.trans (congrArg (C ◁ ·) (gps322_inr_coneMap _ _ _ _)))
  have hq (s : ℕ) : E.map (homOfLE (Nat.le_succ s)).op ≫ pr s =
      pr (s + 1) ≫ C ◁ gps322_shiftSmul (gps322_ratio N h s) := by
    have h1 : E.map (homOfLE (Nat.le_succ s)).op = C ◁ gps322_coneMap (gps322_gen_succ N h s)
        (gps322_gen_level N hI s) (gps322_gen_level N hI (s + 1))
        (N.coefficients.anti (Nat.le_succ s)) :=
      congrArg (C ◁ ·) (gps322_coneTower_map N hI s)
    refine (congrArg (· ≫ _) h1).trans ((whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (C ◁ ·) (gps322_coneMap_proj _ _ _ _)).trans (whiskerLeft_comp _ _ _)))
  have hρ (n : ℤ) : Function.Bijective ((ρ_ C).inv.f n) :=
    ((HomologicalComplex.eval (ModuleCat.{u} A) (ComplexShape.up ℤ) n).mapIso
      (ρ_ C)).symm.toLinearEquiv.bijective
  have hinj (s : ℕ) (n : ℤ) : Function.Injective ((gps322_unit N hI C s).f n) := by
    have h1 := (ModuleCat.mono_iff_injective _).mp (hsesn s n).mono_f
    exact h1.comp (hρ n).1
  have hsurj (s : ℕ) (n : ℤ) : Function.Surjective ((pr s).f n) :=
    (ModuleCat.epi_iff_surjective _).mp (hsesn s n).epi_g
  have hex (s : ℕ) (n : ℤ) : Function.Exact ((gps322_unit N hI C s).f n) ((pr s).f n) := by
    have h1 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hsesn s n).exact
    intro x
    refine (h1 x).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨(ρ_ C).inv.f n y, hy⟩⟩
    obtain ⟨z, hz⟩ := (hρ n).2 y
    exact ⟨z, (congrArg _ hz).trans hy⟩
  have key (n : ℤ) := gps322_extension_solve (gps322_ratio N h)
    (fun s => ((E.map (homOfLE (Nat.le_succ s)).op).f n).hom.toAddMonoidHom)
    (fun s => ((gps322_unit N hI C s).f n).hom.toAddMonoidHom)
    (fun s => ((pr s).f n).hom.toAddMonoidHom)
    (fun s x => ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hj s) n) x)
    (fun s x => (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hq s) n) x).trans
      (ConcreteCategory.congr_hom (gps322_whisker_smul C _ _ _ (gps322_shiftSmul_f _) n) _))
    (fun s => hinj s n) (fun s => hex s n) (fun s => hsurj s n) (gps322_shift_solves C hC n)
  exact gps322_strict_limit E C (gps322_unit N hI C) hj (hinj 0) (fun n => (key n).1)
    fun n => (key n).2

end AssemblyHelpers

section DerivedLimitHelpers
open MonoidalCategory CochainComplex CochainComplex.DerivedTensor

/-- A compatible family of isomorphisms onto a tower exhibits its source as the derived limit. -/
private theorem gps322_constant_limit {F : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A)}
    {K : DerivedCategory (ModuleCat.{u} A)} (p : ∀ s : ℕ, K ⟶ F.obj ⟨s⟩)
    (hp : ∀ s, p (s + 1) ≫ F.map (homOfLE (Nat.le_succ s)).op = p s) (hi : ∀ s, IsIso (p s)) :
    NoetherianAdicCompletion.IsDerivedLimitWithProjections F K p := by
  obtain ⟨C, ⟨eC⟩⟩ : ∃ C : CochainComplex (ModuleCat.{u} A) ℤ,
      Nonempty (DerivedCategory.Q.obj C ≅ K) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso K⟩⟩
  let E : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ := (Functor.const ℕᵒᵖ).obj C
  have h1 := gps322_strict_limit E C (fun _ => 𝟙 C) (fun _ => Category.id_comp _)
    (fun _ _ _ h => h)
    (fun n x hx => ⟨x 0, fun s => by
      have h2 (s : ℕ) : x s = x (s + 1) := hx s
      change x 0 = x s
      induction s with
      | zero => rfl
      | succ s ih => exact ih.trans (h2 s)⟩)
    (fun n y => by
      let z : ℕ → C.X n := fun s => -∑ i ∈ Finset.range s, y i
      refine ⟨z, fun s => ?_⟩
      change z s - z (s + 1) = y s
      simp only [z, Finset.sum_range_succ]
      abel)
  let φ (s : ℕ) : (E ⋙ DerivedCategory.Q).obj ⟨s⟩ ≅ F.obj ⟨s⟩ := eC ≪≫ asIso (p s)
  let η : E ⋙ DerivedCategory.Q ⟶ F := NatTrans.ofOpSequence (fun s => (φ s).hom) fun s => by
    have h2 : (E ⋙ DerivedCategory.Q).map (homOfLE (Nat.le_succ s)).op = 𝟙 _ :=
      DerivedCategory.Q.map_id C
    rw [h2, Category.id_comp]
    exact (congrArg (eC.hom ≫ ·) (hp s)).symm.trans (Category.assoc _ _ _).symm
  let e : E ⋙ DerivedCategory.Q ≅ F := NatIso.ofComponents (fun s => φ s.unop)
    fun f => η.naturality f
  have h3 := (h1.ofNatIso e).ofIso eC
  have h4 : (fun s : ℕ => eC.inv ≫ DerivedCategory.Q.map (𝟙 C) ≫ e.hom.app ⟨s⟩) = p := by
    funext s
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact eC.inv_hom_id_assoc (p s)
  rwa [h4] at h3

private theorem gps322_scalarQuotientSystem_map (s : ℕ) :
    (scalarQuotientSystem N).map (homOfLE (Nat.le_succ s)).op =
      NoetherianAdicCompletion.derivedQuotientFactor (N.coefficients.anti (Nat.le_succ s)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem gps322_derivedQuotientMap_factor {K K' : Ideal A} (h : K' ≤ K) :
    derivedQuotientMap K' ≫ NoetherianAdicCompletion.derivedQuotientFactor h =
      derivedQuotientMap K := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (gps322_extendSingle_naturality _).symm).trans
      (DerivedCategory.Q.map_comp _ _)))).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine congrArg (· ≫ _) ?_
  exact ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_comp _ _).symm.trans rfl

private theorem gps322_scalarProjection_comp (K : DerivedCategory (ModuleCat.{u} A)) (s : ℕ) :
    scalarProjection N K (s + 1) ≫ (scalarTower N K).map (homOfLE (Nat.le_succ s)).op =
      scalarProjection N K s := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
  rw [gps322_scalarQuotientSystem_map]
  exact gps322_derivedQuotientMap_factor _

private theorem gps322_derivedQuotientMap_isIso {K : Ideal A} (hK : K = ⊥) :
    IsIso (derivedQuotientMap K) := by
  have h1 : IsIso (ModuleCat.ofHom K.mkQ) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, Submodule.mkQ_surjective K⟩
    refine (injective_iff_map_eq_zero K.mkQ).mpr fun x hx => ?_
    have h2 : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
    rw [hK] at h2
    exact (Submodule.mem_bot A).mp h2
  unfold derivedQuotientMap
  infer_instance

private theorem gps322_limit_bot (hI : G.I = ⊥) (K : DerivedCategory (ModuleCat.{u} A)) :
    NoetherianAdicCompletion.IsDerivedLimitWithProjections (scalarTower N K) K
      (scalarProjection N K) := by
  refine gps322_constant_limit _ (gps322_scalarProjection_comp N K) fun s => ?_
  have h1 : N.coefficients.level s = ⊥ := by
    change G.I ^ (s + 1) * factorialIdeal G (s + 1) = ⊥
    rw [hI, Ideal.bot_pow (Nat.succ_ne_zero _), Ideal.bot_mul]
  have h2 := gps322_derivedQuotientMap_isIso h1
  have h3 : IsIso ((canonicalDerivedTensorProduct A).rightUnitor.inv.app K) := inferInstance
  have h4 : IsIso (((canonicalDerivedTensorProduct A).tensor.obj K).map
    (derivedQuotientMap (N.coefficients.level s))) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h4

private theorem gps322_limit_span {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (C : CochainComplex (ModuleCat.{u} A) ℤ)
    (hC : ∀ n, gps322_Solves (gps322_ratio N h) (C.X n)) :
    NoetherianAdicCompletion.IsDerivedLimitWithProjections
      (scalarTower N (DerivedCategory.Q.obj C)) (DerivedCategory.Q.obj C)
      (scalarProjection N (DerivedCategory.Q.obj C)) := by
  let T := canonicalDerivedTensorProduct A
  let TC := T.tensor.obj (DerivedCategory.Q.obj C)
  let P := fun s : ℕ => gps322_cone (gps322_gen N h s) _ (gps322_gen_level N hI s)
  have hP (s : ℕ) : (P s).KFlat := gps322_kFlat_cone _ _ _
  obtain ⟨e, he, hen, heu⟩ := gps322_exists_comparison T C
  let r := fun s : ℕ => gps322_resolution (gps322_gen N h s) _ (gps322_gen_level N hI s)
  have hr (s : ℕ) : IsIso (DerivedCategory.Q.map (r s)) :=
    gps322_resolution_isIso _ _ _ (gps322_gen_regular N hh s)
  let m := fun s : ℕ => gps322_coneMap (gps322_gen_succ N h s) (gps322_gen_level N hI s)
    (gps322_gen_level N hI (s + 1)) (N.coefficients.anti (Nat.le_succ s))
  have hes (s : ℕ) : IsIso (e (P s) (hP s)) := he _ _
  let φ (s : ℕ) : ((gps322_coneTower N hI ⋙ tensorLeft C) ⋙ DerivedCategory.Q).obj ⟨s⟩ ≅
      (scalarTower N (DerivedCategory.Q.obj C)).obj ⟨s⟩ :=
    (@asIso _ _ _ _ (e (P s) (hP s)) (hes s)).symm ≪≫
      TC.mapIso (@asIso _ _ _ _ (DerivedCategory.Q.map (r s)) (hr s))
  have hφ (s : ℕ) : e (P s) (hP s) ≫ (φ s).hom = TC.map (DerivedCategory.Q.map (r s)) :=
    (@asIso _ _ _ _ (e (P s) (hP s)) (hes s)).hom_inv_id_assoc
      (TC.map (DerivedCategory.Q.map (r s)))
  let η : (gps322_coneTower N hI ⋙ tensorLeft C) ⋙ DerivedCategory.Q ⟶
      scalarTower N (DerivedCategory.Q.obj C) :=
    NatTrans.ofOpSequence (fun s => (φ s).hom) fun s => by
      refine (cancel_epi (e (P (s + 1)) (hP (s + 1)))).mp ?_
      have h1 : ((gps322_coneTower N hI ⋙ tensorLeft C) ⋙ DerivedCategory.Q).map
          (homOfLE (Nat.le_succ s)).op = DerivedCategory.Q.map (C ◁ m s) :=
        congrArg (fun f => DerivedCategory.Q.map (C ◁ f)) (gps322_coneTower_map N hI s)
      have h2 : (scalarTower N (DerivedCategory.Q.obj C)).map (homOfLE (Nat.le_succ s)).op =
          TC.map (NoetherianAdicCompletion.derivedQuotientFactor
            (N.coefficients.anti (Nat.le_succ s))) :=
        congrArg TC.map (gps322_scalarQuotientSystem_map N s)
      rw [h1, h2]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (hen _ _ (hP (s + 1)) (hP s) (m s)).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hφ s)).trans ?_)))
      refine (TC.map_comp _ _).symm.trans ((congrArg TC.map
        (gps322_resolution_naturality _ _ _ _)).trans ((TC.map_comp _ _).trans ?_))
      exact (congrArg (· ≫ _) (hφ (s + 1)).symm).trans (Category.assoc _ _ _)
  let ε : (gps322_coneTower N hI ⋙ tensorLeft C) ⋙ DerivedCategory.Q ≅
      scalarTower N (DerivedCategory.Q.obj C) :=
    NatIso.ofComponents (fun s => φ s.unop) fun f => η.naturality f
  have h3 := (gps322_strict_tower N hI C hC).ofNatIso ε
  have h4 : (fun s : ℕ => DerivedCategory.Q.map (gps322_unit N hI C s) ≫ ε.hom.app ⟨s⟩) =
      scalarProjection N (DerivedCategory.Q.obj C) := by
    funext s
    have hU : (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)).KFlat := gps322_kFlat_single
    have hui : IsIso (e (𝟙_ _) hU) := he _ _
    have h5 := hen _ _ hU (hP s) (gps322_inr (gps322_gen N h s) _ (gps322_gen_level N hI s))
    have h6 : DerivedCategory.Q.map (gps322_unit N hI C s) =
        DerivedCategory.Q.map (ρ_ C).inv ≫ DerivedCategory.Q.map
          (C ◁ gps322_inr (gps322_gen N h s) _ (gps322_gen_level N hI s)) :=
      DerivedCategory.Q.map_comp _ _
    refine (cancel_epi (T.rightUnitor.hom.app (DerivedCategory.Q.obj C))).mp ?_
    have h7 : T.rightUnitor.hom.app (DerivedCategory.Q.obj C) ≫
        DerivedCategory.Q.map (ρ_ C).inv = e (𝟙_ _) hU := by
      rw [← heu hU, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have h8 : T.rightUnitor.hom.app (DerivedCategory.Q.obj C) ≫
        scalarProjection N (DerivedCategory.Q.obj C) s =
          TC.map (derivedQuotientMap (N.coefficients.level s)) :=
      T.rightUnitor.hom_inv_id_app_assoc _ _
    refine Eq.trans ?_ h8.symm
    refine (congrArg (fun f => _ ≫ f ≫ _) h6).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h7).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h5.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hφ s)).trans ?_))))))
    exact (TC.map_comp _ _).symm.trans (congrArg TC.map (gps322_inr_resolution _ _ _))
  rwa [h4] at h3

end DerivedLimitHelpers

section CechSolves
variable (V : Generators G R)

private theorem gps322_completion_solves {h : A} (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (a : ℕ) :
    gps322_Solves (gps322_ratio N h) (V.completionModule N ch a) := by
  refine gps322_solves_limit ((V.presentation a).system N ch) (gps322_ratio N h) fun n => ?_
  refine gps322_solves_of_annihilated _ _ (n + 1) fun s z => ?_
  exact gps322_smul_level _ N ch (hI ▸ Ideal.mem_span_singleton_self h) n
    (gps322_dvd_prod N hh s (n + 1)) z

private theorem gps322_normalized_solves {c : ℕ → A} (D : CosimplicialObject (ModuleCat.{u} A))
    (hD : ∀ a : ℕ, gps322_Solves c (D.obj ⦋a⦌)) (a : ℕ) :
    gps322_Solves c (Masullo.ADIII.cosimplicialNormSubmodule D a) := by
  cases a with
  | zero =>
    exact gps322_solves_submodule (ι := Empty) (M' := fun _ => A) (fun i => i.elim) _
      (fun x => ⟨fun _ i => i.elim, fun _ => Submodule.mem_top⟩) (hD 0) fun i => i.elim
  | succ a =>
    refine gps322_solves_submodule (fun i : Fin (a + 1) => (D.map (SimplexCategory.σ i)).hom) _
      (fun x => ?_) (hD (a + 1)) fun _ => hD a
    simp only [Masullo.ADIII.cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem gps322_extend_solves {c : ℕ → A} (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (hK : ∀ a : ℕ, gps322_Solves c (K.X a)) (n : ℤ) :
    gps322_Solves c ((K.extend ComplexShape.embeddingUpNat).X n) := by
  by_cases hn : ∃ a : ℕ, ComplexShape.embeddingUpNat.f a = n
  · obtain ⟨a, ha⟩ := hn
    exact gps322_solves_of_equiv (K.extendXIso ComplexShape.embeddingUpNat ha).symm.toLinearEquiv
      (hK a)
  · have := ModuleCat.subsingleton_of_isZero
      (K.isZero_extend_X ComplexShape.embeddingUpNat n fun a ha => hn ⟨a, ha⟩)
    exact gps322_solves_of_subsingleton _ _

private theorem gps322_cech_solves {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (dat : V.CechDatum N ch) (n : ℤ) :
    gps322_Solves (gps322_ratio N h)
      ((dat.complex.extend ComplexShape.embeddingUpNat).X n) := by
  refine gps322_extend_solves _ (fun a => ?_) n
  have h1 : dat.complex.X a =
      ModuleCat.of A (Masullo.ADIII.cosimplicialNormSubmodule dat.diagram a) :=
    Masullo.ADIII.normalizedCosimplicialComplex_X dat.diagram a
  rw [h1]
  exact gps322_normalized_solves dat.diagram (fun a => gps322_solves_of_equiv
    (dat.iso a).symm.toLinearEquiv (gps322_completion_solves N ch V hh hI a)) a

end CechSolves

variable (V : Generators G R)

/-- Paper: Complete Lemma II.1.6.2.1, p. 155. For a fixed generating set V the map (II.1.6.2.2)
is an equivalence. Case I = 0: the scalar tower is constant up to canonical isomorphism. Case
I = (h) with h regular: each A/(aₛ) with aₛ = hˢbₛ is perfect, each B^a_{U,V,r} is killed by a_r,
and the transition aₛ₊ᵣ/aₛ is a multiple of a_r, so the source tower has zero derived limit.
Smoothness of R over A₀ is part of `Generators`. -/
theorem cech_isDerivedLimit (dat : V.CechDatum N ch) :
    IsDerivedLimitWithProjections (scalarTower N dat.object) dat.object
      (scalarProjection N dat.object) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact gps322_limit_bot N hI _
  · exact gps322_limit_span N hh hI _ (gps322_cech_solves N ch V hh hI dat)

end Cech

section Witness

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The single generator X of the polynomial
algebra over the special fibre, a non-vacuity witness for the Čech–Alexander input. -/
@[expose] def intGenerators : Generators intPrism (Polynomial (ℤ ⧸ intPrism.I)) where
  elems := {Polynomial.X}
  adjoin := by
    rw [Finset.coe_singleton]
    exact Polynomial.adjoin_X
  smooth := smoothPoly _

section LineLevelHelpers

private theorem gps322_rational_cancel {Q : Type*} [CommRing Q] (k : ℕ) (hk : k ≠ 0)
    {x : ℚ ⊗[ℤ] Q} (hx : (k : ℚ ⊗[ℤ] Q) * x = 0) : x = 0 := by
  have h1 : IsUnit (k : ℚ ⊗[ℤ] Q) := by
    have h2 : IsUnit (k : ℚ) := (Nat.cast_ne_zero.mpr hk).isUnit
    simpa only [map_natCast] using h2.map (algebraMap ℚ (ℚ ⊗[ℤ] Q))
  exact h1.mul_right_eq_zero.mp hx

/-- Over the integral prism the reduction is injective and the integer clearing the jets can be
cancelled in the rational jet, so the lower bound holds with constant one. -/
private theorem gps322_intLine_lower (c : Choice)
    (ρ : (linePresentation intPrism).Reduction intNormalized c) (r : ℕ+) :
    (linePresentation intPrism).pdLevels.level r.val ≤
      ((linePresentation intPrism).weighted intNormalized c r.val).map ρ.hom := by
  have hinj : Function.Injective ρ.hom :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (ρ.ker.trans Ideal.map_bot)
  have hlow := ρ.uniform_lower intPrism_isICrystalline r
  have hbr : intNormalized.b r.val = (r.val.factorial : ℤ) := by
    have h1 := intNormalized.mk_b r.val
    rw [← map_natCast (Ideal.Quotient.mk intPrism.I), Ideal.Quotient.eq, intPrism_I,
      Ideal.mem_bot, sub_eq_zero] at h1
    exact h1
  intro x hx
  have hcx := hlow (Submodule.smul_mem_pointwise_smul _
    (cofinalConstant intPrism_isICrystalline r : (linePresentation intPrism).pdEnvelope.object)
    _ hx)
  rw [Presentation.pdLevels_level] at hx
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z, rfl⟩ := ρ.surjective v
  obtain ⟨w, hw, hwz⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.surjective).mp hcx
  obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hw
  have h2 := hinj (hwz.trans (by
    rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_natCast, map_natCast] :
    _ = ρ.hom ((cofinalConstant intPrism_isICrystalline r : adams intNormalized (Fin 2) c _) *
      ((r.val.factorial : adams intNormalized (Fin 2) c _) * z))))
  have h3 : (linePresentation intPrism).eta intNormalized c r.val z = 0 := by
    have h4 := congrArg ((linePresentation intPrism).eta intNormalized c r.val) h2
    rw [map_mul, hy, mul_zero, map_mul, map_mul, map_natCast, map_natCast] at h4
    exact gps322_rational_cancel _ r.val.factorial_ne_zero
      (gps322_rational_cancel _ (cofinalConstant_pos _ _).ne' h4.symm)
  have h5 : algebraMap ℤ _ (intNormalized.b r.val) * z ∈
      (linePresentation intPrism).weighted intNormalized c r.val :=
    (mem_weightedKernel_iff _ _ _).mpr ⟨z, h3, rfl⟩
  have h6 := Ideal.mem_map_of_mem ρ.hom h5
  rw [hbr, map_natCast, map_mul, map_natCast] at h6
  exact h6

end LineLevelHelpers

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. On the
integral line D = ℤ[X]⟨f⟩, f = T − X − 1, the images of the ideals Gᵣ under a reduction are exactly
the ideals r!𝒥^{[r]} (b_r = r!, the rational jet kills precisely the divided degrees ≥ r), so the
cofinality bounds hold with s = r for both choices of Adams algebra. A proper kernel alone supplies
neither a `Reduction` nor its filtration bounds; this is the joint witness for them.
-- TODO(later): needs the Adams algebra reduction of Lemma II.1.3.3.1 on the integral line. -/
theorem intLine_levels (c : Choice) :
    ∃ ρ : (linePresentation intPrism).Reduction intNormalized c,
      ∀ r : ℕ, 0 < r →
        ((linePresentation intPrism).weighted intNormalized c r).map ρ.hom =
          (linePresentation intPrism).pdLevels.level r := by
  obtain ⟨ρ⟩ := (linePresentation intPrism).exists_reduction intNormalized c
  exact ⟨ρ, fun r hr => le_antisymm (ρ.uniform_upper ⟨r, hr⟩) (gps322_intLine_lower c ρ ⟨r, hr⟩)⟩

/-- Paper: Complete Definition II.1.6.1.1, p. 155 and Lemma II.1.6.2.1, p. 155. Joint non-vacuity
over the integral prism, for either choice of Adams algebra: I-crystallinity, separation, a proper
kernel of the line presentation, a cofinal reduction, smoothness of the special fibre, a Čech datum
for a finite generating set, and the substitution of presentations induced by a coface. -/
theorem intJoint (c : Choice) :
    intPrism.IsICrystalline ∧ intPrism.Separated ∧
    (linePresentation intPrism).K ≠ ⊤ ∧
    (∃ ρ : (linePresentation intPrism).Reduction intNormalized c, ρ.Cofinal) ∧
    Algebra.Smooth (ℤ ⧸ intPrism.I) (Polynomial (ℤ ⧸ intPrism.I)) ∧
    Nonempty (intGenerators.CechDatum intNormalized c) ∧
    Nonempty (Substitution (intGenerators.presentation 0) (intGenerators.presentation 1)) := by
  obtain ⟨ρ, hρ⟩ := intLine_levels c
  exact ⟨intPrism_isICrystalline, intPrism_separated, intLine_kernel_ne_top,
    ⟨ρ, (fun r hr => ⟨r, le_rfl, (hρ r hr).ge⟩), fun r hr => (hρ r hr).le⟩,
    intGenerators.smooth, intGenerators.exists_cechDatum intNormalized c,
    ⟨intGenerators.substitution (SimplexCategory.δ (0 : Fin 2))⟩⟩

/-- Paper: Complete Definition II.1.3.1.1, pp. 141–142. The simultaneous requirements on the
polynomial λ-structure of two variables over the binomial integers: special, extending the
λ-operations of the coefficients, and with ψⁿ(Xᵢ) = Xᵢⁿ. This witnesses the substitution
compatibility `Substitution.psi` on two variables, where ψ² X = X² ≠ X.
-- TODO(later): needs the polynomial λ-structure constructed in `DiagonalChart`. -/
theorem intPolyLambda :
    ∃ L : PreLambdaStructure (MvPolynomial (Fin 2) ℤ), L.IsSpecial ∧
      (∀ (n : ℕ) (a : ℤ), L.lambda n (MvPolynomial.C a) =
        MvPolynomial.C (intPrism.lambda.lambda n a)) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ i, L.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n := by
  sorry

end Witness

end Masullo.ADIV.AllOrders
