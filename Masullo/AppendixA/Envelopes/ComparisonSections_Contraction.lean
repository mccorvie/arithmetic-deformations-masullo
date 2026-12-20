module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Masullo.GeneralBases.PDPoly
import Masullo.AppendixA.Envelopes.ComparisonSections_Contraction_Imports

/-! Complete, Appendix A, Lemma A.3.4.2, pp. 485–486.

Integrate in the complementary coordinates of a framed comparison. This adapts the
contraction in JacksonMaps.QuasiIso to unordered embeddings, using the determinant
of the inclusion on exterior symbols. The coefficient calculation uses the factorial
congruences of Part I, EtaleCoordinates.Acyclic. -/

public section
noncomputable section
namespace Masullo.ADI.FramedPresentation
open CategoryTheory
open scoped Classical
local notation "S" => Polynomial ℤ

namespace Normal
open Masullo.ADII
open scoped Pointwise
section Coefficients

open PDPoly
variable {A : Type} [CommRing A] {k : ℕ}
local notation "E" => Fin k →₀ ℕ
local notation "W" => PDPoly A k
local notation "B" => PDPoly.basis A k
local notation "N" => pdSystem (PDPoly.gamma A k)

private theorem filtration_iff (n : ℕ) (p : W) :
    p ∈ (gamma A k).pdFiltration n ↔ ∀ a : E, a.degree < n → (B).repr p a = 0 := by
  change p ∈ ((gamma A k).pdFiltration n).restrictScalars A ↔ _
  rw [pdFiltration_eq_span, Module.Basis.mem_span_image, Finsupp.support_subset_iff]
  simp only [Set.mem_ofPred_eq, not_le]

-- A residue remembers the exact coefficients below degree n and all the
-- higher coefficients modulo n!. The second condition matters for separation.
private theorem congr_iff (n : ℕ) (p q : W) :
    Ideal.Quotient.mk ((N).level n) p = Ideal.Quotient.mk _ q ↔
      (∀ a : E, a.degree < n → (B).repr p a = (B).repr q a) ∧
      ∀ a : E, (n.factorial : A) ∣ (B).repr p a - (B).repr q a := by
  rw [Ideal.Quotient.eq]
  change p - q ∈ (n.factorial : W) • (gamma A k).pdFiltration n ↔ _
  rw [Submodule.mem_smul_pointwise_iff_exists]
  have scale (t : W) (a : E) :
      (B).repr ((n.factorial : W) • t) a = (n.factorial : A) * (B).repr t a := by
    rw [smul_eq_mul, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  constructor
  · rintro ⟨t, ht, he⟩
    have hs (a : E) : (B).repr p a - (B).repr q a = (n.factorial : A) * (B).repr t a := by
      rw [← Finsupp.sub_apply, ← map_sub, ← he, scale]
    refine ⟨fun a ha => sub_eq_zero.mp ?_, fun a => ⟨_, hs a⟩⟩
    rw [hs, (filtration_iff n t).mp ht a ha, mul_zero]
  · rintro ⟨hl, hd⟩
    classical
    choose r hr using hd
    let s := ((B).repr (p - q)).support
    let v := Finsupp.onFinset s (fun a => if a ∈ s then r a else 0)
      (fun a h => by by_contra ha; exact h (ite_eq_right ha))
    have hv (a : E) (ha : a ∉ s) : (B).repr p a - (B).repr q a = 0 := by
      rw [← Finsupp.sub_apply, ← map_sub]
      exact Finsupp.notMem_support_iff.mp ha
    refine ⟨(B).repr.symm v, (filtration_iff _ _).mpr ?_, (B).ext_elem_iff.mpr ?_⟩
    · intro a ha
      have h : a ∉ s := Finsupp.notMem_support_iff.mpr (by
        rw [map_sub, Finsupp.sub_apply, hl a ha, sub_self])
      rw [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, ite_eq_right h]
    · intro a
      rw [scale, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, map_sub, Finsupp.sub_apply]
      split
      · exact (hr a).symm
      · next h => rw [hv a h, mul_zero]

private def coeff (x : (N).limit) (a : E) : A :=
  (B).repr (Quotient.out (x.val (a.degree + 1))) a

private theorem coeff_agrees (x : (N).limit) (n : ℕ) (p : W)
    (hp : x.val n = Ideal.Quotient.mk _ p) (a : E) (ha : a.degree < n) :
    coeff x a = (B).repr p a := by
  have h := (N).compat x (Nat.succ_le_of_lt ha)
  rw [hp, Ideal.Quotient.factor_mk, ← Quotient.out_eq (x.val (a.degree+1))] at h
  exact (((congr_iff _ _ _).mp h).1 a (Nat.lt_succ_self _)).symm

private theorem coeff_ext {x y : (N).limit} (h : ∀ a, coeff x a = coeff y a) : x = y := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (y.val n)
  rw [← hp, ← hq, congr_iff]
  refine ⟨fun a ha => by rw [← coeff_agrees x _ _ hp.symm a ha,
    ← coeff_agrees y _ _ hq.symm a ha, h], fun a => ?_⟩
  let m := n + a.degree + 1
  have hm : n ≤ m := by dsimp [m]; omega
  have ha : a.degree < m := by dsimp [m]; omega
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val m)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y.val m)
  have hx := (N).compat x hm
  have hy := (N).compat y hm
  rw [← hr, Ideal.Quotient.factor_mk, ← hp, congr_iff] at hx
  rw [← hs, Ideal.Quotient.factor_mk, ← hq, congr_iff] at hy
  have he := h a
  rw [coeff_agrees x _ _ hr.symm a ha, coeff_agrees y _ _ hs.symm a ha] at he
  simpa only [he, sub_sub_sub_cancel_left] using dvd_sub (hy.2 a) (hx.2 a)

private theorem coeff_of (p : W) (a : E) : coeff ((N).of p) a = (B).repr p a :=
  coeff_agrees _ (a.degree + 1) p rfl _ (Nat.lt_succ_self _)

private theorem coeff_zero (a : E) : coeff (0 : (N).limit) a = 0 := by
  rw [← map_zero (N).of, coeff_of, map_zero, Finsupp.zero_apply]

private theorem coeff_scale (n : ℕ) (x : (N).limit) (a : E) : coeff (n • x) a = n • coeff x a := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val (a.degree+1))
  have hn : (n • x).val (a.degree+1) = Ideal.Quotient.mk _ (n • p) := by
    rw [map_nsmul, hp]
    rfl
  rw [coeff_agrees _ _ _ hn a (Nat.lt_succ_self _),
    coeff_agrees _ _ _ hp.symm a (Nat.lt_succ_self _), map_nsmul, Finsupp.smul_apply]

private def raiseIndex (i : Fin k) : (E) ↪ (E) :=
  ⟨fun a => a + Finsupp.single i 1, add_left_injective _⟩

private theorem index_cases (i : Fin k) (a : E) :
    a i = 0 ∨ ∃ b, raiseIndex i b = a := by
  by_cases h : a i = 0
  · exact Or.inl h
  · exact Or.inr ⟨a - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))⟩

private def raisePoly (i : Fin k) (p : W) : W :=
  (B).repr.symm (Finsupp.embDomain (raiseIndex i) ((B).repr p))

private theorem raisePoly_apply (i : Fin k) (p : W) (a : E) :
    (B).repr (raisePoly i p) (raiseIndex i a) = (B).repr p a := by
  rw [raisePoly, LinearEquiv.apply_symm_apply, Finsupp.embDomain_apply_self]

private theorem raisePoly_zero (i : Fin k) (p : W) (a : E) (ha : a i = 0) :
    (B).repr (raisePoly i p) a = 0 := by
  rw [raisePoly, LinearEquiv.apply_symm_apply]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨b, rfl⟩
  change (b + Finsupp.single i 1 : E) i = 0 at ha
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_one_ne_zero] at ha

private theorem raisePoly_congr (i : Fin k) (n : ℕ) (p q : W)
    (h : Ideal.Quotient.mk ((N).level n) p = Ideal.Quotient.mk _ q) :
    Ideal.Quotient.mk ((N).level n) (raisePoly i p) = Ideal.Quotient.mk _ (raisePoly i q) := by
  rw [congr_iff] at h ⊢
  constructor
  · intro a ha
    rcases index_cases i a with hz | ⟨b, rfl⟩
    · rw [raisePoly_zero i p a hz, raisePoly_zero i q a hz]
    · rw [raisePoly_apply, raisePoly_apply]
      change (b + Finsupp.single i 1).degree < n at ha
      rw [map_add, Finsupp.degree_single] at ha
      exact h.1 b (by omega)
  · intro a
    rcases index_cases i a with hz | ⟨b, rfl⟩
    · rw [raisePoly_zero i p a hz, raisePoly_zero i q a hz, sub_zero]
      exact dvd_zero _
    · rw [raisePoly_apply, raisePoly_apply]
      exact h.2 b

-- Raising one exponent integrates in this coordinate with zero integration constant.
private theorem integral (i : Fin k) (x : (N).limit) :
    ∃ y : (N).limit, (∀ a, coeff y (raiseIndex i a) = coeff x a) ∧
      ∀ a : E, a i = 0 → coeff y a = 0 := by
  choose p hp using fun n => Ideal.Quotient.mk_surjective (x.val n)
  let y : (N).limit := ⟨fun n => Ideal.Quotient.mk _ (raisePoly i (p n)), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro n
    apply raisePoly_congr
    exact (congrArg (Ideal.Quotient.factor ((N).anti (Nat.le_succ n))) (hp (n+1))).trans
      (((N).compat x (Nat.le_succ n)).trans (hp n).symm)⟩
  refine ⟨y, fun a => ?_, fun a ha => ?_⟩
  · let n := (raiseIndex i a).degree + 1
    have ha : a.degree < n := by
      change a.degree < (a + Finsupp.single i 1).degree + 1
      rw [map_add, Finsupp.degree_single]
      omega
    rw [coeff_agrees y n (raisePoly i (p n)) rfl _ (Nat.lt_succ_self _),
      raisePoly_apply, coeff_agrees _ _ _ (hp n).symm a ha]
  · rw [coeff_agrees y (a.degree+1) (raisePoly i (p _)) rfl _ (Nat.lt_succ_self _),
      raisePoly_zero i _ a ha]

local notation "ι" => System.of (N)
local notation "cst" => RingHom.comp (ι) (algebraMap A W)

private theorem coeff_const (r : A) (a : E) :
    coeff (cst r) a = if (0 : E) = a then r else 0 := by
  have hz : B 0 = 1 := by
    rw [basis_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, (gamma A k).dpow_zero (X_mem_augIdeal A k _),
      Finset.prod_const_one]
  rw [RingHom.comp_apply, coeff_of, Algebra.algebraMap_eq_smul_one, ← hz, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split <;> simp

end Coefficients

section WedgeDet
variable {r n : ℕ}

private def wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem wedgeDet_perm (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * wedgeDet I K := by
  rw [wedgeDet, wedgeDet, ← Matrix.det_permute']
  rfl

private theorem wedgeDet_self {K : Fin r → Fin n} (hK : Function.Injective K) :
    wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [wedgeDet, hM, Matrix.det_one]

private theorem wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    wedgeDet I K = 0 := by
  rw [wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem wedgeDet_orderEmb (K K' : Fin r ↪o Fin n) :
    wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem exists_sort {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    have := congrArg Subtype.val (e.symm.injective hab)
    exact hv this
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

end WedgeDet

namespace Contraction
local notation "Ih" => (Ideal.span (singleton Masullo.ADII.h) : Ideal (Polynomial ℤ))

section
variable {U V : Type} [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
  {k : ℕ}

private theorem mem_pow (n : ℕ) (x : U) :
    h ^ n • x ∈ (Ih ^ n • ⊤ : Submodule S U) := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- Successively correct a primitive modulo powers of h. Every correction is in the
prescribed kernels, and separatedness keeps the limit in those kernels. -/
private theorem lift_primitive [IsPrecomplete Ih U] [IsHausdorff Ih U] [IsHausdorff Ih V]
    (f : U →ₗ[S] V) (pred : V → Prop) (D : Fin k → U →ₗ[S] U) (s : Finset (Fin k))
    (step : ∀ z, pred z → ∃ y w, (∀ j ∈ s, D j y = 0) ∧ pred w ∧ z = f y + h • w)
    (z : V) (hz : pred z) : ∃ y, (∀ j ∈ s, D j y = 0) ∧ f y = z := by
  have hs (v : Subtype pred) : ∃ (y : U) (w : Subtype pred),
      (∀ j ∈ s, D j y = 0) ∧ v.val = f y + h • w.val := by
    obtain ⟨y, w, hy, hw, he⟩ := step _ v.property
    exact ⟨y, ⟨w, hw⟩, hy, he⟩
  choose lift next hker hnext using hs
  let residual (n : ℕ) := next^[n] (⟨z, hz⟩ : Subtype pred)
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, h ^ i • lift (residual i)
  have hsum (n : ℕ) : f (partialSum n) + h ^ n • (residual n).val = z := by
    induction n with
    | zero =>
      simp only [partialSum, Finset.range_zero, Finset.sum_empty, map_zero, pow_zero, one_smul,
        zero_add, residual, Function.iterate_zero_apply]
    | succ n ih =>
      have hr : residual (n+1) = next (residual n) := Function.iterate_succ_apply' _ _ _
      have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
        Finset.sum_range_succ _ _
      rw [ht, map_add, map_smul, pow_succ, mul_smul, hr]
      change f (partialSum n) + h ^ n • f (lift (residual n)) + _ = z
      rw [add_assoc, ← smul_add, ← hnext, ih]
  have hsucc (n : ℕ) : partialSum n ≡ partialSum (n+1) [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
    apply SModEq.symm
    have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
      Finset.sum_range_succ _ _
    rw [SModEq.sub_mem, ht, add_sub_cancel_left]
    exact mem_pow n _
  let seq := AdicCompletion.AdicCauchySequence.mk Ih U partialSum hsucc
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete Ih U) seq.property
  refine ⟨y, fun j hj ↦ ?_, ?_⟩
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : D j (partialSum n) ≡ D j y [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
      refine (SModEq.map (hy n) (D j)).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hz' : D j (partialSum n) = 0 := by
      simp only [partialSum, map_sum, map_smul, hker _ j hj, smul_zero, Finset.sum_const_zero]
    rwa [SModEq.comm, ← hz']
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : f (partialSum n) ≡ f y [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      refine (SModEq.map (hy n) f).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hb : z ≡ f (partialSum n) [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      rw [SModEq.sub_mem, ← hsum n, add_sub_cancel_left]
      exact mem_pow n _
    exact ha.symm.trans hb.symm

private theorem inj_of_reduction [IsHausdorff Ih U] (f : U →ₗ[S] V)
    (reg : IsSMulRegular V h) (hf : ∀ x, f x = 0 → ∃ t, x = h • t) :
    Function.Injective f := by
  have aux (n : ℕ) (x : U) (hx : f x = 0) : ∃ y, x = h ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨t, rfl⟩ := hf x hx
      rw [map_smul] at hx
      obtain ⟨y, rfl⟩ := ih t (reg (hx.trans (smul_zero _).symm))
      exact ⟨y, by rw [pow_succ', mul_smul]⟩
  intro x y he
  apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
  intro n
  obtain ⟨z, hz⟩ := aux n (x-y) (by rw [map_sub, he, sub_self])
  rw [SModEq.sub_mem, hz]
  exact mem_pow n z

variable {F : Type} [AddCommGroup F] (ρ : V →+ F) (D : Fin k → V →ₗ[S] V)

/-- Simultaneous constants in the directions already removed. -/
private def K (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, D j x = 0

/-- Representatives of simultaneous constants on the special fibre. -/
private def K₀ (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, ρ (D j x) = 0

private theorem divide_error (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (s : Finset (Fin k)) (x y : V) (hx : K D s x) (hy : K D s y) (he : ρ x = ρ y) :
    ∃ w, K D s w ∧ x = y + h • w := by
  obtain ⟨w, hw⟩ := (ker (x-y)).mp (by rw [map_sub, he, sub_self])
  refine ⟨w, fun j hj ↦ reg ?_, by rw [← hw, add_sub_cancel]⟩
  change h • D j w = h • (0 : V)
  rw [← map_smul, ← hw, map_sub, hx j hj, hy j hj, sub_self, smul_zero]

/-- An equation in one new direction can be solved inside the previous kernels.
Simultaneously lift the common kernels themselves from precision one. -/
private theorem lift_kernels [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (comm : ∀ i j, Function.Commute (D i) (D j))
    (t : Finset (Fin k))
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K₀ ρ D s x →
      ∃ y, K₀ ρ D s y ∧ ρ (D i y) = ρ x)
    (s : Finset (Fin k)) (hs : s ⊆ t) :
    (∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) ∧
    ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
  have solve (s : Finset (Fin k)) (hs : s ⊆ t)
      (lift : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) :
      ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
    refine fun i hi hni ↦ lift_primitive (D i) (K D s) D s ?_
    intro x hx
    obtain ⟨u, hu, he⟩ := integrate s hs i hi hni x fun j hj ↦ by rw [hx j hj, map_zero]
    obtain ⟨y, hy, hρ⟩ := lift u hu
    obtain ⟨z, hz⟩ := (ker (y-u)).mp (by rw [map_sub, hρ, sub_self])
    have he' : ρ (D i y) = ρ x := by
      rw [← he, ← sub_eq_zero, ← map_sub, ← map_sub, hz, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨w, hw, h⟩ := divide_error ρ D reg ker s x (D i y) hx
      (fun j hj ↦ by rw [comm j i, hy j hj, map_zero]) he'.symm
    exact ⟨y, w, hy, hw, h⟩
  suffices hl : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x from ⟨hl, solve s hs hl⟩
  induction s using Finset.induction_on with
  | empty => exact fun x _ ↦ ⟨x, fun j hj ↦ (Finset.notMem_empty j hj).elim, rfl⟩
  | @insert i s hi ih =>
    have ht := Finset.insert_subset_iff.mp hs
    intro x hx
    obtain ⟨y, hy, he⟩ := ih ht.2 x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨u, hu⟩ := (ker (y-x)).mp (by rw [map_sub, he, sub_self])
    have hz : ρ (D i y) = 0 := by
      rw [← hx i (Finset.mem_insert_self _ _), ← sub_eq_zero, ← map_sub, ← map_sub, hu, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨z, hZ⟩ := (ker _).mp hz
    have hz' : K D s z := by
      intro j hj
      apply reg
      change h • D j z = h • (0 : V)
      rw [← map_smul, ← hZ, comm j i, hy j hj, map_zero, smul_zero]
    obtain ⟨w, hw, hew⟩ := solve s ht.2 (ih ht.2) i ht.1 hi z hz'
    refine ⟨y - h • w, fun j hj ↦ ?_, ?_⟩
    · rw [map_sub, map_smul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hew, hZ, sub_self]
      · rw [hy j hj, hw j hj, smul_zero, sub_self]
    · rw [map_sub, (ker _).mpr ⟨w, rfl⟩, sub_zero, he]

end

section Wedges
variable {k r : ℕ} {V : Type} [AddCommGroup V] [Module S V]
local notation "W" b:arg => (Fin b ↪o Fin k)

private theorem omit_range (J : W (r+1)) (j : Fin (r+1)) :
    Set.range J = insert (J j) (Set.range (j.succAboveOrderEmb.trans J)) := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    by_cases h : l = j
    · exact Or.inl (by rw [h])
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
      exact Or.inr ⟨m, rfl⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨j, rfl⟩
    · exact ⟨j.succAbove m, rfl⟩

private theorem omit_avoids (J : W (r+1)) (j : Fin (r+1)) :
    J j ∉ Set.range (j.succAboveOrderEmb.trans J) := by
  rintro ⟨m, hm⟩
  exact j.succAbove_ne m (J.injective hm)

private theorem insert_coord (I : W r) (i : Fin k) (hi : i ∉ Set.range I) :
    ∃ (J : W (r+1)) (j : Fin (r+1)), J j = i ∧ j.succAboveOrderEmb.trans J = I := by
  let s := Finset.univ.image I
  have hs : (s : Set (Fin k)) = Set.range I := by
    rw [show s = Finset.univ.image I from rfl, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hc : (insert i s).card = r + 1 := by
    rw [Finset.card_insert_of_notMem (by change i ∉ (s : Set _); rwa [hs])]
    rw [show s = Finset.univ.image I from rfl, Finset.card_image_of_injective _ I.injective,
      Finset.card_univ, Fintype.card_fin]
  let J := (insert i s).orderEmbOfFin hc
  have hJ : Set.range J = insert i (Set.range I) := by
    rw [Finset.range_orderEmbOfFin _ hc, Finset.coe_insert, hs]
  obtain ⟨j, hj⟩ : i ∈ Set.range J := hJ.symm ▸ Set.mem_insert _ _
  refine ⟨J, j, hj, OrderEmbedding.eq_of_range_eq ?_⟩
  have hJ' := omit_range J j
  rw [hJ, hj] at hJ'
  have hne := omit_avoids J j
  rw [hj] at hne
  ext x
  by_cases h : x = i
  · subst x; simp only [hne, hi]
  · have := Set.ext_iff.mp hJ' x
    simpa only [Set.mem_insert_iff, h, false_or] using this.symm

private def Avoid (s : Finset (Fin k)) (ω : W r → V) : Prop :=
  ∀ I j, I j ∈ s → ω I = 0

variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem d_hit (ω : W r → V) (J : W (r+1)) (j : Fin (r+1))
    (hω : ∀ I : W r, J j ∈ Set.range I → ω I = 0) :
    δ r ω J = (-1 : ℤ) ^ j.val • D (J j) (ω (j.succAboveOrderEmb.trans J)) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_eq_single j (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
  rw [hω _ ⟨m, congrArg J hm⟩, map_zero, smul_zero]

private theorem kernels_of_avoid (s : Finset (Fin k)) (ω : W r → V)
    (ha : Avoid s ω) (hb : Avoid s (δ r ω)) (I : W r) : K D s (ω I) := by
  intro i hi
  by_cases h : i ∈ Set.range I
  · obtain ⟨j, rfl⟩ := h
    rw [ha I j hi, map_zero]
  obtain ⟨J, j, hj, hI⟩ := insert_coord I i h
  have hd := hb J j (hj.symm ▸ hi)
  rw [d_hit D ω J j (by rintro L ⟨l, hl⟩; exact ha L l (by rw [hl, hj]; exact hi)),
    hI, hj] at hd
  exact (IsUnit.neg (isUnit_one (M := ℤ)) |>.pow j.val).smul_eq_zero.mp hd

/-- Integrate the coefficient of each wedge containing i, with the sign of its
position. The primitive itself uses only wedges omitting i. -/
private theorem remove_coord (s : Finset (Fin k)) (i : Fin k)
    (solve : ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (ω : W (r+1) → V) (ha : Avoid s ω) (hb : Avoid s (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid (insert i s) (ω - δ r η) := by
  have chooseVal (I : W r) : ∃ y : V, K D s y ∧
      (i ∈ Set.range I → y = 0) ∧ (∀ l, I l ∈ s → y = 0) ∧
      ∀ (J : W (r+1)) (j : Fin (r+1)), J j = i → j.succAboveOrderEmb.trans J = I →
        (-1 : ℤ) ^ j.val • D i y = ω J := by
    by_cases h : i ∈ Set.range I
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun J j hj hJ ↦ ?_⟩
      exact (omit_avoids J j (by rw [hj, hJ]; exact h)).elim
    obtain ⟨J, j, hj, rfl⟩ := insert_coord I i h
    have huniq (L : W (r+1)) (l : Fin (r+1)) (hl : L l = i)
        (he : l.succAboveOrderEmb.trans L = j.succAboveOrderEmb.trans J) : L = J := by
      apply OrderEmbedding.eq_of_range_eq
      rw [omit_range L l, omit_range J j, he, hl, hj]
    by_cases hz : ω J = 0
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun L l hl he ↦ ?_⟩
      rw [huniq L l hl he, hz, map_zero, smul_zero]
    obtain ⟨y, hy, hD⟩ := solve (ω J) (kernels_of_avoid D s ω ha hb J)
    refine ⟨(-1 : ℤ) ^ j.val • y, fun l hl ↦ by rw [map_zsmul, hy l hl, smul_zero],
      fun he ↦ (h he).elim, fun l hl ↦ (hz (ha J (j.succAbove l) hl)).elim, ?_⟩
    intro L l hl he
    have e := huniq L l hl he
    subst L
    have hlj : l = j := J.injective (hl.trans hj.symm)
    rw [hlj, map_zsmul, hD, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  choose η hη using chooseVal
  refine ⟨η, fun J j hj ↦ ?_⟩
  rw [Pi.sub_apply, d_hit D η J j (by
    intro I hI
    rcases Finset.mem_insert.mp hj with he | he
    · exact (hη I).2.1 (he ▸ hI)
    · obtain ⟨l, hl⟩ := hI
      exact (hη I).2.2.1 l (by rw [hl]; exact he))]
  rcases Finset.mem_insert.mp hj with he | he
  · rw [he, (hη _).2.2.2 J j he rfl, sub_self]
  · rw [ha J j he, (hη _).1 _ he, smul_zero, sub_self]

end Wedges

section Homology
open ShortComplex
variable {A B : ShortComplex (ModuleCat.{0} S)}

private theorem represent (A : ShortComplex (ModuleCat.{0} S)) (x : A.homology) :
    ∃ a : A.X₂, A.g a = 0 ∧ A.homologyι x = A.pOpcycles a := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective A.homologyπ).mp inferInstance x
  refine ⟨A.iCycles y, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, A.iCycles_g]; rfl
  · rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]

private theorem image_class (φ : A ⟶ B) (x : A.homology) (a : A.X₂)
    (e : A.homologyι x = A.pOpcycles a) :
    B.homologyι (homologyMap φ x) = B.pOpcycles (φ.τ₂ a) := by
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply, e,
    ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply]

private theorem short_iso (φ : A ⟶ B)
    (inject : ∀ a, ∀ b, φ.τ₂ a = B.f b → ∃ c, A.f c = a)
    (surject : ∀ b, B.g b = 0 → ∃ a, A.g a = 0 ∧ ∃ c, B.f c = b - φ.τ₂ a) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  have hi : Mono (homologyMap φ) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, _, ha⟩ := represent A x
    have h := image_class φ x a ha
    rw [hx, map_zero] at h
    obtain ⟨b, hb⟩ := (B.moduleCat_pOpcycles_eq_zero_iff _).mp h.symm
    apply (ModuleCat.mono_iff_injective A.homologyι).mp inferInstance
    rw [ha, map_zero, A.moduleCat_pOpcycles_eq_zero_iff]
    exact inject a b hb.symm
  have he : Epi (homologyMap φ) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨b, hb, hy⟩ := represent B y
    obtain ⟨a, ha, c, hc⟩ := surject b hb
    let z : A.cycles := A.moduleCatCyclesIso.inv ⟨a, ha⟩
    have hz : A.homologyι (A.homologyπ z) = A.pOpcycles a := by
      rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]
      exact congrArg _ (A.moduleCatCyclesIso_inv_iCycles_apply ⟨a, ha⟩)
    refine ⟨A.homologyπ z, (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance ?_⟩
    rw [image_class φ _ _ hz, hy, eq_comm, B.moduleCat_pOpcycles_eq_iff]
    exact ⟨c, hc⟩
  exact isIso_of_mono_of_epi _

/-- A degreewise injection is a quasi-isomorphism if every cycle in its quotient
can be reduced to zero by subtracting a boundary. -/
private theorem quasi_of_quotient {C E : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ E) (inj : ∀ r, Function.Injective (f.f r))
    (reduce : ∀ r (ω : E.X r), (∃ x, f.f (r+1) x = E.d r (r+1) ω) →
      ∃ x y, E.d (r-1) r y = ω - f.f r x) : QuasiIso f := by
  have dd (i j k : ℕ) (y : E.X i) : E.d j k (E.d i j y) = 0 := by
    rw [← ModuleCat.comp_apply, E.d_comp_d]; rfl
  have back (r : ℕ) (ω : E.X r) (x : C.X (r+1)) (hx : f.f (r+1) x = E.d r (r+1) ω) :
      ∃ a, C.d r (r+1) a = x := by
    obtain ⟨a, b, hb⟩ := reduce r ω ⟨x, hx⟩
    refine ⟨a, inj _ ?_⟩
    have h := dd (r-1) r (r+1) b
    rw [hb, map_sub, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    exact h.symm.trans hx.symm
  rw [_root_.quasiIso_iff]
  intro r
  refine (quasiIsoAt_iff' f (r-1) r (r+1) ?_ (by simp)).mpr (short_iso _ ?_ ?_)
  · cases r with
    | zero => exact CochainComplex.prev_nat_zero
    | succ r => exact CochainComplex.prev_nat_succ r
  · change ∀ a b, f.f r a = E.d (r-1) r b → ∃ c, C.d (r-1) r c = a
    cases r with
    | zero =>
      intro a b he
      change f.f 0 a = E.d 0 0 b at he
      rw [E.shape 0 0 (by simp)] at he
      exact ⟨0, by rw [map_zero]; apply inj 0; rw [map_zero, he]; rfl⟩
    | succ r => exact fun a b he ↦ back r b a he
  · change ∀ b, E.d r (r+1) b = 0 → ∃ a, C.d r (r+1) a = 0 ∧
      ∃ c, E.d (r-1) r c = b - f.f r a
    intro b hb
    obtain ⟨a, c, hc⟩ := reduce r b ⟨0, by rw [map_zero, hb]⟩
    refine ⟨a, inj _ ?_, c, hc⟩
    have h := dd (r-1) r (r+1) c
    rw [hc, map_sub, hb, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    rw [map_zero, ← h]

end Homology

section
variable {k n : ℕ} {V U F : Type} [AddCommGroup V] [Module S V] [AddCommGroup U] [Module S U]
  [AddCommGroup F] {C : CochainComplex (ModuleCat.{0} S) ℕ}
local notation "W" b:arg => (Fin b ↪o Fin k)
variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem eliminate (comm : ∀ i j, Function.Commute (D i) (D j)) (t : Finset (Fin k))
    (solve : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (r : ℕ) (ω : W (r+1) → V) (hb : Avoid t (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid t (ω - δ r η) := by
  suffices ∀ s ⊆ t, ∃ η : W r → V, Avoid s (ω - δ r η) from this t Finset.Subset.rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨η, hη⟩ := ih hst
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨ψ, hψ⟩ := remove_coord D s i (solve s hst i hit hi) _ hη
      (by rw [hδ]; exact fun J j hj ↦ hb J j (hst hj))
    exact ⟨η + ψ, by rw [map_add, ← sub_sub]; exact hψ⟩

/-- Paper: Complete Lemma A.3.4.2, pp. 485–486. For an inclusion of a coordinate block, it suffices
to integrate each complementary derivative modulo h, respecting any previous kernels,
and to identify the simultaneous constants and the kernel of reduction. -/
private theorem quasiIso (comm : ∀ i j, Function.Commute (D i) (D j))
    [IsAdicComplete Ih U] [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ρ : V →+ F) (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (v : Fin n ↪ Fin k) (t : Finset (Fin k)) (ht : ∀ i, i ∈ t ↔ i ∉ Set.range v)
    (L : U →ₗ[S] V) (hoff : ∀ x, ∀ i ∈ t, D i (L x) = 0)
    (hinj : ∀ x, ρ (L x) = 0 → ∃ y, x = h • y)
    (hconst : ∀ x, (∀ i ∈ t, ρ (D i x) = 0) → ∃ y, ρ (L y) = ρ x)
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, (∀ j ∈ s, ρ (D j x) = 0) →
      ∃ y, (∀ j ∈ s, ρ (D j y) = 0) ∧ ρ (D i y) = ρ x)
    (f : C ⟶ jacksonComplex D comm) (src : ∀ r, C.X r ≃ ((Fin r ↪o Fin n) → U))
    (entry : ∀ r x (I : W r), f.f r x I =
       ∑ J : Fin r ↪o Fin n, wedgeDet I (v ∘ J) • L (src r x J)) :
    QuasiIso f := by
  have hL := inj_of_reduction L reg fun x hx ↦ hinj x (by rw [hx, map_zero])
  have onto (z : V) (hz : K D t z) : ∃ x, L x = z := by
    suffices ∃ x, (∀ j ∈ (∅ : Finset (Fin k)), (0 : U →ₗ[S] U) x = 0) ∧ L x = z from
      ⟨this.choose, this.choose_spec.2⟩
    refine lift_primitive L (K D t) (fun _ ↦ 0) ∅ ?_ z hz
    intro u hu
    obtain ⟨y, hy⟩ := hconst u fun j hj ↦ by rw [hu j hj, map_zero]
    obtain ⟨w, hw, he⟩ := divide_error ρ D reg ker t u (L y) hu (hoff y) hy.symm
    exact ⟨y, w, fun _ _ ↦ rfl, hw, he⟩

  -- Sorting each image wedge contributes a sign unit, inverted when recovering
  -- the source coefficient in the image calculation below.
  choose w σ hw using fun (r : ℕ) (J : Fin r ↪o Fin n) ↦ exists_sort (v.injective.comp J.injective)
  have hwRange (r : ℕ) (J : Fin r ↪o Fin n) : Set.range (w r J) = v '' Set.range J := by
    rw [← Set.range_comp, hw, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have wi (r : ℕ) : Function.Injective (w r) := by
    intro J J' he
    apply OrderEmbedding.eq_of_range_eq
    apply Set.image_injective.mpr v.injective
    rw [← hwRange, ← hwRange, he]
  let a (r : ℕ) (J : Fin r ↪o Fin n) : Sˣ :=
    Units.map (Int.castRingHom S).toMonoidHom (Equiv.Perm.sign (σ r J))
  have on (r : ℕ) (x : C.X r) (J : Fin r ↪o Fin n) :
      f.f r x (w r J) = (a r J : S) • L (src r x J) := by
    rw [entry, Finset.sum_eq_single J]
    · rw [hw, wedgeDet_perm, wedgeDet_self (w r J).injective, mul_one]
      rfl
    · intro K _ hK
      rw [hw, wedgeDet_perm, wedgeDet_orderEmb,
        ite_eq_right (show w r J ≠ w r K from fun he ↦ hK ((wi r) he.symm)), mul_zero, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have avoid (r : ℕ) (x : C.X r) : Avoid t (f.f r x : W r → V) := by
    intro I j hj
    rw [entry]
    apply Finset.sum_eq_zero
    intro J _
    have hI : I ≠ w r J := by
      rintro rfl
      have hm : w r J j ∈ Set.range (w r J) := Set.mem_range_self j
      rw [hwRange] at hm
      exact (ht _).mp hj (Set.image_subset_range _ _ hm)
    rw [hw, wedgeDet_perm, wedgeDet_orderEmb, ite_eq_right hI, mul_zero, zero_smul]
  have image (r : ℕ) (ω : W r → V) (ha : Avoid t ω) (hb : Avoid t (δ r ω)) :
      ∃ x, f.f r x = ω := by
    choose u hu using fun I ↦ onto (ω I) (kernels_of_avoid D t ω ha hb I)

    refine ⟨(src r).symm (fun J ↦ (↑(a r J)⁻¹ : S) • u (w r J)), funext fun I ↦ ?_⟩
    by_cases hI : ∀ j, I j ∈ Set.range v
    · choose g hg using hI
      have hgi : Function.Injective g := fun i j h ↦ I.injective <| by rw [← hg, h, hg]
      obtain ⟨J, τ, hJ⟩ := exists_sort hgi
      have he : I = w r J := by
        apply OrderEmbedding.eq_of_range_eq
        have he' : v ∘ g = I := funext hg
        rw [hwRange, ← he', Set.range_comp, hJ, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      rw [he, on, Equiv.apply_symm_apply, map_smul, smul_smul, Units.mul_inv, one_smul, hu]
    · obtain ⟨j, hj⟩ := not_forall.mp hI
      exact (avoid r _ I j ((ht _).mpr hj)).trans (ha I j ((ht _).mpr hj)).symm
  have hd (r : ℕ) : (jacksonComplex D comm).d r (r+1) = ModuleCat.ofHom (δ r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S (W b → V))
      (fun b ↦ ModuleCat.ofHom (δ b)) r
  refine quasi_of_quotient f (fun r x y he ↦ (src r).injective (funext fun J ↦ hL ?_)) ?_
  · have e := congrFun (congrArg (fun z : (jacksonComplex D comm).X r ↦ (z : W r → V)) he) (w r J)
    have he' : f.f r x (w r J) = f.f r y (w r J) := e
    rw [on, on] at he'
    simpa only [smul_smul, Units.inv_mul, one_smul] using
      congrArg (fun z : V ↦ (↑(a r J)⁻¹ : S) • z) he'
  intro r ω hω
  obtain ⟨u, hu⟩ := hω
  rw [hd] at hu
  have hb : Avoid t (δ r ω) := hu ▸ avoid (r+1) u
  cases r with
  | zero =>
    obtain ⟨x, hx⟩ := image 0 ω (fun _ j ↦ Fin.elim0 j) hb
    exact ⟨x, 0, by rw [map_zero, hx, sub_self]⟩
  | succ r =>
    change W (r+1) → V at ω
    obtain ⟨η, hη⟩ := eliminate D comm t
      (fun s hs ↦ (lift_kernels ρ D reg ker comm t integrate s hs).2) r ω hb
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨x, hx⟩ := image (r+1) _ hη (by rw [hδ]; exact hb)
    refine ⟨x, η, ?_⟩
    change (jacksonComplex D comm).d r (r+1) η = _
    rw [hd, hx]
    exact (sub_sub_cancel ω (δ r η)).symm

end
end Contraction

section
local notation "Ih" => Ideal.span (Set.singleton h)
private theorem complete {A M : Type} [CommRing A] [Algebra S A]
    [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower S A M]
    (hc : IsAdicComplete (hIdeal A) M) : IsAdicComplete Ih M := by
  have hi : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).mp (hi ▸ hc)

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (T : PolynomialPresentation R)
local notation "M" => T.data.completedModule
local notation "A₀" => R ⧸ hIdeal R
local notation "N" => pdSystem (PDPoly.gamma (R ⧸ hIdeal R) T.data.arity)
local notation "U" => AdicCompletion (hIdeal R) R

private theorem h_div (x : U) (hx : AdicCompletion.evalOneₐ (hIdeal R) x = 0) :
    ∃ y, x = h • y := by
  have hm : x ∈ RingHom.ker (AdicCompletion.evalOneₐ (hIdeal R)).toRingHom := hx
  have e : (hIdeal R).map (algebraMap R U) = Ideal.span {algebraMap S U h} := by
    refine (Ideal.map_span (algebraMap R U) {algebraMap S R h}).trans ?_
    rw [Set.image_singleton, ← IsScalarTower.algebraMap_apply S R U]
  rw [AdicCompletion.ker_evalOneₐ_eq_map (hIdeal R) (Submodule.fg_span_singleton _), e,
    Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, hy.trans (Algebra.smul_def h y).symm⟩

/-- Paper: Complete Lemma A.3.4.2, pp. 485–486. The auxiliary coefficient formula
on the classical fibre suffices. The arbitrary ordering of the chart is handled
by the determinant in the entry formula. -/
private theorem of_coordinates
    (g : Chart S R d) (coord : Fin d ↪ Fin T.vars)
    (auxiliary : Fin T.data.arity ≃ {i : Fin T.vars // i ∉ Set.range coord})
    (hr : T.data.RegularEquations) (L : U →ₗ[S] M) (j : g.complex ⟶ T.complex)
    (hL : ∀ x, ∀ i ∉ Set.range coord, T.partialOp i (L x) = 0)
    (entry : ∀ r (x : (Fin r ↪o Fin d) → U) (I : Fin r ↪o Fin T.vars),
      j.f r x I = ∑ J : Fin r ↪o Fin d,
        (Matrix.of fun s t : Fin r ↦ if I s = coord (J t) then (1 : S) else 0).det • L (x J))
    (ρ : M →+ (N).limit)
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hc : ∀ x : U, ρ ((L) x) =
      (N).of (algebraMap A₀ _ (AdicCompletion.evalOneₐ (hIdeal R) x)))
    (hD : ∀ i x a, coeff (ρ (T.partialOp (auxiliary i).val x)) a =
      coeff (ρ x) (raiseIndex i a)) : QuasiIso j := by
  let t := Finset.univ.filter fun i ↦ i ∉ Set.range coord
  have ht (i : Fin T.vars) : i ∈ t ↔ i ∉ Set.range coord :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have aux (i : Fin T.vars) (hi : i ∈ t) : ∃ j, (auxiliary j).val = i := by
    obtain ⟨j, hj⟩ := auxiliary.surjective ⟨i, (ht i).mp hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  have : IsAdicComplete Ih U :=
    complete (A := R) (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  have : IsAdicComplete Ih M := complete (T.data.completed_complete hr)
  have reg : IsSMulRegular M h :=
    (isSMulRegular_algebraMap_iff (MvPolynomial (Fin T.vars) S)).mp
      (T.data.completed_regular hr)
  refine Contraction.quasiIso T.partialOp T.partial_commute reg ρ hk coord t ht
    (L) ?_ ?_ ?_ ?_ j (fun _ ↦ Equiv.refl _) entry
  · exact fun x i hi ↦ hL x i ((ht _).mp hi)
  · intro x hx
    rw [hc] at hx
    apply h_div
    have he := coeff_const (k := T.data.arity) (AdicCompletion.evalOneₐ (hIdeal R) x) 0
    rw [RingHom.comp_apply, ite_eq_left rfl, hx, coeff_zero] at he
    exact he.symm
  · intro x hx
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (coeff (ρ x) 0)
    refine ⟨AdicCompletion.of (hIdeal R) R r, ?_⟩
    rw [hc, AdicCompletion.evalOneₐ_of]
    apply coeff_ext
    intro a
    have he := coeff_const (k := T.data.arity) (Ideal.Quotient.mk (hIdeal R) r) a
    rw [RingHom.comp_apply] at he
    rw [he, hr]
    split
    · next h => rw [← h]
    · next h =>
      have hne : ∃ i, a i ≠ 0 := by
        by_contra! he
        exact h (Finsupp.ext fun i => (he i).symm)
      obtain ⟨i, hi⟩ := hne
      rcases index_cases i a with hz | ⟨b, rfl⟩
      · exact (hi hz).elim
      · rw [← hD, hx _ ((ht _).mpr (auxiliary i).property), coeff_zero]
  · intro s hst i hi hni x hx
    obtain ⟨i, rfl⟩ := aux i hi
    obtain ⟨y, hy, hz⟩ := integral i (ρ x)
    obtain ⟨z, rfl⟩ := hs y
    refine ⟨z, fun j hj ↦ coeff_ext fun a ↦ ?_, coeff_ext fun a ↦ (hD i z a).trans (hy a)⟩
    obtain ⟨j, rfl⟩ := aux j (hst hj)
    have hij : i ≠ j := fun e ↦ hni (e.symm ▸ hj)
    rw [hD, coeff_zero]
    rcases index_cases i a with ha | ⟨b, rfl⟩
    · apply hz
      change (a + Finsupp.single j 1 : Fin T.data.arity →₀ ℕ) i = 0
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, ha, add_zero]
    · have he : raiseIndex j (raiseIndex i b) = raiseIndex i (raiseIndex j b) :=
        add_right_comm b (Finsupp.single i 1) (Finsupp.single j 1)
      rw [he, hy, ← hD, hx _ hj, coeff_zero]

end

section
variable {B : Type} [CommRing B] [Algebra S B]

private theorem denom (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S)) {u : B} (hu : u ∈ scalarDenoms B) :
    ∃ a : S, algebraMap S B a = u ∧ ∃ n : ℕ, 0 < n ∧ h ∣ a - n := by
  rw [scalarDenoms] at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨_, rfl, m + 1, Nat.succ_pos m, hdvd _⟩
  | one =>
    exact ⟨1, map_one _, 1, Nat.one_pos, by rw [Nat.cast_one, sub_self]; exact dvd_zero _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl, n₁, hn₁, c₁, hc₁⟩ := hx
    obtain ⟨b, rfl, n₂, hn₂, c₂, hc₂⟩ := hy
    refine ⟨a * b, map_mul _ _ _, n₁ * n₂, Nat.mul_pos hn₁ hn₂, a * c₂ + n₂ * c₁, ?_⟩
    rw [Nat.cast_mul]
    linear_combination a * hc₂ + (n₂ : S) * hc₁

end

section
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (T : PolynomialPresentation R)
local notation "Pol" => MvPolynomial (Fin T.vars) S
local notation "M" => T.data.completedModule
local notation "A₀" => R ⧸ hIdeal R
local notation "N" => pdSystem (PDPoly.gamma (R ⧸ hIdeal R) T.data.arity)
local notation "U" => AdicCompletion (hIdeal R) R

/-- Clear denominators by a scalar whose reduction is a positive integer. -/
private theorem clear_mixed (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S)) (z : T.data.mixedSpan) :
    ∃ (a : S) (n : ℕ) (p : Pol), 0 < n ∧ h ∣ a - n ∧
      a • T.data.toCompleted z = T.coeff p := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective (scalarDenoms Pol) z.val
  obtain ⟨a, ha, n, hn, hc⟩ := denom hdvd s.property
  refine ⟨a, n, p, hn, hc, ?_⟩
  rw [← algebraMap_smul Pol a, ha, ← map_smul, PolynomialPresentation.coeff]
  apply congrArg T.data.toCompleted
  apply Subtype.ext
  rw [Submodule.coe_smul, Submodule.coe_smul, show ((T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms Pol)) = T.data.mixed (fun _ ↦ 0) from rfl, T.data.mixed_zero,
    Algebra.smul_def, Algebra.smul_def, mul_one]
  exact (congrArg (fun x ↦ algebraMap Pol (Localization (scalarDenoms Pol)) s.val * x) hs.symm).trans
    (IsLocalization.mk'_spec' _ p s)

private theorem reduced_smul {V W : Type} [AddCommGroup V] [Module S V] [AddCommGroup W]
    (ρ : V →+ W) (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    {a : S} {n : ℕ} (ha : h ∣ a - n) (x : V) : ρ (a • x) = n • ρ x := by
  obtain ⟨b, hb⟩ := ha
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul S, ← sub_eq_zero, ← map_sub, ← sub_smul, hb,
    mul_smul]
  exact (hk _).mpr ⟨_, rfl⟩

/-- Torsion-freeness cancels the integer on individual PD coefficients, extending
the polynomial derivative identity to the mixed span. -/
private theorem mixed_shift [IsAddTorsionFree (A₀)]
    (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S))
    (hpartial : ∀ i p, T.partialOp i (T.coeff p) = T.coeff (jacksonPolynomial i p))
    (ρ : M →+ (N).limit)
    (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (i : Fin T.vars) (b c : Fin T.data.arity →₀ ℕ)
    (hp : ∀ p : Pol, coeff (ρ (T.coeff (jacksonPolynomial i p))) b =
      coeff (ρ (T.coeff p)) c) (z : T.data.mixedSpan) :
    coeff (ρ (T.partialOp i (T.data.toCompleted z))) b = coeff (ρ (T.data.toCompleted z)) c := by
  obtain ⟨a, n, p, hn, ha, he⟩ := clear_mixed T hdvd z
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
  rw [← coeff_scale, ← coeff_scale, ← reduced_smul ρ hk ha, ← reduced_smul ρ hk ha,
    ← map_smul, he, hpartial i, hp]

private theorem approx (x : M) (n : ℕ) :
    ∃ z : T.data.mixedSpan, (x - T.data.toCompleted z).val n = 0 := by
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val n)
  refine ⟨z, ?_⟩
  change x.val n - (T.data.level (n+1) (n+1)).mkQ z = 0
  exact sub_eq_zero.mpr hz.symm

private theorem val_lower (x : M) {n k : ℕ} (hnk : n ≤ k) (hx : x.val k = 0) :
    x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have he : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← he, hx, map_zero])

/-- Paper: Complete Lemma A.3.4.2, pp. 485–486. Contract the auxiliary directions
when polynomial coefficients in the special fibre have the translated PD derivative
formula. Clearing scalar denominators and continuity extend it to all coefficients. -/
theorem of_polynomials [IsAddTorsionFree (A₀)]
    (g : Chart S R d) (coord : Fin d ↪ Fin T.vars)
    (auxiliary : Fin T.data.arity ≃ {i : Fin T.vars // i ∉ Set.range coord})
    (hr : T.data.RegularEquations) (L : U →ₗ[S] M) (j : g.complex ⟶ T.complex)
    (hL : ∀ x, ∀ i ∉ Set.range coord, T.partialOp i (L x) = 0)
    (entry : ∀ r (x : (Fin r ↪o Fin d) → U) (I : Fin r ↪o Fin T.vars),
      j.f r x I = ∑ J : Fin r ↪o Fin d,
        (Matrix.of fun s t : Fin r ↦ if I s = coord (J t) then (1 : S) else 0).det • L (x J))
    (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S))
    (hpartial : ∀ i p, T.partialOp i (T.coeff p) = T.coeff (jacksonPolynomial i p))
    (ρ : M →+ (N).limit) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hc : ∀ r : R, ρ (L (algebraMap R U r)) =
      (N).of (algebraMap A₀ _ (Ideal.Quotient.mk (hIdeal R) r)))
    (hcont : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (ρ x).val n = 0)
    (f : Pol →+* PDPoly A₀ T.data.arity)
    (hf : ∀ p, ρ (T.coeff p) = (N).of (f p))
    (hp : ∀ i (p : Pol) b,
      (PDPoly.basis A₀ T.data.arity).repr (f (jacksonPolynomial (auxiliary i).val p)) b =
      (PDPoly.basis A₀ T.data.arity).repr (f p) (b + Finsupp.single i 1)) : QuasiIso j := by
  refine of_coordinates T g coord auxiliary hr L j hL entry ρ hs hk ?_ ?_
  · intro x
    obtain ⟨r, hr'⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (hIdeal R) x)
    rw [← hr', ← hc, ← sub_eq_zero, ← map_sub, ← map_sub]
    apply (hk _).mpr
    obtain ⟨y, hy⟩ := h_div (x - AdicCompletion.of _ _ r) (by
      rw [map_sub, AdicCompletion.evalOneₐ_of, hr', sub_self])
    exact ⟨L y, (congrArg L hy).trans (map_smul L _ _)⟩
  have hpoly (i) (p : Pol) (a) :
      coeff (ρ (T.coeff (jacksonPolynomial (auxiliary i).val p))) a =
      coeff (ρ (T.coeff p)) (raiseIndex i a) := by
    rw [hf, hf, coeff_of, coeff_of]
    exact hp i p a
  have cont (a : Fin T.data.arity →₀ ℕ) : ∃ m, ∀ x y : M, (x-y).val m = 0 →
      coeff (ρ x) a = coeff (ρ y) a := by
    obtain ⟨m, hm⟩ := hcont (a.degree + 1)
    refine ⟨m, fun x y hxy ↦ ?_⟩
    have e := hm _ hxy
    rw [map_sub] at e
    have he : (ρ x).val (a.degree + 1) = (ρ y).val (a.degree + 1) := sub_eq_zero.mp e
    rw [coeff, coeff, he]
  intro i x a
  obtain ⟨m, hm⟩ := cont a
  obtain ⟨n, hn⟩ := cont (raiseIndex i a)
  obtain ⟨k, hδ⟩ := (T.partialOp_spec (auxiliary i).val).2 m
  obtain ⟨z, hz⟩ := approx T x (max n k)
  have he := hδ _ (val_lower T _ (le_max_right _ _) hz)
  rw [map_sub] at he
  exact (hm _ _ he).trans ((mixed_shift T hdvd hpartial ρ hk _ _ _ (fun p ↦ hpoly i p a) z).trans
    (hn _ _ (val_lower T _ (le_max_left _ _) hz)).symm)

end

end Normal
end Masullo.ADI.FramedPresentation
