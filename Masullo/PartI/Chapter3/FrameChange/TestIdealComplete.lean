module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Sequence

/-! # Derived completeness of `q`-PD ideals and `(p, [p]_q)`-vs-`(p, h)` comparison

Paper: Complete, Lemma I.3.5.6.2 and Lemma I.3.5.7.3, pp. 110–113;
reading [BS, Definition 16.2] as requiring derived completeness of the ideal,
supported by [BS, Lemma 16.10(2)].

This helper establishes:
1. Equivalence of derived `(p, [p]_q)`-completeness and derived `(p, q - 1)`-completeness for any
   module over any commutative ring with an element `q`.
2. Derived `(p, q - 1)`-completeness and derived `(p, [p]_q)`-completeness of the ideal `T.J`
   for every classical `PDTest p` (`pd_idealComplete`, `pd_idealComplete_qInt`). -/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete

open TauCeti

section IdealTopology

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]

/-- `[p]_q` lies in the ideal `(p, q - 1)`. -/
theorem qInt_mem_span_ph (q : A) :
    QCrys.qInteger q p ∈ Ideal.span {(p : A), q - 1} := by
  let I : Ideal A := Ideal.span {(p : A), q - 1}
  let π := Ideal.Quotient.mk I
  have hp : (p : A) ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have hq : π q = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [← Ideal.Quotient.eq_zero_iff_mem, QCrys.map_qInteger, hq,
    QCrys.qInteger_one_left, ← map_natCast π]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

/-- The ideal `(p, [p]_q)` is contained in `(p, q - 1)`. -/
theorem qInt_ideal_le_ph (q : A) :
    Ideal.span {(p : A), QCrys.qInteger q p} ≤ Ideal.span {(p : A), q - 1} := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert ..)
  · exact qInt_mem_span_ph p q

/-- `(q - 1)^p` lies in the ideal `(p, [p]_q)`. -/
theorem sub_one_pow_mem_span_qInt (q : A) :
    (q - 1) ^ p ∈ Ideal.span {(p : A), QCrys.qInteger q p} := by
  let J : Ideal A := Ideal.span {(p : A), QCrys.qInteger q p}
  let π := Ideal.Quotient.mk J
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  cases subsingleton_or_nontrivial (A ⧸ J) with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    have : CharP (A ⧸ J) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert ..))
    have hmul : π (q ^ p - 1) = 0 := by
      rw [← QCrys.qInteger_mul_sub_one, map_mul]
      have hq : π (QCrys.qInteger q p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      rw [hq, zero_mul]
    rw [map_pow, map_sub, map_one, sub_pow_char, one_pow, ← map_pow, ← map_one π, ← map_sub]
    exact hmul

/-- Derived `(p, [p]_q)`-completeness and derived `(p, q - 1)`-completeness coincide for every
module over `A`. -/
theorem isDerivedComplete_qInt_iff_ph (q : A) {M : Type*} [AddCommGroup M] [Module A M] :
    IsDerivedComplete (Ideal.span {(p : A), QCrys.qInteger q p}) M ↔
      IsDerivedComplete (Ideal.span {(p : A), q - 1}) M := by
  refine ⟨fun h => ?_, fun h => h.of_le (qInt_ideal_le_ph p q)⟩
  rw [isDerivedComplete_span_iff]
  rintro f (rfl | rfl)
  · exact h.bijective (Ideal.subset_span (Set.mem_insert ..))
  · rw [← seqTelescope_const]
    exact h.bijective_seqTelescope (sub_one_pow_mem_span_qInt p q) (m := p) fun _ => by
      simp [Finset.prod_const]

end IdealTopology

section PDTestComplete

variable {p : ℕ} [Fact p.Prime]

private theorem mem_smul_top_quotient_iff {A : Type*} [CommRing A] (I J : Ideal A) (x : A) :
    Ideal.Quotient.mk J x ∈ (I • (⊤ : Submodule A (A ⧸ J))) ↔ x ∈ J ⊔ I := by
  constructor
  · intro hx
    have hmem : ∀ y ∈ (I • (⊤ : Submodule A (A ⧸ J))),
        ∃ a ∈ I, Ideal.Quotient.mk J a = y := by
      intro y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro r hr z _
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨r * b, I.mul_mem_right b hr, rfl⟩
      · rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
        exact ⟨a₁ + a₂, I.add_mem ha₁ ha₂, map_add _ _ _⟩
    obtain ⟨a, ha, hax⟩ := hmem _ hx
    have hsub : x - a ∈ J := Ideal.Quotient.eq.mp hax.symm
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hsub ha
  · intro hx
    obtain ⟨j, hj, a, ha, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
    have : Ideal.Quotient.mk J a = a • (1 : A ⧸ J) := by
      change Ideal.Quotient.mk J a = Ideal.Quotient.mk J (a * 1)
      rw [mul_one]
    rw [this]
    exact Submodule.smul_mem_smul ha trivial

private theorem isHausdorff_quotient_of_closed {A : Type*} [CommRing A] (I J : Ideal A)
    (hclosed : (⨅ n : ℕ, J ⊔ I ^ n) = J) : IsHausdorff I (A ⧸ J) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hclosed, Ideal.mem_iInf]
  intro n
  exact (mem_smul_top_quotient_iff (I ^ n) J b).mp (SModEq.zero.mp (hx n))

private theorem isPrecomplete_quotient_of_isPrecomplete {A : Type*} [CommRing A] (I J : Ideal A)
    [IsPrecomplete I A] : IsPrecomplete I (A ⧸ J) := by
  refine ⟨fun f hf => ?_⟩
  have hstep (n : ℕ) : ∃ d ∈ I ^ n, Ideal.Quotient.mk J d = f (n + 1) - f n := by
    have hmem : f (n + 1) - f n ∈ (I ^ n • (⊤ : Submodule A (A ⧸ J))) :=
      SModEq.sub_mem.mp (hf n.le_succ).symm
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (n + 1) - f n)
    rw [← hx] at hmem
    obtain ⟨j, hj, d, hd, hjd⟩ := Submodule.mem_sup.mp
      ((mem_smul_top_quotient_iff (I ^ n) J x).mp hmem)
    refine ⟨d, hd, ?_⟩
    rw [← hx, ← hjd, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
  choose d hd hdeq using hstep
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective (f 0)
  let b : ℕ → A := fun n => b₀ + ∑ k ∈ Finset.range n, d k
  have hmk (n : ℕ) : Ideal.Quotient.mk J (b n) = f n := by
    induction n with
    | zero => simp [b, hb₀]
    | succ n ih =>
      simp only [b, Finset.sum_range_succ, ← add_assoc, map_add, ih, hdeq, add_sub_cancel]
  have hdiff (m n : ℕ) (hmn : m ≤ n) : b n - b m ∈ I ^ m := by
    have hsub : b n - b m = ∑ k ∈ Finset.Ico m n, d k := by
      simp only [b, add_sub_add_left_eq_sub]
      rw [← Finset.sum_range_add_sum_Ico d hmn, add_sub_cancel_left]
    rw [hsub]
    refine Submodule.sum_mem _ fun k hk => ?_
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (hd k)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → b m ≡ b n [SMOD (I ^ m • (⊤ : Submodule A A))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    simpa only [neg_sub] using (I ^ m).neg_mem (hdiff m n hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I A) hcauchy
  refine ⟨Ideal.Quotient.mk J L, fun n => ?_⟩
  rw [← hmk n, SModEq.sub_mem, ← map_sub, mem_smul_top_quotient_iff]
  exact Submodule.mem_sup_right (by
    have hLn := SModEq.sub_mem.mp (hL n)
    rwa [smul_eq_mul, Ideal.mul_top] at hLn)

/-- Paper: Complete Lemma I.3.5.6.2 and Lemma I.3.5.7.3, pp. 110–113; reading [BS, Definition 16.2]
as requiring derived completeness of the ideal, supported by [BS, Lemma 16.10(2)].
For every classical complete `q`-PD test `T : PDTest p`, the ideal `T.J` is derived
`(p, q - 1)`-complete. -/
theorem pd_idealComplete (T : PDTest p) :
    IsDerivedComplete (Ideal.span {(p : T.B), T.q - 1}) T.J := by
  let I : Ideal T.B := Ideal.span {(p : T.B), T.q - 1}
  have : IsAdicComplete I T.B := T.complete
  have hB : IsDerivedComplete I T.B := IsDerivedComplete.of_isAdicComplete
  have : IsHausdorff I (T.B ⧸ T.J) := isHausdorff_quotient_of_closed I T.J T.closed
  have : IsPrecomplete I (T.B ⧸ T.J) := isPrecomplete_quotient_of_isPrecomplete I T.J
  have : IsAdicComplete I (T.B ⧸ T.J) := {}
  have hQ : IsDerivedComplete I (T.B ⧸ T.J) := IsDerivedComplete.of_isAdicComplete
  exact (hB.ker hQ (Submodule.mkQ T.J)).of_linearEquiv
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ T.J))

/-- Paper: Complete Lemma I.3.5.6.2 and Lemma I.3.5.7.3, pp. 110–113; reading [BS, Definition 16.2]
as requiring derived completeness of the ideal, supported by [BS, Lemma 16.10(2)].
For every classical complete `q`-PD test `T : PDTest p`, the ideal `T.J` is derived
`(p, [p]_q)`-complete. -/
theorem pd_idealComplete_qInt (T : PDTest p) :
    IsDerivedComplete (Ideal.span {(p : T.B), QCrys.qInteger T.q p}) T.J :=
  (pd_idealComplete T).of_le (qInt_ideal_le_ph p T.q)

end PDTestComplete

end Masullo.ADII.Scholze.PComplete
