module

public import Masullo.AppendixA.PresentationSites.PolynomialDiagonal
import Masullo.AppendixA.PresentationSites.FlagSite_Imports

/-! Complete, Appendix A.

ADI v1, §5.5, pp. 62–66 (TeX lines 4187–4372): the site of flags of presentations of an algebra
with étale coordinates.

Definition 5.5.1 (`def:i46-word-ambient`, the distinguished polynomial presentation; the ambient
itself is `FlagData.wordDiagram` of `Sec5e`), Lemma 5.5.2 (`lem:i46-subwords`), Definition 5.5.3
(`def:i46-flag-site`), Example 5.5.1, Definition 5.5.4 (`def:i46-transported-flag`), Lemma 5.5.5
(`lem:i46-transported-flag`), Lemma 5.5.6 (`lem:flagcoeffreduction`), Proposition 5.5.7
(`prop:flagcoeffalexander`) and Lemma 5.5.8 (`lem:i46-not-initial`).

This module re-exports ADI §§5.1–5.4 (`Sec5a`–`Sec5g`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

universe u

/-! ### The coefficient calculation for flat site presentations

The proofs of A.3.3.3–8 in `WeightedFiltration`, `ExactLayers.Layers` and `ExactLayers`
are stated for `Presentation`, which includes finite type and smoothness. Here we adapt
their free-symbol calculation to `SitePresentation`. The recurrence is `power_spec`,
regularity comes from the site data, and quotient flatness enters in lifting syzygies.
We use the same cancellation argument for arbitrary integer moduli and for factorials. -/

namespace SitePresentation
section FlatCoefficients

open Masullo.ADII (h qInt d)
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ
variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R)
local notation "A₀" => A ⧸ hIdeal A
local notation "hA" => algebraMap S A h
local notation "D" => U.mixedSpan
local notation "V" => (Fin U.arity → ℕ) →₀ A

section

private theorem fs336_scalarSubmodule_le_of_dvd {M : Type*} [AddCommGroup M] [Module A M]
    {a b : A} (hab : a ∣ b) (W : Submodule A M) : b • W ≤ a • W := by
  obtain ⟨c, rfl⟩ := hab
  rw [mul_smul]
  exact smul_mono_right a (W.smul_le_self_of_tower c)

private theorem fs336_qFactorial_dvd {n k : ℕ} (hnk : n ≤ k) : d n ∣ d k := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

end

/-- Paper: Complete Definition A.3.3.2, p. 470. The free symbol of index ν maps to the actual mixed product. -/
private def fs336_realize : V →ₗ[A] D := Finsupp.linearCombination A U.generator

/-- Paper: Complete Definition A.3.3.2, p. 470. The free submodule supported in total degree ≥ k. -/
private def fs336_symbolTail (k : ℕ) : Submodule A V :=
  Finsupp.supported A A {ν | k ≤ ∑ i, ν i}

/-- Paper: Complete Definition A.3.3.2, p. 470. The relation operator (A.3.3.4) extended A-linearly
from basis vectors. Only the ith component of each shifted multi-index changes. -/
private def fs336_relation (i : Fin U.arity) : V →ₗ[A] V :=
  Finsupp.linearCombination A fun ν ↦
    Finsupp.single ν (U.equation i) -
    Finsupp.single (Function.update ν i (ν i + 1)) (algebraMap S A (qInt (ν i + 1))) +
    ∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
      (hA ^ r * U.lambda.lambda (r+1) (U.equation i))

/-- Paper: Complete Definition A.3.3.2, p. 470. The kernel imposed to form the simultaneous cokernel C. -/
private def fs336_relations : Submodule A V := ⨆ i, LinearMap.range (U.fs336_relation i)

section

private def fs336_relationTerms (a : ℕ) : Finset (Bool ⊕ ℕ) :=
  Finset.univ.disjSum (Finset.Icc 1 a)

private def fs336_shiftedIndex (a : ℕ) : Bool ⊕ ℕ → ℕ :=
  Sum.elim (fun b ↦ if b then a else a + 1) (fun r ↦ a - r)

private def fs336_relationCoeff (i : Fin U.arity) (a : ℕ) : Bool ⊕ ℕ → A :=
  Sum.elim (fun b ↦ if b then U.equation i else -algebraMap S A (qInt (a + 1)))
    (fun r ↦ hA ^ r * U.lambda.lambda (r+1) (U.equation i))

private theorem fs336_relation_single_sum (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    U.fs336_relation i (Finsupp.single ν b) =
      ∑ r ∈ fs336_relationTerms (ν i), Finsupp.single (Function.update ν i (fs336_shiftedIndex (ν i) r))
        (b * fs336_relationCoeff U i (ν i) r) := by
  simp only [fs336_relation, Finsupp.linearCombination_single, fs336_relationTerms, Finset.sum_disjSum,
    Fintype.sum_bool, fs336_shiftedIndex, fs336_relationCoeff, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false,
    Function.update_eq_self, smul_add, smul_neg, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul,
    mul_neg, Finsupp.single_neg, sub_eq_add_neg]

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. Relation operators in different indices commute. -/
private theorem fs336_relation_commute (i j : Fin U.arity) : Function.Commute (U.fs336_relation i) (U.fs336_relation j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  have heq : (U.fs336_relation i).comp (U.fs336_relation j) = (U.fs336_relation j).comp (U.fs336_relation i) := by
    apply Finsupp.lhom_ext
    intro ν b
    have hji : j ≠ i := Ne.symm hij
    simp only [LinearMap.comp_apply, fs336_relation_single_sum, map_sum,
      Function.update_of_ne hij, Function.update_of_ne hji]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    rw [Function.update_comm hji, mul_right_comm b]
  exact DFunLike.congr_fun heq

section

local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L

private theorem fs336_regular_span : IsSMulRegular U.mixedSpan hA := by
  let : Module.Flat S A := U.flat
  have hreg : IsRegular (ι hA) := by
    rw [← IsScalarTower.algebraMap_apply S A L]
    refine isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (IsRegular.of_ne_zero ?_).left)
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  intro x y hxy
  apply Subtype.ext
  apply hreg.left
  simpa only [Submodule.coe_smul, Algebra.smul_def] using
    congrArg ((↑) : U.mixedSpan → L) hxy

private theorem fs336_mixed_zero : U.mixed (fun _ ↦ 0) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ (U.power_spec _).1

private theorem fs336_power_rec_shift (x : A) (a : ℕ) :
    ι (algebraMap S A (qInt (a+1))) * U.power (a+1) x =
      ι x * U.power a x +
      ∑ r ∈ Finset.Icc 1 a, ι (hA ^ r * U.lambda.lambda (r+1) x) * U.power (a-r) x := by
  have hI : insert 1 (Finset.Icc 2 (a+1)) = Finset.Icc 1 (a+1) :=
    Finset.insert_Icc_succ_left_eq_Icc (Nat.succ_pos a)
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (a+1) := fun hmem ↦ Nat.not_ofNat_le_one (Finset.mem_Icc.mp hmem).1
  rw [(U.power_spec x).2 _ (Nat.succ_pos a), ← hI, Finset.sum_insert hnot]
  simp only [Nat.sub_self, pow_zero, one_mul, U.lambda.lambda_one]
  congr 1
  rw [← show (Finset.Icc 1 a).map (addRightEmbedding 1) = Finset.Icc 2 (a+1) from
    Finset.map_add_right_Icc 1 a 1, Finset.sum_map]
  simp only [addRightEmbedding_apply, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem fs336_realize_relation (i : Fin U.arity) : U.fs336_realize.comp (U.fs336_relation i) = 0 := by
  apply Finsupp.lhom_ext
  intro ν b
  have hfactor (a : ℕ) :
      U.mixed (Function.update ν i a) = U.power a (U.equation i) *
        ∏ j ∈ Finset.univ.erase i, U.power (ν j) (U.equation j) := by
    rw [mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hmix := hfactor (ν i)
  rw [Function.update_eq_self] at hmix
  have hrec := fs336_power_rec_shift U (U.equation i) (ν i)
  apply Subtype.ext
  simp only [LinearMap.comp_apply, fs336_relation, Finsupp.linearCombination_single, map_smul,
    map_add, map_sub, map_sum, LinearMap.zero_apply, Submodule.coe_smul, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_zero, Submodule.coe_sum, Algebra.smul_def, fs336_realize,
    generator, hmix, hfactor, ← mul_assoc, ← Finset.sum_mul]
  rw [hrec, add_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel, mul_zero]

private theorem fs336_realize_ker_relations : U.fs336_relations ≤ LinearMap.ker U.fs336_realize := by
  rw [fs336_relations]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact DFunLike.congr_fun (fs336_realize_relation U i) v

end

section
open Masullo.Koszul

private theorem fs336_flat_symbols : Module.Flat S V := by
  let : Module.Flat S A := U.flat
  exact Module.Flat.trans S A V

private theorem fs336_torsion_mod_h {M : Type*} [AddCommGroup M] [Module A M] [Module S M]
    [IsScalarTower S A M] [Module.Flat S M] {n : ℕ} (hn : 0 < n) {w y : M}
    (H : (n : A) • w = hA • y) : ∃ z, w = hA • z := by
  have H' : (n : S) • w = (Polynomial.X - 1 : S) • y := by
    rw [← algebraMap_smul A (n : S) w, map_natCast, H, algebraMap_smul A h y]
    rfl
  obtain ⟨z, hz⟩ := Masullo.IntPolynomialFlat.flat_torsion hn H'
  exact ⟨z, by rw [hz, algebraMap_smul A h z]; rfl⟩

private theorem fs336_qInt_sub_dvd (n : ℕ) : hA ∣ algebraMap S A (qInt n) - n := by
  have hS : h ∣ qInt n - (n : S) := by
    simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt n) (a := (1 : ℤ)))
  simpa only [map_sub, map_natCast] using map_dvd (algebraMap S A) hS

private theorem fs336_mem_relations_iff (r : V) :
    r ∈ U.fs336_relations ↔ ∃ u : Fin U.arity → V, r = ∑ i, U.fs336_relation i (u i) := by
  constructor
  · intro hr
    rw [fs336_relations] at hr
    refine Submodule.iSup_induction _ (motive := fun r ↦ ∃ u : Fin U.arity → V,
      r = ∑ i, U.fs336_relation i (u i)) hr ?_ ?_ ?_
    · rintro i _ ⟨v, rfl⟩
      refine ⟨Pi.single i v, ?_⟩
      rw [Fintype.sum_eq_single i (fun l hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]),
        Pi.single_eq_same]
    · exact ⟨0, by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
      exact ⟨u + u', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      (le_iSup (fun j ↦ LinearMap.range (U.fs336_relation j)) i) ⟨u i, rfl⟩

private theorem fs336_relation_single_decomp (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    ∃ X : V, U.fs336_relation i (Finsupp.single ν b) = U.equation i • Finsupp.single ν b -
      algebraMap S A (qInt (ν i + 1)) • Finsupp.single (Function.update ν i (ν i + 1)) b +
        hA • X := by
  refine ⟨∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
    (b * (hA ^ (r - 1) * U.lambda.lambda (r+1) (U.equation i))), ?_⟩
  rw [fs336_relation, Finsupp.linearCombination_single, smul_add, smul_sub, Finset.smul_sum,
    Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 1
  · rw [mul_comm b, mul_comm b]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem fs336_decomp_pair {a b : A} (v : V) (hv : ∀ μ, v μ ∈ Ideal.span {a, b}) :
    ∃ s t : V, v = a • s + b • t := by
  choose s t hst using fun μ ↦ Ideal.mem_span_pair.mp (hv μ)
  refine ⟨∑ μ ∈ v.support, Finsupp.single μ (s μ), ∑ μ ∈ v.support, Finsupp.single μ (t μ), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← Finsupp.sum_single v]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul, smul_eq_mul,
    mul_comm a, mul_comm b, hst μ]

/-- Coefficientwise reduction of free symbols modulo an ideal. -/
private def fs336_red (I : Ideal A) : V →+ ((Fin U.arity → ℕ) →₀ A ⧸ I) :=
  Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk I).toAddMonoidHom

private theorem fs336_red_apply (I : Ideal A) (v : V) (μ : Fin U.arity → ℕ) :
    U.fs336_red I v μ = Ideal.Quotient.mk I (v μ) := rfl

private theorem fs336_red_single (I : Ideal A) (ν : Fin U.arity → ℕ) (b : A) :
    U.fs336_red I (Finsupp.single ν b) = Finsupp.single ν (Ideal.Quotient.mk I b) := by
  ext μ
  rw [fs336_red_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp only [map_zero]

private theorem fs336_red_smul (I : Ideal A) (a : A) (v : V) :
    U.fs336_red I (a • v) = Ideal.Quotient.mk I a • U.fs336_red I v := by
  ext μ
  rw [fs336_red_apply, Finsupp.smul_apply, Finsupp.smul_apply, fs336_red_apply, smul_eq_mul, smul_eq_mul,
    map_mul]

/-- Lift coefficients without enlarging the support. -/
private theorem fs336_red_lift (I : Ideal A) (w : (Fin U.arity → ℕ) →₀ A ⧸ I) :
    ∃ v, U.fs336_red I v = w ∧ ∀ μ, w μ = 0 → v μ = 0 := by
  let g : A ⧸ I → A := fun x ↦ if x = 0 then 0 else (Ideal.Quotient.mk_surjective x).choose
  have hg (x : A ⧸ I) : Ideal.Quotient.mk I (g x) = x := by
    by_cases hx : x = 0
    · simp only [g, hx, ite_true, map_zero]
    · simp only [g, hx, ite_false]
      exact (Ideal.Quotient.mk_surjective x).choose_spec
  have hg0 : g 0 = 0 := by simp only [g, ite_true]
  refine ⟨Finsupp.mapRange g hg0 w, ?_, fun μ hμ ↦ ?_⟩
  · ext μ
    rw [fs336_red_apply, Finsupp.mapRange_apply, hg]
  · rw [Finsupp.mapRange_apply, hμ, hg0]

private theorem fs336_reduce_relation (I : Ideal A) (hI : hA ∈ I) (i : Fin U.arity) (v : V) :
    U.fs336_red I (U.fs336_relation i v) =
      bbar (fun l ↦ Ideal.Quotient.mk I (U.equation l)) i (U.fs336_red I v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single ν b =>
    obtain ⟨X, hX⟩ := U.fs336_relation_single_decomp i ν b
    have hq : Ideal.Quotient.mk I (algebraMap S A (qInt (ν i + 1))) = ((ν i + 1 : ℕ) : A ⧸ I) := by
      obtain ⟨c, hc⟩ := fs336_qInt_sub_dvd (A := A) (ν i + 1)
      rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk I), ← map_sub, hc,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right _ hI
    rw [hX, map_add, map_sub, fs336_red_smul, fs336_red_smul, fs336_red_smul, Ideal.Quotient.eq_zero_iff_mem.mpr hI,
      zero_smul, add_zero, fs336_red_single, fs336_red_single, bbar_apply, tau_single, hq,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_comm (((ν i + 1 : ℕ) : A ⧸ I))]

private theorem fs336_flat_h_regular (B : Type*) [CommRing B] [Algebra S B] [Module.Flat S B] :
    IsRegular (algebraMap S B h) := by
  refine isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (IsRegular.of_ne_zero ?_).left)
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

/-- A scalar syzygy modulo (h,n) comes from an actual syzygy. The case n = 0
gives the syzygies needed for the degree filtration over A/h. -/
private theorem fs336_lift_syzygy (hr : Module.Flat S R) (n : ℕ) (a : Fin U.arity → A)
    (ha : ∑ i, U.equation i * a i ∈ Ideal.span {hA, (n : A)}) :
    ∃ c : Fin U.arity → Fin U.arity → A,
      ∀ i, a i - ∑ l, U.equation l * alt c i l ∈ Ideal.span {hA, (n : A)} := by
  let : Module.Flat S R := hr
  have hex : ∃ β γ : A, β * hA + γ * n = ∑ i, U.equation i * a i ∧
      U.ε β = 0 ∧ U.ε γ = 0 := by
    obtain ⟨β, γ, he⟩ := Ideal.mem_span_pair.mp ha
    have hε (i : Fin U.arity) : U.ε (U.equation i) = 0 := by
      have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
        U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
      exact hmem
    have hR := congrArg U.ε he
    simp only [map_sum, map_mul, hε, zero_mul, Finset.sum_const_zero, map_add,
      AlgHom.commutes, map_natCast] at hR
    have hreg := (fs336_flat_h_regular R).right
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, add_zero] at he hR
      exact ⟨β, 0, by simpa only [Nat.cast_zero, mul_zero, add_zero] using he,
        hreg (hR.trans (zero_mul _).symm), map_zero _⟩
    have hmul : (n : R) • U.ε γ = algebraMap S R h • (-U.ε β) := by
      rw [smul_eq_mul, smul_eq_mul, mul_neg, mul_comm, mul_comm _ (U.ε β)]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hR)
    obtain ⟨y, hy⟩ := fs336_torsion_mod_h hn hmul
    obtain ⟨z, rfl⟩ := U.onto y
    refine ⟨β + z * n, γ - z * hA, by rw [← he]; ring, ?_, ?_⟩
    · apply hreg
      dsimp only
      rw [map_add, map_mul, map_natCast, add_mul, zero_mul, mul_right_comm _ (n : R),
        mul_comm (U.ε z), ← smul_eq_mul (algebraMap S R h) (U.ε z), ← hy]
      exact hR
    · rw [map_sub, map_mul, AlgHom.commutes, hy, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨β, γ, he, hβ, hγ⟩ := hex
  have hker (x : A) (hx : U.ε x = 0) : ∃ b : Fin U.arity → A, ∑ i, b i * U.equation i = x :=
    Ideal.mem_span_range_iff_exists_fun.mp (U.generates ▸ hx)
  obtain ⟨b, hb⟩ := hker β hβ
  obtain ⟨g, hg⟩ := hker γ hγ
  have hz : ∑ i, U.equation i • (a i - (b i * hA + g i * n)) = 0 := by
    simp only [smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← he, ← hb, ← hg, Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨c, hc⟩ := koszul_h1 U.equation U.regular.toIsWeaklyRegular _ hz
  refine ⟨c, fun i ↦ Ideal.mem_span_pair.mpr ⟨b i, g i, ?_⟩⟩
  simp only [smul_eq_mul] at hc
  rw [← hc i, sub_sub_cancel]

private theorem fs336_reduced_h1 (hr : Module.Flat S R) (n : ℕ) (I : Ideal A)
    (hI : I = Ideal.span {hA, (n : A)}) (a : Fin U.arity → A ⧸ I)
    (ha : ∑ i, Ideal.Quotient.mk I (U.equation i) * a i = 0) :
    ∃ c : Fin U.arity → Fin U.arity → A ⧸ I,
      ∀ i, a i = ∑ l, Ideal.Quotient.mk I (U.equation l) * alt c i l := by
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (a i)
  have hsum : ∑ i, U.equation i * a' i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa only [map_mul, ha'] using ha
  obtain ⟨c, hc⟩ := U.fs336_lift_syzygy hr n a' (hI ▸ hsum)
  refine ⟨fun x y ↦ Ideal.Quotient.mk I (c x y), fun i ↦ ?_⟩
  have he : Ideal.Quotient.mk I (a' i - ∑ l, U.equation l * alt c i l) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ hc i)
  rw [map_sub, ha', map_sum, sub_eq_zero] at he
  rw [he]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul]
  congr 1
  exact alt_map (Ideal.Quotient.mk I).toAddMonoidHom c i l

/-- The digit argument works for any integer p > 1, including a factorial. -/
private theorem fs336_cancel_nat_mod_h (hr : Module.Flat S R) {p : ℕ} (hp : 1 < p) {w : V}
    (hw : (p : A) • w ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) :
    w ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  let I : Ideal A := Ideal.span {hA, (p : A)}
  have h1 : Ideal.Quotient.mk I hA = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : Ideal.Quotient.mk I (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let fb : Fin U.arity → A ⧸ I := fun l ↦ Ideal.Quotient.mk I (U.equation l)
  obtain ⟨x, hx, r, hr', hxr⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨u, rfl⟩ := (U.fs336_mem_relations_iff r).mp hr'
  have hcyc : ∑ i, bbar fb i (U.fs336_red I (u i)) = 0 := by
    have := congrArg (U.fs336_red I) hxr
    rw [map_add, fs336_red_smul, fs336_red_smul, h1, h2, zero_smul, zero_smul, zero_add, map_sum] at this
    simpa only [fs336_reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))] using this
  have hpk : ((p : ℕ) : A ⧸ I) = 0 := by rw [← map_natCast (Ideal.Quotient.mk I), h2]
  obtain ⟨C, hC⟩ := graded_h1 p hp hpk fb (U.fs336_reduced_h1 hr p I rfl) _ hcyc
  choose c hc using fun a b ↦ (U.fs336_red_lift I (C a b)).imp fun _ hv ↦ hv.1
  have hdiff (i : Fin U.arity) :
      ∃ s t : V, u i - ∑ l, U.fs336_relation l (alt c i l) = hA • s + (p : A) • t := by
    apply fs336_decomp_pair
    intro μ
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← fs336_red_apply]
    have hz : U.fs336_red I (u i - ∑ l, U.fs336_relation l (alt c i l)) = 0 := by
      rw [map_sub, map_sum, hC i, sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fs336_reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))]
      congr 1
      rw [alt_map (U.fs336_red I) c i l]
      simp only [hc]
    rw [hz, Finsupp.coe_zero, Pi.zero_apply]
  choose s t hst using hdiff
  have hzero := sum_sum_alt (fun i ↦ (U.fs336_relation i).toAddMonoidHom)
    (fun i l x ↦ U.fs336_relation_commute i l x) c
  simp only [LinearMap.toAddMonoidHom_coe] at hzero
  have hsum : ∑ i, U.fs336_relation i (u i) =
      hA • ∑ i, U.fs336_relation i (s i) + (p : A) • ∑ i, U.fs336_relation i (t i) := by
    have hu (i : Fin U.arity) : u i = ∑ l, U.fs336_relation l (alt c i l) + (hA • s i + (p : A) • t i) :=
      eq_add_of_sub_eq' (hst i)
    simp only [hu, map_add, map_smul, Finset.sum_add_distrib, hzero, zero_add, Finset.smul_sum]
  have key : (p : A) • (w - ∑ i, U.fs336_relation i (t i)) = hA • (a + ∑ i, U.fs336_relation i (s i)) := by
    rw [smul_sub, smul_add, ← hxr, hsum]
    abel
  let : Module.Flat S V := U.fs336_flat_symbols
  obtain ⟨z, hz⟩ := fs336_torsion_mod_h (M := V) (by omega) key
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.fs336_mem_relations_iff _).mpr ⟨t, rfl⟩))

private theorem fs336_nat_step (hr : Module.Flat S R) {n : ℕ} (hn : 0 < n) {w : V}
    (hw : (n : A) • w ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) :
    w ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  rcases Nat.eq_or_lt_of_le hn with h1 | hlt
  · simpa only [← h1, Nat.cast_one, one_smul] using hw
  · exact U.fs336_cancel_nat_mod_h hr hlt hw

private theorem fs336_raise_mem (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) b -
      U.equation i • Finsupp.single ν b ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  obtain ⟨X, hX⟩ := U.fs336_relation_single_decomp i ν b
  obtain ⟨c, hc⟩ := fs336_qInt_sub_dvd (A := A) (ν i + 1)
  have hq : algebraMap S A (qInt (ν i + 1)) = hA * c + ((ν i + 1 : ℕ) : A) :=
    sub_eq_iff_eq_add.mp hc
  have e : ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) b -
      U.equation i • Finsupp.single ν b =
      hA • (X - c • Finsupp.single (Function.update ν i (ν i + 1)) b) -
        U.fs336_relation i (Finsupp.single ν b) := by
    rw [hX, hq, add_smul, mul_smul, smul_sub]
    abel
  rw [e]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.fs336_mem_relations_iff _).mpr
      ⟨Pi.single i (Finsupp.single ν b), by
        rw [Fintype.sum_eq_single i (fun l hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]),
          Pi.single_eq_same]⟩))

private theorem fs336_prod_update {M : Type*} [CommMonoid M] (g : ℕ → M) (μ : Fin U.arity → ℕ)
    (i : Fin U.arity) (x : ℕ) :
    ∏ k, g (Function.update μ i x k) = g x * ∏ k ∈ Finset.univ.erase i, g (μ k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem fs336_predecessor {n : ℕ} (ν : Fin U.arity → ℕ) (hν : ∑ i, ν i = n+1) :
    ∃ (i : Fin U.arity) (μ : Fin U.arity → ℕ), ν = Function.update μ i (μ i + 1) ∧
      ∑ k, μ k = n := by
  obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra! hz
    simp only [hz, Finset.sum_const_zero] at hν
    omega
  set μ := Function.update ν i (ν i - 1) with hμdef
  have hνμ : ν = Function.update μ i (μ i + 1) := by
    rw [hμdef, Function.update_self, Function.update_idem, Nat.sub_add_cancel
      (Nat.pos_of_ne_zero hi), Function.update_eq_self]
  have hμsum : ∑ k, μ k = n := by
    rw [hμdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hν
    have : ∑ k ∈ Finset.univ.erase i, Function.update ν i (ν i - 1) k =
        ∑ k ∈ Finset.univ.erase i, ν k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this]
    omega
  exact ⟨i, μ, hνμ, hμsum⟩

private theorem fs336_factorial_mem : ∀ n (ν : Fin U.arity → ℕ), ∑ i, ν i = n → ∀ b : A,
    ((∏ i, (ν i).factorial : ℕ) : A) • Finsupp.single ν b -
      Finsupp.single (fun _ ↦ 0) (b * ∏ i, U.equation i ^ ν i) ∈
        hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  intro n
  induction n with
  | zero =>
    intro ν hν b
    have h0 : ν = fun _ ↦ 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hν) i (Finset.mem_univ i)
    subst h0
    simp only [Nat.factorial_zero, Finset.prod_const_one, Nat.cast_one, one_smul, pow_zero,
      mul_one, sub_self, Submodule.zero_mem]
  | succ n ih =>
    intro ν hν b
    obtain ⟨i, μ, hνμ, hμsum⟩ := U.fs336_predecessor ν hν
    rw [hνμ]
    have hfact : (∏ k, (Function.update μ i (μ i + 1) k).factorial : ℕ) =
        (∏ k, (μ k).factorial) * (μ i + 1) := by
      rw [fs336_prod_update U (fun t ↦ t.factorial), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Nat.factorial_succ]
      ring
    have hpow : (∏ k, U.equation k ^ Function.update μ i (μ i + 1) k) =
        U.equation i * ∏ k, U.equation k ^ μ k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ i), Function.update_self, pow_succ]
      have : ∏ k ∈ Finset.univ.erase i, U.equation k ^ Function.update μ i (μ i + 1) k =
          ∏ k ∈ Finset.univ.erase i, U.equation k ^ μ k :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]
      ring
    have e : ((∏ k, (Function.update μ i (μ i + 1) k).factorial : ℕ) : A) •
        Finsupp.single (Function.update μ i (μ i + 1)) b -
          Finsupp.single (fun _ ↦ 0) (b * ∏ k, U.equation k ^ Function.update μ i (μ i + 1) k) =
        ((∏ k, (μ k).factorial : ℕ) : A) • (((μ i + 1 : ℕ) : A) •
          Finsupp.single (Function.update μ i (μ i + 1)) b - U.equation i • Finsupp.single μ b) +
        (((∏ k, (μ k).factorial : ℕ) : A) • Finsupp.single μ (U.equation i * b) -
          Finsupp.single (fun _ ↦ 0) ((U.equation i * b) * ∏ k, U.equation k ^ μ k)) := by
      rw [hfact, hpow, Nat.cast_mul, mul_smul, Finsupp.smul_single (U.equation i), smul_eq_mul,
        smul_sub, show b * (U.equation i * ∏ k, U.equation k ^ μ k) =
          U.equation i * b * ∏ k, U.equation k ^ μ k by ring]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (U.fs336_raise_mem i μ b)) (ih μ hμsum _)

private theorem fs336_clear_denominators (v : V) : ∃ c : ℕ, 0 < c ∧ ∃ x : A,
    (c : A) • v - Finsupp.single (fun _ ↦ 0) x ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨1, Nat.one_pos, 0, by
      simp only [smul_zero, Finsupp.single_zero, sub_zero, Submodule.zero_mem]⟩
  | add v₁ v₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁, x₁, hx₁⟩ := h₁
    obtain ⟨c₂, hc₂, x₂, hx₂⟩ := h₂
    refine ⟨c₁ * c₂, Nat.mul_pos hc₁ hc₂, (c₂ : A) * x₁ + (c₁ : A) * x₂, ?_⟩
    have e : ((c₁ * c₂ : ℕ) : A) • (v₁ + v₂) -
        Finsupp.single (fun _ ↦ 0) ((c₂ : A) * x₁ + (c₁ : A) * x₂) =
        (c₂ : A) • ((c₁ : A) • v₁ - Finsupp.single (fun _ ↦ 0) x₁) +
          (c₁ : A) • ((c₂ : A) • v₂ - Finsupp.single (fun _ ↦ 0) x₂) := by
      rw [Finsupp.single_add, ← smul_eq_mul (c₂ : A), ← smul_eq_mul (c₁ : A),
        ← Finsupp.smul_single, ← Finsupp.smul_single, Nat.cast_mul, smul_add, smul_sub, smul_sub,
        smul_smul, smul_smul, mul_comm (c₂ : A)]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hx₂)
  | single ν b =>
    exact ⟨_, Finset.prod_pos fun i _ ↦ Nat.factorial_pos _, _,
      U.fs336_factorial_mem _ ν rfl b⟩

private theorem fs336_scalarDenoms_mod {u : A} (hu : u ∈ scalarDenoms A) :
    ∃ n : ℕ, 0 < n ∧ hA ∣ u - n := by
  rw [scalarDenoms] at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m + 1, Nat.succ_pos m, fs336_qInt_sub_dvd (m + 1)⟩
  | one => exact ⟨1, Nat.one_pos, by rw [Nat.cast_one, sub_self]; exact dvd_zero _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n₁, hn₁, c₁, hc₁⟩ := hx
    obtain ⟨n₂, hn₂, c₂, hc₂⟩ := hy
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, x * c₂ + n₂ * c₁, ?_⟩
    rw [Nat.cast_mul]
    linear_combination x * hc₂ + (n₂ : A) * hc₁

private theorem fs336_dvd_of_local (hflat : Module.Flat S A) (x : A) (z : Localization (scalarDenoms A))
    (hz : algebraMap A _ x = algebraMap A _ hA * z) : hA ∣ x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms A) z
  have h1 : algebraMap A (Localization (scalarDenoms A)) (x * s) =
      algebraMap A (Localization (scalarDenoms A)) (hA * a) := by
    rw [map_mul, hz, map_mul, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (scalarDenoms A) _).mp h1
  obtain ⟨n, hn, c, hc⟩ := fs336_scalarDenoms_mod (A := A) (mul_mem t.2 s.2)
  have hn' : (n : A) • x = hA • ((t : A) * a - c * x) := by
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination (-x) * hc + ht
  obtain ⟨y, hy⟩ := fs336_torsion_mod_h (M := A) hn hn'
  exact ⟨y, hy⟩

private theorem fs336_realize_le (q : V) (hq : q ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) :
    ∃ d : D, U.fs336_realize q = hA • d := by
  obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine ⟨U.fs336_realize a, ?_⟩
  rw [map_add, map_smul, LinearMap.mem_ker.mp (fs336_realize_ker_relations U hr), add_zero]

private theorem fs336_ker_realize_le (hr : Module.Flat S R) (v : V) (hv : U.fs336_realize v = 0) :
    v ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  obtain ⟨c, hc, x, hx⟩ := U.fs336_clear_denominators v
  obtain ⟨d, hd⟩ := U.fs336_realize_le _ hx
  have hd2 : -(x • U.generator (fun _ ↦ 0)) = hA • d := by
    rw [← hd, map_sub, map_smul, hv, smul_zero, zero_sub, fs336_realize,
      Finsupp.linearCombination_single]
  have hgen : (U.generator (fun _ ↦ 0) : Localization (scalarDenoms A)) = 1 := U.fs336_mixed_zero
  have hd3 := congrArg (fun t : D ↦ (t : Localization (scalarDenoms A))) hd2
  simp only [Submodule.coe_neg, Submodule.coe_smul, hgen, Algebra.smul_def, mul_one] at hd3
  have hx' : hA ∣ x := fs336_dvd_of_local U.flat x (-(d : Localization (scalarDenoms A))) (by
    rw [mul_neg, ← hd3, neg_neg])
  obtain ⟨y, rfl⟩ := hx'
  apply U.fs336_nat_step hr hc
  have hs : Finsupp.single (fun _ ↦ 0) (hA * y) ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
    rw [← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hx hs

private theorem fs336_ker_realize_le_pow (hr : Module.Flat S R) :
    ∀ m : ℕ, ∀ v : V, U.fs336_realize v = 0 → v ∈ (hA ^ m) • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  intro m
  induction m with
  | zero =>
    intro v _
    exact Submodule.mem_sup_left (by
      rw [pow_zero, one_smul]
      exact Submodule.mem_top)
  | succ m ih =>
    intro v hv
    obtain ⟨x, hx, r, hr', rfl⟩ := Submodule.mem_sup.mp (U.fs336_ker_realize_le hr v hv)
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have hw : U.fs336_realize w = 0 := by
      apply U.fs336_regular_span
      show hA • U.fs336_realize w = hA • 0
      rw [smul_zero, ← map_smul, ← add_zero (U.fs336_realize (hA • w)),
        ← LinearMap.mem_ker.mp (fs336_realize_ker_relations U hr'), ← map_add, hv]
      exact (LinearMap.mem_ker.mp (fs336_realize_ker_relations U hr')).symm
    obtain ⟨y, hy, r', hr'', rfl⟩ := Submodule.mem_sup.mp (ih w hw)
    obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [smul_add, smul_smul, ← pow_succ', add_assoc]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
      (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.smul_mem _ _ hr'') hr'))

private theorem fs336_realize_surjective : Function.Surjective U.fs336_realize := by
  rw [← LinearMap.range_eq_top, fs336_realize, Finsupp.range_linearCombination]
  have : Set.range U.generator = ((↑) : D → Localization (scalarDenoms A)) ⁻¹' Set.range U.mixed := by
    ext x
    constructor
    · rintro ⟨ν, rfl⟩
      exact ⟨ν, rfl⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, Subtype.ext hν⟩
  rw [this]
  exact Submodule.span_span_coe_preimage

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. Evaluation induces the isomorphism C/hᵐC → D/hᵐD. -/
private theorem fs336_relations_mod (_hr : Module.Flat S R) (m : ℕ+) :
    let N := (hA ^ (m : ℕ)) • (⊤ : Submodule A V) ⊔ U.fs336_relations
    let M := (hA ^ (m : ℕ)) • (⊤ : Submodule A D)
    ∃ e : (V ⧸ N) ≃ₗ[A] (D ⧸ M), ∀ v, e (N.mkQ v) = M.mkQ (U.fs336_realize v) := by
  intro N M
  let φ := M.mkQ ∘ₗ U.fs336_realize
  have hsurj : Function.Surjective φ := M.mkQ_surjective.comp U.fs336_realize_surjective
  have hker : LinearMap.ker φ = N := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hv
      obtain ⟨d, _, hd⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      obtain ⟨w, rfl⟩ := U.fs336_realize_surjective d
      have h0 : U.fs336_realize (v - (hA ^ (m : ℕ)) • w) = 0 := by rw [map_sub, map_smul, hd, sub_self]
      rw [show v = (hA ^ (m : ℕ)) • w + (v - (hA ^ (m : ℕ)) • w) by abel]
      exact N.add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
        (U.fs336_ker_realize_le_pow _hr m _ h0)
    · refine sup_le ?_ ?_
      · intro x hx
        obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
      · intro r hr
        rw [LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.mem_ker.mp (fs336_realize_ker_relations U hr), map_zero]
  exact ⟨(Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj), fun v ↦ rfl⟩

/-! ### Classical evaluation and the divided power filtration -/

section

open Crystalline

/-- The image in the classical envelope of the ith reduced equation. -/
private def fs336_cx (i : Fin U.arity) : U.classicalEnvelope.object :=
  U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) (U.equation i))

/-- The divided power monomial in the reduced equations. -/
private def fs336_mon (ν : Fin U.arity → ℕ) : U.classicalEnvelope.object :=
  ∏ i, U.classicalEnvelope.object.dividedPowers.dpow (ν i) (U.fs336_cx i)

private theorem fs336_cx_mem (i : Fin U.arity) : U.fs336_cx i ∈ U.classicalEnvelope.object.ideal := by
  have hJ := (dividedPowerEnvelope_factorization _ _ _ _ U.classicalEnvelope).1
  apply hJ
  apply Ideal.mem_map_of_mem
  apply Ideal.mem_map_of_mem
  exact U.generates ▸ Ideal.subset_span (Set.mem_range_self i)

private theorem fs336_mon_zero : U.fs336_mon (fun _ ↦ 0) = 1 := by
  simp only [fs336_mon, U.classicalEnvelope.object.dividedPowers.dpow_zero (U.fs336_cx_mem _),
    Finset.prod_const_one]

private theorem fs336_mon_mul (μ ν : Fin U.arity → ℕ) :
    U.fs336_mon μ * U.fs336_mon ν = ((∏ i, (μ i + ν i).choose (μ i) : ℕ) : U.classicalEnvelope.object) *
      U.fs336_mon (μ + ν) := by
  simp only [fs336_mon, ← Finset.prod_mul_distrib,
    U.classicalEnvelope.object.dividedPowers.mul_dpow (U.fs336_cx_mem _), Nat.cast_prod, Pi.add_apply]

private theorem fs336_cx_mul_mon (i : Fin U.arity) (ν : Fin U.arity → ℕ) :
    U.fs336_cx i * U.fs336_mon ν = ((ν i + 1 : ℕ) : U.classicalEnvelope.object) *
      U.fs336_mon (Function.update ν i (ν i + 1)) := by
  have h1 : U.fs336_cx i = U.fs336_mon (Function.update (fun _ ↦ 0) i 1) := by
    rw [fs336_mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      U.classicalEnvelope.object.dividedPowers.dpow_one (U.fs336_cx_mem _)]
    have : ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow
        (Function.update (fun _ ↦ 0) i 1 k) (U.fs336_cx k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
          U.classicalEnvelope.object.dividedPowers.dpow_zero (U.fs336_cx_mem _)]
    rw [this, mul_one]
  rw [h1, fs336_mon_mul]
  have hsum : Function.update (fun _ ↦ 0) i 1 + ν = Function.update ν i (ν i + 1) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, Function.update_self]
      ring
    · simp only [Pi.add_apply, Function.update_of_ne hk, zero_add]
  have hprod : (∏ k, (Function.update (fun _ ↦ 0) i 1 k + ν k).choose
      (Function.update (fun _ ↦ 0) i 1 k) : ℕ) = ν i + 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_eq_one fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Nat.choose_zero_right]]
    rw [mul_one, add_comm, Nat.choose_one_right]
  rw [hsum, hprod]

end

section

open Crystalline

/-- Evaluation of free symbols in the classical envelope. -/
private def fs336_phi : V →+ U.classicalEnvelope.object :=
  Finsupp.liftAddHom fun ν ↦ (AddMonoidHom.mulRight (U.fs336_mon ν)).comp
    (U.classicalEnvelope.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))).toAddMonoidHom

private theorem fs336_phi_single (ν : Fin U.arity → ℕ) (b : A) :
    U.fs336_phi (Finsupp.single ν b) =
      U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) b) * U.fs336_mon ν := by
  rw [fs336_phi, Finsupp.liftAddHom_apply_single]
  rfl

private theorem fs336_phi_smul (a : A) (v : V) :
    U.fs336_phi (a • v) =
      U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) a) * U.fs336_phi v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | single ν b => rw [Finsupp.smul_single, smul_eq_mul, fs336_phi_single, fs336_phi_single, map_mul, map_mul,
      mul_assoc]

private theorem fs336_mk_h : Ideal.Quotient.mk (hIdeal A) hA = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem fs336_phi_relation (i : Fin U.arity) (v : V) : U.fs336_phi (U.fs336_relation i v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single ν b =>
    obtain ⟨X, hX⟩ := U.fs336_relation_single_decomp i ν b
    have hq : Ideal.Quotient.mk (hIdeal A) (algebraMap S A (qInt (ν i + 1))) =
        ((ν i + 1 : ℕ) : A ⧸ hIdeal A) := by
      obtain ⟨c, hc⟩ := fs336_qInt_sub_dvd (A := A) (ν i + 1)
      rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk (hIdeal A)), ← map_sub, hc, map_mul,
        fs336_mk_h, zero_mul]
    rw [hX, map_add, map_sub, fs336_phi_smul, fs336_phi_smul, fs336_phi_smul, fs336_mk_h, map_zero, zero_mul, add_zero,
      fs336_phi_single, fs336_phi_single, hq, map_natCast]
    have hc := U.fs336_cx_mul_mon i ν
    rw [fs336_cx] at hc
    rw [mul_left_comm, hc]
    ring

private theorem fs336_phi_kills (v : V) (hv : v ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) :
    U.fs336_phi v = 0 := by
  obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨u, rfl⟩ := (U.fs336_mem_relations_iff r).mp hr
  rw [map_add, fs336_phi_smul, fs336_mk_h, map_zero, zero_mul, zero_add, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ U.fs336_phi_relation i (u i)

private theorem fs336_polynomial_monomial
    (ψ : DividedPowers.DPMorphism
      (DividedPowers.setIndexedDividedPowerPolynomialDividedPowers (botDPRing A₀) (Fin U.arity))
      U.classicalEnvelope.object.dividedPowers)
    (hψ2 : ∀ i : Fin U.arity, ψ (DividedPowers.dividedPowerPolynomialVariable (botDPRing A₀) i) =
      U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) (U.equation i)))
    (n : Fin U.arity →₀ ℕ) :
    ψ.toRingHom (DividedPowers.dividedPowerPolynomialMonomial (botDPRing A₀) n) =
      U.fs336_mon n := by
  rw [DividedPowers.dividedPowerPolynomialMonomial, map_finsuppProd]
  have hstep (i : Fin U.arity) (m : ℕ) :
      ψ.toRingHom (DividedPowerAlgebra.dp _ m (Finsupp.single i 1)) =
      U.classicalEnvelope.object.dividedPowers.dpow m (U.fs336_cx i) := by
    have hv := DividedPowers.setIndexedDividedPowerPolynomialDividedPowers_dpow_variable
      (botDPRing (A ⧸ hIdeal A)) i m
    rw [DividedPowers.dividedPowerPolynomialVariableMonomial] at hv
    rw [← hv, ← ψ.dpow_comp _ (DividedPowers.variable_mem_polynomialIdeal _ i)]
    exact congrArg _ (hψ2 i)
  simp only [hstep]
  rw [Finsupp.prod_fintype _ _ (by
    intro i
    exact U.classicalEnvelope.object.dividedPowers.dpow_zero (U.fs336_cx_mem i))]
  rfl

private theorem fs336_phi_surjective : Function.Surjective U.fs336_phi := by
  let J₀ := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))
  have hf' : J₀ = ⊥ ⊔
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := by
    rw [bot_sup_eq]
    show Ideal.map _ (RingHom.ker U.ε.toRingHom) = _
    rw [← U.generates, Ideal.map_span, ← Set.range_comp]
    rfl
  have hf : J₀ = (botDPRing (A ⧸ hIdeal A)).ideal ⊔
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := hf'
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := surjectiveDividedPowerPolynomialMap (botDPRing (A ⧸ hIdeal A))
    (Fin U.arity) J₀ ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
    (fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) hf U.classicalEnvelope
  have halg (a : botDPRing (A ⧸ hIdeal A)) : ψ.toRingHom (algebraMap _ _ a) =
      U.classicalEnvelope.algebraMap.toRingHom a := by
    have h1 := congrArg (fun q ↦ DividedPowers.DPMorphism.toRingHom q a) hψ1
    have h2 := congrArg (fun q : _ →+* _ ↦ q a) U.classicalEnvelope.algebraMap_comp
    exact h1.trans h2.symm
  intro y
  obtain ⟨p, rfl⟩ := hψ3 y
  change ∃ v, U.fs336_phi v = ψ.toRingHom p
  have hp : p ∈ Submodule.span (botDPRing (A ⧸ hIdeal A))
      (Set.range (DividedPowers.dividedPowerPolynomialMonomial
      (botDPRing (A ⧸ hIdeal A)) (ι := Fin U.arity))) := by
    rw [DividedPowers.monomial_span_eq_top]
    trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨Finsupp.single (⇑n) 1, ?_⟩
    rw [fs336_phi_single, map_one, map_one, one_mul, U.fs336_polynomial_monomial ψ hψ2]
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a' • v, ?_⟩
    rw [fs336_phi_smul, hv]
    refine (congrArg (· * ψ.toRingHom x) (halg (Ideal.Quotient.mk (hIdeal A) a')).symm).trans ?_
    rw [← map_mul]
    exact congrArg ψ.toRingHom (Algebra.smul_def _ _).symm

open scoped TensorProduct

private theorem fs336_ratIncl_injective (hflat : Module.Flat S A) :
    Function.Injective (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : TensorProduct.mk ℤ ℚ A₀ 1 x = 0 := hx
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A₀ 1)).mp h1
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs0 : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h2 : ((s : ℤ) : A) * y ∈ hIdeal A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_intCast, ← zsmul_eq_mul]
    exact hs
  have h3 : ((s : ℤ).natAbs : A) * y ∈ hIdeal A := by
    rcases Int.natAbs_eq (s : ℤ) with h | h
    · rw [h, Int.cast_natCast] at h2
      exact h2
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at h2
      have h2' := (hIdeal A).neg_mem h2
      rwa [neg_neg] at h2'
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h3
  obtain ⟨w, hw⟩ := fs336_torsion_mod_h (M := A) (Int.natAbs_pos.mpr hs0)
    (w := y) (y := z) (by rw [smul_eq_mul, smul_eq_mul, mul_comm hA, hz])
  rw [Ideal.Quotient.eq_zero_iff_mem, hw, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private theorem fs336_envelope_to_rat : ∃ g : U.classicalEnvelope.object →+* (ℚ ⊗[ℤ] A₀),
    ∀ x, g (U.classicalEnvelope.algebraMap.toRingHom x) =
      (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀) x := by
  let E := U.classicalEnvelope
  let b : A₀ →+* ℚ ⊗[ℤ] A₀ := (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀).toRingHom
  let J := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))
  let C : DividedPowerRing := .of (ℚ ⊗[ℤ] A₀) (J.map b)
    (DividedPowers.RatAlgebra.dividedPowers _)
  have ha : (botDPRing A₀).dividedPowers.IsDPMorphism C.dividedPowers
      (b.comp (RingHom.id A₀)) := by
    refine ⟨?_, fun {n} x hx ↦ ?_⟩
    · change Ideal.map _ ⊥ ≤ _
      rw [Ideal.map_bot]
      exact bot_le
    · have hx0 : x = 0 := hx
      subst hx0
      rcases eq_or_ne n 0 with rfl | hn
      · rw [C.dividedPowers.dpow_zero (by rw [map_zero]; exact Submodule.zero_mem _),
          (botDPRing A₀).dividedPowers.dpow_zero hx, map_one]
      · rw [map_zero, C.dividedPowers.dpow_eval_zero hn,
          (botDPRing A₀).dividedPowers.dpow_eval_zero hn, map_zero]
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A₀)
      ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
      (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom (J := C.ideal) b le_rfl, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv C a).symm t
  refine ⟨q.val.toRingHom, fun x ↦ ?_⟩
  have h := congrArg Subtype.val ((E.homEquiv C a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact DFunLike.congr_fun (congrArg IdealPair.Hom.toRingHom h) x

private theorem fs336_ker_phi_le (hr : Module.Flat S R) (v : V) (hv : U.fs336_phi v = 0) :
    v ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  obtain ⟨c, hc, x, hx⟩ := U.fs336_clear_denominators v
  have h1 := U.fs336_phi_kills _ hx
  rw [map_sub, fs336_phi_smul, hv, mul_zero, zero_sub, neg_eq_zero, fs336_phi_single, fs336_mon_zero,
    mul_one] at h1
  obtain ⟨g, hg⟩ := U.fs336_envelope_to_rat
  have h2 := hg (Ideal.Quotient.mk (hIdeal A) x)
  rw [h1, map_zero, eq_comm, ← map_zero (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀)] at h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mp (fs336_ratIncl_injective U.flat h2)
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp h3
  refine U.fs336_nat_step hr hc ?_
  have h4 : Finsupp.single (fun _ ↦ 0) (y * hA) ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
    rw [mul_comm, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hx h4

private theorem fs336_mon_single (i : Fin U.arity) (m : ℕ) :
    U.fs336_mon (Function.update (fun _ ↦ 0) i m) =
      U.classicalEnvelope.object.dividedPowers.dpow m (U.fs336_cx i) := by
  rw [fs336_mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have : ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow
      (Function.update (fun _ ↦ 0) i m k) (U.fs336_cx k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        U.classicalEnvelope.object.dividedPowers.dpow_zero (U.fs336_cx_mem _)]
  rw [this, mul_one]

private theorem fs336_mon_split (ν : Fin U.arity → ℕ) (i : Fin U.arity) :
    U.fs336_mon ν = U.classicalEnvelope.object.dividedPowers.dpow (ν i) (U.fs336_cx i) *
      ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow (ν k) (U.fs336_cx k) := by
  rw [fs336_mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem fs336_sum_update_zero (i : Fin U.arity) (m : ℕ) :
    ∑ j, Function.update (fun _ ↦ (0 : ℕ)) i m j = m := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sum_const_zero, add_zero]

private theorem fs336_phi_mul_mem {a b : ℕ} {v w : V} (hv : v ∈ U.fs336_symbolTail a)
    (hw : w ∈ U.fs336_symbolTail b) :
    ∃ u ∈ U.fs336_symbolTail (a + b), U.fs336_phi u = U.fs336_phi v * U.fs336_phi w := by
  rw [fs336_symbolTail, Finsupp.supported_eq_span_single] at hv hw
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, zero_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u₁, h₁, e₁⟩ := hx
    obtain ⟨u₂, h₂, e₂⟩ := hy
    exact ⟨u₁ + u₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂, map_add, add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, e⟩ := hx
    exact ⟨c • u, Submodule.smul_mem _ c hu, by rw [fs336_phi_smul, e, fs336_phi_smul, mul_assoc]⟩
  | mem x hx =>
    obtain ⟨μ, hμ, rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u₁, h₁, e₁⟩ := hx
      obtain ⟨u₂, h₂, e₂⟩ := hy
      exact ⟨u₁ + u₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂, map_add, mul_add]⟩
    | smul c y _ hy =>
      obtain ⟨u, hu, e⟩ := hy
      exact ⟨c • u, Submodule.smul_mem _ c hu, by rw [fs336_phi_smul, e, fs336_phi_smul, mul_left_comm]⟩
    | mem y hy =>
      obtain ⟨ν, hν, rfl⟩ := hy
      refine ⟨Finsupp.single (μ + ν) ((∏ i, (μ i + ν i).choose (μ i) : ℕ) : A), ?_, ?_⟩
      · refine Finsupp.single_mem_supported A _ ?_
        change a + b ≤ ∑ i, (μ + ν) i
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        exact Nat.add_le_add hμ hν
      · rw [fs336_phi_single, fs336_phi_single, fs336_phi_single, map_one, map_one, one_mul, one_mul, fs336_mon_mul,
          map_natCast, map_natCast]

private theorem fs336_mem_symbolTail_zero (v : V) : v ∈ U.fs336_symbolTail 0 :=
  (Finsupp.mem_supported A v).mpr fun _ _ ↦ Nat.zero_le _

/-- The image of a degree tail in the classical envelope, as an ideal. -/
private def fs336_tailIdeal (k : ℕ) : Ideal U.classicalEnvelope.object where
  carrier := U.fs336_phi '' (U.fs336_symbolTail k : Set V)
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, Submodule.add_mem _ hv hw, map_add _ _ _⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := U.fs336_phi_surjective c
    obtain ⟨u, hu, e⟩ := U.fs336_phi_mul_mem (U.fs336_mem_symbolTail_zero w) hv
    exact ⟨u, by rwa [zero_add] at hu, e⟩

private theorem fs336_tailIdeal_anti {j k : ℕ} (h : j ≤ k) : U.fs336_tailIdeal k ≤ U.fs336_tailIdeal j := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, Finsupp.supported_mono (fun ν hν ↦ le_trans h hν) hv, rfl⟩

private theorem fs336_tailIdeal_mul {a b : ℕ} {x y : U.classicalEnvelope.object}
    (hx : x ∈ U.fs336_tailIdeal a) (hy : y ∈ U.fs336_tailIdeal b) : x * y ∈ U.fs336_tailIdeal (a + b) := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact U.fs336_phi_mul_mem hv hw

private theorem fs336_mon_mem_tailIdeal (ν : Fin U.arity → ℕ) : U.fs336_mon ν ∈ U.fs336_tailIdeal (∑ i, ν i) :=
  ⟨Finsupp.single ν 1, Finsupp.single_mem_supported A _
    (show ∑ i, ν i ≤ ∑ i, ν i from le_rfl), by
    rw [fs336_phi_single, map_one, map_one, one_mul]⟩

private theorem fs336_dpow_mon_mem {ν : Fin U.arity → ℕ} (hν : ν ≠ 0) (n : ℕ) :
    U.classicalEnvelope.object.dividedPowers.dpow n (U.fs336_mon ν) ∈ U.fs336_tailIdeal n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
  have hi' : ν i ≠ 0 := hi
  rw [U.fs336_mon_split ν i, mul_comm,
    U.classicalEnvelope.object.dividedPowers.dpow_mul
      (U.classicalEnvelope.object.dividedPowers.dpow_mem hi' (U.fs336_cx_mem i)),
    U.classicalEnvelope.object.dividedPowers.dpow_comp hi' (U.fs336_cx_mem i), ← U.fs336_mon_single]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
  refine U.fs336_tailIdeal_anti (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hi')) ?_
  have := U.fs336_mon_mem_tailIdeal (Function.update (fun _ ↦ 0) i (n * ν i))
  rwa [fs336_sum_update_zero] at this

private theorem fs336_phi_supported_mem (v : V)
    (hv : v ∈ Finsupp.supported A A {ν : Fin U.arity → ℕ | ν ≠ 0}) :
    U.fs336_phi v ∈ Ideal.span {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.fs336_mon ν = y} := by
  rw [Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [fs336_phi_smul]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    obtain ⟨ν, hν, rfl⟩ := hx
    rw [fs336_phi_single, map_one, map_one, one_mul]
    exact Ideal.subset_span ⟨ν, hν, rfl⟩

private theorem fs336_kernel_le_span :
    ((RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))).map
      U.classicalEnvelope.algebraMap.toRingHom ≤
        Ideal.span {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.fs336_mon ν = y} := by
  have hJ : (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A)) =
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := by
    rw [← U.generates, Ideal.map_span, ← Set.range_comp]
    rfl
  refine Ideal.map_le_iff_le_comap.mpr (hJ.le.trans ?_)
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine Ideal.mem_comap.mpr (Ideal.subset_span ?_)
  refine ⟨Function.update (fun _ ↦ 0) i 1, fun h ↦ ?_, ?_⟩
  · have h' := congrFun h i
    simp only [Function.update_self, Pi.zero_apply, one_ne_zero] at h'
  · rw [U.fs336_mon_single, U.classicalEnvelope.object.dividedPowers.dpow_one (U.fs336_cx_mem i)]
    rfl

private theorem fs336_ideal_eq_span :
    U.classicalEnvelope.object.ideal =
      Ideal.span {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.fs336_mon ν = y} := by
  let Sg := {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.fs336_mon ν = y}
  have hle : Ideal.span Sg ≤ U.classicalEnvelope.object.ideal := by
    rw [Ideal.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
    rw [U.fs336_mon_split ν i]
    exact Ideal.mul_mem_right _ _
      (U.classicalEnvelope.object.dividedPowers.dpow_mem hi (U.fs336_cx_mem i))
  refine le_antisymm (fun y hy ↦ ?_) hle
  obtain ⟨v, rfl⟩ := U.fs336_phi_surjective y
  let v₀ := v - Finsupp.single (fun _ ↦ 0) (v (fun _ ↦ 0))
  have hv₀ : v₀ ∈ Finsupp.supported A A {ν : Fin U.arity → ℕ | ν ≠ 0} := by
    rw [Finsupp.mem_supported']
    intro x hx
    have hx0 : x = fun _ ↦ 0 := not_not.mp hx
    subst hx0
    simp only [v₀, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, sub_self]
  have h1 := U.fs336_phi_supported_mem v₀ hv₀
  have hsplit : U.fs336_phi v = U.fs336_phi v₀ +
      U.classicalEnvelope.algebraMap.toRingHom
        (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0))) := by
    conv_lhs => rw [show v = v₀ + Finsupp.single (fun _ ↦ 0) (v (fun _ ↦ 0)) from
      (sub_add_cancel _ _).symm]
    rw [map_add, fs336_phi_single, fs336_mon_zero, mul_one]
  have h2 : U.classicalEnvelope.algebraMap.toRingHom
      (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0))) ∈ U.classicalEnvelope.object.ideal := by
    have h := Ideal.sub_mem _ hy (hle h1)
    rwa [hsplit, add_sub_cancel_left] at h
  obtain ⟨_, p, hp_alg, _, _, hker, _⟩ :=
    dividedPowerEnvelope_factorization _ _ _ _ U.classicalEnvelope
  have h2' : p (U.classicalEnvelope.algebraMap.toRingHom
      (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0)))) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hp_alg _).symm.trans h2')
  rw [hsplit]
  exact Submodule.add_mem _ h1 (U.fs336_kernel_le_span (Ideal.mem_map_of_mem _ h3))

private theorem fs336_tailIdeal_eq (k : ℕ) :
    U.fs336_tailIdeal k = U.classicalEnvelope.object.dividedPowers.pdFiltration k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, fs336_symbolTail, Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [fs336_phi_smul]; exact Ideal.mul_mem_left _ _ hx
    | mem x hx =>
      obtain ⟨ν, hν, rfl⟩ := hx
      rw [fs336_phi_single, map_one, map_one, one_mul]
      exact U.classicalEnvelope.object.dividedPowers.prod_dpow_mem_pdFiltration
        (fun i _ ↦ U.fs336_cx_mem i) hν
  · rw [U.classicalEnvelope.object.dividedPowers.pdFiltration_le_iff_of_eq_span U.fs336_ideal_eq_span]
    intro l hl hn
    induction l generalizing k with
    | nil =>
      have hk : k ≤ 0 := by simpa only [List.map_nil, List.sum_nil] using hn
      rw [List.map_nil, List.prod_nil]
      exact U.fs336_tailIdeal_anti hk ⟨Finsupp.single (fun _ ↦ 0) 1, U.fs336_mem_symbolTail_zero _, by
        rw [fs336_phi_single, map_one, map_one, one_mul, fs336_mon_zero]⟩
    | cons q l ih =>
      obtain ⟨ν, hν, hq⟩ := hl q List.mem_cons_self
      rw [List.map_cons, List.prod_cons]
      have h1 : U.classicalEnvelope.object.dividedPowers.dpow q.1 q.2 ∈ U.fs336_tailIdeal q.1 :=
        hq ▸ U.fs336_dpow_mon_mem hν q.1
      have h2 := ih ((l.map Prod.fst).sum) (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) le_rfl
      refine U.fs336_tailIdeal_anti ?_ (U.fs336_tailIdeal_mul h1 h2)
      simpa only [List.map_cons, List.sum_cons] using hn

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. At h=0 evaluation is the ordinary envelope, with every degree
tail mapping onto the corresponding divided power filtration ideal. -/
private theorem fs336_relations_classical (_hr : Module.Flat S R) :
    let E := U.classicalEnvelope
    let N := hA • (⊤ : Submodule A V) ⊔ U.fs336_relations
    ∃ e : (V ⧸ N) ≃+ E.object,
      (∀ (ν : Fin U.arity → ℕ) (b : A), e (N.mkQ (Finsupp.single ν b)) =
        E.algebraMap.toRingHom (Ideal.Quotient.mk _ b) *
        ∏ i, E.object.dividedPowers.dpow (ν i) (E.algebraMap.toRingHom (Ideal.Quotient.mk _ (U.equation i)))) ∧
      ∀ k, (fun v ↦ e (N.mkQ v)) '' (U.fs336_symbolTail k : Set V) =
        (E.object.dividedPowers.pdFiltration k : Set E.object) := by
  intro E N
  let : Module A E.object :=
    Module.compHom E.object (E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A)))
  let φ : V →ₗ[A] E.object :=
    { toFun := U.fs336_phi
      map_add' := map_add U.fs336_phi
      map_smul' := fun a v ↦ U.fs336_phi_smul a v }
  have hker : N = LinearMap.ker φ :=
    le_antisymm (fun v hv ↦ U.fs336_phi_kills v hv) (fun v hv ↦ U.fs336_ker_phi_le _hr v hv)
  let e := ((Submodule.quotEquivOfEq N _ hker).trans
    (φ.quotKerEquivOfSurjective U.fs336_phi_surjective)).toAddEquiv
  have he : (fun v ↦ e (N.mkQ v)) = U.fs336_phi := rfl
  refine ⟨e, fun ν b ↦ ?_, fun k ↦ ?_⟩
  · exact U.fs336_phi_single ν b
  · rw [he]
    exact congrArg (fun I : Ideal E.object ↦ (I : Set E.object)) (U.fs336_tailIdeal_eq k)

/-! ### Cofinality of the weighted and original filtrations -/

/-- Paper: Complete Definition A.3.3.4, p. 471. The inverse image of G in V includes hᵐV.
Truncated subtraction gives the whole degree tail once j ≥ N. -/
private def fs336_weighted (m N : ℕ) : Submodule A V :=
  (hA ^ m) • (⊤ : Submodule A V) ⊔
    ⨆ j : Fin m, (hA ^ j.val) • U.fs336_symbolTail (N-j.val)

/-- Paper: Complete Definition A.3.3.4, p. 471. Kernel in V for the simultaneous cokernel
H at precision (m,ℓ,N), formed after imposing ℓ!G modulo hᵐ. -/
private def fs336_weightedLevel (m ℓ N : ℕ) : Submodule A V :=
  (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ.factorial : A) • U.fs336_weighted m N ⊔ U.fs336_relations

section

private theorem fs336_sum_update (ν : Fin U.arity → ℕ) (i : Fin U.arity) (a : ℕ) :
    (∑ j, Function.update ν i a j) = a + ∑ j ∈ Finset.univ.erase i, ν j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

private theorem fs336_weighted_single (m N j : ℕ) (ν : Fin U.arity → ℕ) (b : A)
    (hν : N ≤ j + ∑ i, ν i) :
    hA ^ j • Finsupp.single ν b ∈ U.fs336_weighted m N := by
  rw [fs336_weighted]
  by_cases hj : j < m
  · exact Submodule.mem_sup_right (le_iSup (fun t : Fin m ↦ hA ^ t.val • U.fs336_symbolTail (N-t.val))
      ⟨j, hj⟩ (Submodule.smul_mem_pointwise_smul _ _ _
        (Finsupp.single_mem_supported A b (show N - j ≤ ∑ i, ν i by omega))))
  · exact Submodule.mem_sup_left (fs336_scalarSubmodule_le_of_dvd (pow_dvd_pow hA (Nat.le_of_not_gt hj)) _
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

private theorem fs336_relation_weighted_single (m N j : ℕ) (i : Fin U.arity)
    (ν : Fin U.arity → ℕ) (hν : N ≤ j + ∑ t, ν t) :
    U.fs336_relation i (hA ^ j • Finsupp.single ν 1) ∈ U.fs336_weighted m N := by
  simp only [map_smul, fs336_relation, Finsupp.linearCombination_single, one_smul,
    smul_add, smul_sub, Finset.smul_sum]
  have hsum := fs336_sum_update U ν i (ν i)
  rw [Function.update_eq_self] at hsum
  have hweight := hν
  rw [hsum] at hweight
  refine Submodule.add_mem _ (Submodule.sub_mem _ (fs336_weighted_single U _ _ _ _ _ hν) ?_) ?_
  · apply fs336_weighted_single
    rw [fs336_sum_update U]
    omega
  · apply Submodule.sum_mem
    intro r hr
    have hrν := (Finset.mem_Icc.mp hr).2
    rw [← smul_eq_mul (hA ^ r), ← Finsupp.smul_single, ← mul_smul, ← pow_add]
    apply fs336_weighted_single
    rw [fs336_sum_update U]
    omega

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. Each relation operator preserves the weighted cutoff. -/
private theorem fs336_relation_preserves_weight (m : ℕ+) (N : ℕ) (i : Fin U.arity) :
    (U.fs336_weighted m N).map (U.fs336_relation i) ≤ U.fs336_weighted m N := by
  rw [Submodule.map_le_iff_le_comap]
  change (hA ^ (m : ℕ)) • (⊤ : Submodule A V) ⊔
    (⨆ j : Fin (m : ℕ), hA ^ j.val • U.fs336_symbolTail (N-j.val)) ≤ _
  refine sup_le ?_ (iSup_le fun j ↦ ?_)
  · intro w hw
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    rw [Submodule.mem_comap, map_smul, fs336_weighted]
    exact Submodule.mem_sup_left
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · rw [fs336_symbolTail, Finsupp.supported_eq_span_single, Submodule.pointwise_smul_def,
      Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    have hdegree : N - j.val ≤ ∑ t, ν t := hν
    exact fs336_relation_weighted_single U _ _ _ _ _ (by omega)

section

private theorem fs336_symbolTail_anti : Antitone U.fs336_symbolTail :=
  fun _ _ hle ↦ Finsupp.supported_mono (fun _ hν ↦ hle.trans hν)

private theorem fs336_symbolTail_le_weighted {m N : ℕ} (hm : 0 < m) :
    U.fs336_symbolTail N ≤ U.fs336_weighted m N := by
  have hj := le_iSup (fun j : Fin m ↦ hA ^ j.val • U.fs336_symbolTail (N - j.val)) ⟨0, hm⟩
  rw [fs336_weighted]
  exact (by simpa only [pow_zero, Nat.sub_zero, one_smul] using hj : _ ≤ _).trans le_sup_right

private theorem fs336_weighted_le_symbolTail {m N k : ℕ} (hNk : k + m ≤ N) :
    U.fs336_weighted m N ≤ (hA ^ m) • (⊤ : Submodule A V) ⊔ U.fs336_symbolTail k := by
  rw [fs336_weighted]
  refine sup_le_sup_left (iSup_le fun j ↦ ?_) _
  exact (Submodule.smul_le_self_of_tower _ _).trans (fs336_symbolTail_anti U (by omega))

private theorem fs336_qInt_dvd_multiple (a b : ℕ) : qInt a ∣ qInt (a * b) := by
  let c := TauCeti.QCrys.qInteger (Polynomial.X ^ a : S) b
  refine ⟨c, ?_⟩
  have hh : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hbase (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
    rw [Masullo.ADII.qInt_eq_sum, h]
    exact geom_sum_mul _ _
  apply mul_right_cancel₀ hh
  rw [mul_right_comm, hbase, hbase, mul_comm _ c]
  symm
  rw [pow_mul]
  exact TauCeti.QCrys.qInteger_mul_sub_one _ _

private theorem fs336_qInt_pow_dvd_qFactorial (a m : ℕ) (ha : 0 < a) :
    qInt a ^ m ∣ d (m * a) := by
  induction m with
  | zero => simp only [pow_zero, one_dvd]
  | succ m ih =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos m) ha).ne'
    have hs : d (m.succ * a) = d t * qInt (m.succ * a) := by
      rw [ht, Masullo.ADII.d_eq_prod, Finset.prod_range_succ, ← Masullo.ADII.d_eq_prod]
    have hle : m * a ≤ t := by
      rw [Nat.succ_mul] at ht
      omega
    rw [pow_succ, hs]
    exact mul_dvd_mul (ih.trans (fs336_qFactorial_dvd hle))
      (by simpa only [Nat.mul_comm a m.succ] using fs336_qInt_dvd_multiple a m.succ)

private theorem fs336_factorial_pow_dvd_factorial_mul (a m : ℕ) :
    a.factorial ^ m ∣ (m * a).factorial := by
  induction m with
  | zero => exact one_dvd _
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul ih (dvd_refl _)).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem fs336_power_decomposition {a b z : A} (hab : z ∣ a - b) (m : ℕ) :
    ∃ c t, a ^ m = b * c + z ^ m * t := by
  obtain ⟨u, hu⟩ := hab
  have he : a - z * u = b := by linear_combination hu
  obtain ⟨c, hc⟩ := he ▸ sub_dvd_pow_sub_pow a (z * u) m
  rw [mul_pow] at hc
  exact ⟨c, u ^ m, by linear_combination hc⟩

private theorem fs336_le_sup_scalar_of_decomposition {M : Type*} [AddCommGroup M] [Module A M]
    {a b z c t : A} (ha : a = b * c + z * t) {W T : Submodule A M} (hWT : W ≤ T) :
    a • W ≤ z • (⊤ : Submodule A M) ⊔ b • T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  rw [ha, add_smul, mul_smul, mul_smul]
  exact Submodule.add_mem _
    (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ (T.smul_mem c (hWT hx))))
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. The two systems of neighborhoods are cofinal at fixed h-precision. -/
private theorem fs336_weighted_cofinal (m : ℕ+) :
    let Hm := (hA ^ (m : ℕ)) • (⊤ : Submodule A V)
    let F := fun k ↦ Hm ⊔ algebraMap S A (d k) • U.fs336_symbolTail k
    let G := fun (ℓ N : ℕ) ↦ Hm ⊔ (ℓ.factorial : A) • U.fs336_weighted m N
    (∀ ℓ N : ℕ+, ∃ k : ℕ+, F k ≤ G ℓ N) ∧
      (∀ k : ℕ+, ∃ ℓ N : ℕ+, G ℓ N ≤ F k) := by
  dsimp only
  constructor
  · intro ℓ N
    let a := (ℓ : ℕ).factorial
    let k : ℕ+ := ⟨max (N : ℕ) ((m : ℕ) * a), N.pos.trans_le (le_max_left _ _)⟩
    have ha : h ∣ qInt a - (a : S) := by
      simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
        (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt a) (a := (1 : ℤ)))
    have haA := map_dvd (algebraMap S A) ha
    rw [map_sub, map_natCast] at haA
    obtain ⟨c, t, ht⟩ := fs336_power_decomposition haA (m : ℕ)
    have hq := (fs336_qInt_pow_dvd_qFactorial a m (Nat.factorial_pos _)).trans
      (fs336_qFactorial_dvd (show (m : ℕ) * a ≤ (k : ℕ) from le_max_right _ _))
    obtain ⟨u, hu⟩ := map_dvd (algebraMap S A) hq
    refine ⟨k, sup_le le_sup_left ?_⟩
    apply fs336_le_sup_scalar_of_decomposition (c := c * u) (t := t * u)
    · rw [hu, map_pow, ht]
      ring
    · exact (fs336_symbolTail_anti U (show (N : ℕ) ≤ k from le_max_left _ _)).trans
        (fs336_symbolTail_le_weighted U m.pos)
  · intro k
    let ℓ : ℕ+ := ⟨(m : ℕ) * (k : ℕ), Nat.mul_pos m.pos k.pos⟩
    let N : ℕ+ := ⟨(k : ℕ) + (m : ℕ), Nat.add_pos_left k.pos _⟩
    have ha : h ∣ ((k : ℕ).factorial : S) - d k := by
      rw [dvd_sub_comm]
      simpa only [h, map_one, factorial_eval_one, Polynomial.C_eq_natCast] using
        (Polynomial.X_sub_C_dvd_sub_C_eval (p := d k) (a := (1 : ℤ)))
    have haA := map_dvd (algebraMap S A) ha
    rw [map_sub, map_natCast] at haA
    obtain ⟨c, t, ht⟩ := fs336_power_decomposition haA (m : ℕ)
    obtain ⟨u, hu⟩ := map_dvd (Nat.castRingHom A) (fs336_factorial_pow_dvd_factorial_mul k m)
    rw [map_pow] at hu
    change (((m : ℕ) * (k : ℕ)).factorial : A) = (((k : ℕ).factorial : A) ^ (m : ℕ)) * u at hu
    refine ⟨ℓ, N, sup_le le_sup_left ?_⟩
    refine (smul_mono_right _ (fs336_weighted_le_symbolTail U (m := m) (N := N) (k := k) le_rfl)).trans ?_
    rw [Submodule.smul_sup']
    refine sup_le ((Submodule.smul_le_self_of_tower _ _).trans le_sup_left) ?_
    apply fs336_le_sup_scalar_of_decomposition (c := c * u) (t := t * u)
    · change (((m : ℕ) * (k : ℕ)).factorial : A) = _
      rw [hu, ht]
      ring
    · exact le_rfl

/-- Paper: Complete Definition A.3.3.4, p. 471. Transition quotients for the ℓ,N limit. -/
private theorem fs336_weightedLevel_anti (m : ℕ) :
    Antitone (fun n ↦ U.fs336_weightedLevel m (n+1) (n+1)) := by
  intro n n' hnn'
  have hs := Nat.succ_le_succ hnn'
  have hw : U.fs336_weighted m (n'+1) ≤ U.fs336_weighted m (n+1) := by
    simp only [fs336_weighted]
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact fs336_symbolTail_anti U (Nat.sub_le_sub_right hs _)
  have hd := map_dvd (Nat.castRingHom A) (Nat.factorial_dvd_factorial hs)
  change ((n+1).factorial : A) ∣ ((n'+1).factorial : A) at hd
  simp only [fs336_weightedLevel]
  exact sup_le_sup_right (sup_le_sup_left
    ((fs336_scalarSubmodule_le_of_dvd hd _).trans (smul_mono_right _ hw)) _) _

/-- Paper: Complete Definition A.3.3.4, p. 471. The layer Mₘ is the compatible families of
zeroth Koszul homology classes at the ordinary factorial precisions. -/
private def fs336_layer (m : ℕ) :=
  System.sections (fun n ↦ U.fs336_weightedLevel m (n+1) (n+1)) (U.fs336_weightedLevel_anti m)

section

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

private theorem fs336_sec_factor_of_le {K : ℕ → Submodule A M} {hK : Antitone K}
    (x : System.sections K hK) {a b : ℕ} (hab : a ≤ b) :
    Submodule.factor (hK hab) (x.val b) = x.val a := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val a)
    rw [← hv, Submodule.factor_mk]
  | succ b hab ih =>
    rw [← ih, ← x.2 b, Submodule.factor_comp_apply]

private theorem fs336_sec_factor {K : ℕ → Submodule A M} {hK : Antitone K}
    (x : System.sections K hK) (a b : ℕ) (hab : K b ≤ K a) :
    Submodule.factor hab (x.val b) = x.val a := by
  rw [← fs336_sec_factor_of_le x (le_max_right a b), ← fs336_sec_factor_of_le x (le_max_left a b),
    Submodule.factor_comp_apply]

/-- Transport compatible residues along a linear map and a choice of finer levels. -/
private def fs336_secMap {K : ℕ → Submodule A M} (hK : Antitone K) {K' : ℕ → Submodule A M'}
    (hK' : Antitone K') (f : M →ₗ[A] M') (u : ℕ → ℕ) (hu : ∀ n, K (u n) ≤ (K' n).comap f) :
    System.sections K hK →ₗ[A] System.sections K' hK' :=
  LinearMap.codRestrict _
    ((LinearMap.pi fun n ↦ ((K (u n)).mapQ (K' n) f (hu n)) ∘ₗ LinearMap.proj (u n)) ∘ₗ
      (System.sections K hK).subtype) (by
    intro x n
    have h1 := fs336_sec_factor x (u n) (max (u n) (u (n+1))) (hK (le_max_left _ _))
    have h2 := fs336_sec_factor x (u (n+1)) (max (u n) (u (n+1))) (hK (le_max_right _ _))
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val (max (u n) (u (n+1))))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
      LinearMap.proj_apply]
    rw [← h1, ← h2, ← hv, Submodule.factor_mk, Submodule.factor_mk]
    rfl)

private theorem fs336_secMap_val {K : ℕ → Submodule A M} (hK : Antitone K) {K' : ℕ → Submodule A M'}
    (hK' : Antitone K') (f : M →ₗ[A] M') (u : ℕ → ℕ) (hu : ∀ n, K (u n) ≤ (K' n).comap f)
    (x : System.sections K hK) (n : ℕ) :
    (fs336_secMap hK hK' f u hu x).val n = (K (u n)).mapQ (K' n) f (hu n) (x.val (u n)) := rfl

/-- Mutually cofinal filtrations of one module have the same compatible residues. -/
private def fs336_secCofinal {K₁ K₂ : ℕ → Submodule A M} (h₁ : Antitone K₁) (h₂ : Antitone K₂)
    (u v : ℕ → ℕ) (hu : ∀ n, K₁ (u n) ≤ K₂ n) (hv : ∀ n, K₂ (v n) ≤ K₁ n) :
    System.sections K₁ h₁ ≃ₗ[A] System.sections K₂ h₂ :=
  LinearEquiv.ofLinearMap (fs336_secMap h₁ h₂ LinearMap.id u hu) (fs336_secMap h₂ h₁ LinearMap.id v hv)
    (by
      ext y n : 3
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fs336_secMap_val]
      rw [← fs336_sec_factor y n (v (u n)) ((hv (u n)).trans (hu n))]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (y.val (v (u n)))
      rw [← hw]
      rfl)
    (by
      ext x n : 3
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fs336_secMap_val]
      rw [← fs336_sec_factor x n (u (v n)) ((hu (v n)).trans (hv n))]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (x.val (u (v n)))
      rw [← hw]
      rfl)

private theorem fs336_secComap_bijective {K' : ℕ → Submodule A M'} (hK' : Antitone K')
    (f : M →ₗ[A] M') (hf : Function.Surjective f)
    (hK : Antitone fun n ↦ (K' n).comap f) :
    Function.Bijective (fs336_secMap hK hK' f id (fun _ ↦ le_rfl)) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    have := congrArg (fun z : System.sections K' hK' ↦ z.val n) hxy
    simp only [fs336_secMap_val, id] at this
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.val n)
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (y.val n)
    rw [← ha, ← hb, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mapQ_apply, Submodule.Quotient.eq, ← map_sub] at this
    rw [← ha, ← hb, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact this
  · intro y
    choose a ha using fun n ↦ Submodule.mkQ_surjective _ (y.val n)
    choose b hb using fun n ↦ hf (a n)
    refine ⟨⟨fun n ↦ Submodule.mkQ _ (b n), fun n ↦ ?_⟩, ?_⟩
    · dsimp only
      have hy := y.2 n
      rw [← ha, ← ha, Submodule.factor_mk, ← hb, ← hb, Submodule.mkQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub] at hy
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact hy
    · apply Subtype.ext
      funext n
      rw [fs336_secMap_val, ← ha, ← hb]
      rfl

end

section

private theorem fs336_tail_eq_map (k : ℕ) : U.tail k = (U.fs336_symbolTail k).map U.fs336_realize := by
  rw [tail, fs336_symbolTail, fs336_realize, Finsupp.span_image_eq_map_linearCombination]

private theorem fs336_weightedG_anti (m : ℕ) {ℓ ℓ' N N' : ℕ} (hℓ : ℓ ≤ ℓ') (hN : N ≤ N') :
    (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ'.factorial : A) • U.fs336_weighted m N' ≤
      (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ.factorial : A) • U.fs336_weighted m N := by
  have hw : U.fs336_weighted m N' ≤ U.fs336_weighted m N := by
    simp only [fs336_weighted]
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact fs336_symbolTail_anti U (Nat.sub_le_sub_right hN _)
  have hd : (ℓ.factorial : A) ∣ (ℓ'.factorial : A) :=
    Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hℓ)
  exact sup_le_sup_left ((fs336_scalarSubmodule_le_of_dvd hd _).trans (smul_mono_right _ hw)) _

private theorem fs336_F_le_comap (m k : ℕ) :
    (hA ^ m) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.fs336_symbolTail k ≤
      (U.level m k).comap U.fs336_realize := by
  refine sup_le ?_ ?_
  · intro x hx
    obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [Submodule.mem_comap, map_smul, level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [Submodule.mem_comap, map_smul, level]
    refine Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ?_)
    rw [fs336_tail_eq_map]
    exact Submodule.mem_map_of_mem hs

private theorem fs336_comap_le_F (hr : Module.Flat S R) (m k : ℕ) :
    (U.level m k).comap U.fs336_realize ≤
      ((hA ^ m) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.fs336_symbolTail k) ⊔
        U.fs336_relations := by
  intro v hv
  rw [Submodule.mem_comap, level] at hv
  obtain ⟨x, hx, t, ht, hxt⟩ := Submodule.mem_sup.mp hv
  obtain ⟨d', _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨t', ht', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
  rw [fs336_tail_eq_map] at ht'
  obtain ⟨s, hs, rfl⟩ := ht'
  obtain ⟨a, rfl⟩ := U.fs336_realize_surjective d'
  have h0 : U.fs336_realize (v - ((hA ^ m) • a + algebraMap S A (d k) • s)) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, hxt, sub_self]
  obtain ⟨y, hy, r, hr', hyr⟩ := Submodule.mem_sup.mp (U.fs336_ker_realize_le_pow hr m _ h0)
  rw [show v = ((hA ^ m) • a + algebraMap S A (d k) • s) + (y + r) by rw [hyr]; abel]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hs))))
    (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hy))
      (Submodule.mem_sup_right hr'))

private theorem fs336_relations_le_comap (m k : ℕ) : U.fs336_relations ≤ (U.level m k).comap U.fs336_realize :=
  fun r hr ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (fs336_realize_ker_relations U hr)]
    exact Submodule.zero_mem _

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. The cofinality identification at fixed positive h-precision
takes a free symbol to its mixed power at every q-factorial level. -/
private theorem fs336_layer_equiv (_hr : Module.Flat S R) (m : ℕ+) :
    let T := System.sections (fun n ↦ U.level m (n+1))
      (fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle))
    ∃ e : U.fs336_layer m ≃ₗ[A] T, ∀ v : V, ∀ x : U.fs336_layer m,
      (∀ n, x.val n = (U.fs336_weightedLevel m (n+1) (n+1)).mkQ v) →
      ∀ n, (e x).val n = (U.level m (n+1)).mkQ (U.fs336_realize v) := by
  intro T
  obtain ⟨hc1, hc2⟩ := U.fs336_weighted_cofinal m
  choose kf hFG using hc1
  choose ℓf Nf hGF using hc2
  have hT : Antitone fun n ↦ U.level m (n+1) :=
    fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle)
  have hK₂ : Antitone fun n ↦ (U.level m (n+1)).comap U.fs336_realize :=
    fun _ _ hle ↦ Submodule.comap_mono (hT hle)
  let u : ℕ → ℕ := fun n ↦ max (ℓf ⟨n+1, n.succ_pos⟩ : ℕ) (Nf ⟨n+1, n.succ_pos⟩)
  have hu (n : ℕ) : U.fs336_weightedLevel m (u n + 1) (u n + 1) ≤
      (U.level m (n+1)).comap U.fs336_realize := by
    refine sup_le ((U.fs336_weightedG_anti m (Nat.le_succ_of_le (le_max_left _ _))
      (Nat.le_succ_of_le (le_max_right _ _))).trans ((hGF ⟨n+1, n.succ_pos⟩).trans
        (U.fs336_F_le_comap m (n+1)))) (U.fs336_relations_le_comap m (n+1))
  let v : ℕ → ℕ := fun n ↦ (kf ⟨n+1, n.succ_pos⟩ ⟨n+1, n.succ_pos⟩ : ℕ)
  have hv (n : ℕ) : (U.level m (v n + 1)).comap U.fs336_realize ≤
      U.fs336_weightedLevel m (n+1) (n+1) :=
    (Submodule.comap_mono (U.level_anti le_rfl (Nat.le_succ _))).trans
      ((U.fs336_comap_le_F _hr m (v n)).trans (sup_le_sup_right (hFG _ _) _))
  let e₁ := fs336_secCofinal (U.fs336_weightedLevel_anti m) hK₂ u v hu hv
  let e₂ := LinearEquiv.ofBijective (fs336_secMap hK₂ hT U.fs336_realize id (fun _ ↦ le_rfl))
    (fs336_secComap_bijective hT U.fs336_realize U.fs336_realize_surjective hK₂)
  refine ⟨e₁.trans e₂, fun w x hx n ↦ ?_⟩
  have h1 : ((e₁.trans e₂) x).val n =
      (fs336_secMap hK₂ hT U.fs336_realize id (fun _ ↦ le_rfl) (e₁ x)).val n := rfl
  have h2 : (e₁ x).val n = (fs336_secMap (U.fs336_weightedLevel_anti m) hK₂ LinearMap.id u hu x).val n := rfl
  have h3 : (e₁ x).val n = ((U.level m (n+1)).comap U.fs336_realize).mkQ w := by
    refine h2.trans ((fs336_secMap_val (U.fs336_weightedLevel_anti m) hK₂ LinearMap.id u hu x n).trans ?_)
    rw [hx]
    rfl
  refine h1.trans ?_
  rw [fs336_secMap_val]
  exact congrArg ((((U.level m (n+1)).comap U.fs336_realize)).mapQ (U.level m (n+1)) U.fs336_realize le_rfl) h3

/-! ### Strictness for the total degree filtration and cancellation of h -/

section
open Masullo.Koszul

section Degree
variable {k : Type*} [CommRing k] {e : ℕ}

private def fs336_deg (ν : Fin e → ℕ) := ∑ i, ν i

private theorem fs336_tau_vanish (i : Fin e) (j : ℕ)
    (y : (Fin e → ℕ) →₀ k) (hy : ∀ ν, y ν ≠ 0 → j ≤ fs336_deg ν) (μ : Fin e → ℕ)
    (hμ : fs336_deg μ ≤ j) : tau i y μ = 0 := by
  rw [tau, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ite_eq_right, mul_zero]
  rintro rfl
  have h1 := hy ν (Finsupp.mem_support_iff.mp hν)
  rw [fs336_deg] at h1 hμ
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase] at hμ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
  omega

private theorem fs336_local_cycle (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (j : ℕ) (y : Fin e → ((Fin e → ℕ) →₀ k)) (hy : ∀ i ν, y i ν ≠ 0 → j ≤ fs336_deg ν)
    (hcyc : ∀ μ, fs336_deg μ = j → (∑ i, bbar f i (y i)) μ = 0)
    (μ : Fin e → ℕ) : ∃ c : Fin e → Fin e → k,
      (fs336_deg μ = j → ∀ i, y i μ = ∑ l, f l * alt c i l) ∧ ((∀ i, y i μ = 0) → c = 0) := by
  by_cases hz : ∀ i, y i μ = 0
  · refine ⟨0, fun _ i ↦ ?_, fun _ ↦ rfl⟩
    rw [hz i]
    simp only [alt_zero, mul_zero, Finset.sum_const_zero]
  by_cases hd : fs336_deg μ = j
  · have hsum : ∑ i, f i * y i μ = 0 := by
      have h0 := hcyc μ hd
      simp only [Finset.sum_apply', bbar_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.smul_apply, smul_eq_mul,
        fs336_tau_vanish _ j _ (hy _) μ hd.le, sub_zero] at h0
      exact h0
    obtain ⟨c, hc⟩ := hf _ hsum
    exact ⟨c, fun _ ↦ hc, fun h ↦ absurd h hz⟩
  · exact ⟨0, fun h ↦ absurd h hd, fun _ ↦ rfl⟩

/-- Remove the lowest homogeneous component of a relation by a Koszul boundary.
This is the total-degree variant of the digit filtration argument in KoszulOne. -/
private theorem fs336_degree_step (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (j : ℕ) (y : Fin e → ((Fin e → ℕ) →₀ k)) (hy : ∀ i ν, y i ν ≠ 0 → j ≤ fs336_deg ν)
    (hcyc : ∀ μ, fs336_deg μ = j → (∑ i, bbar f i (y i)) μ = 0) :
    ∃ C : Fin e → Fin e → ((Fin e → ℕ) →₀ k),
      (∀ i ν, (y i - ∑ l, bbar f l (alt C i l)) ν ≠ 0 → j + 1 ≤ fs336_deg ν) := by
  choose c hc hc0 using fs336_local_cycle f hf j y hy hcyc
  let supp : Finset (Fin e → ℕ) := Finset.univ.biUnion fun i ↦ (y i).support
  let g : Fin e → Fin e → (Fin e → ℕ) → k := fun a b μ ↦ if fs336_deg μ = j then c μ a b else 0
  have hgS (a b : Fin e) (μ : Fin e → ℕ) (hμ : g a b μ ≠ 0) : μ ∈ supp := by
    by_contra hS
    apply hμ
    have hz : ∀ i, y i μ = 0 := fun i ↦ by
      by_contra hne
      exact hS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
    simp only [g, hc0 μ hz, Pi.zero_apply, ite_self]
  let C : Fin e → Fin e → ((Fin e → ℕ) →₀ k) := fun a b ↦ Finsupp.onFinset supp (g a b) (hgS a b)
  have hCapp (i l : Fin e) (μ : Fin e → ℕ) :
      alt C i l μ = if fs336_deg μ = j then alt (c μ) i l else 0 := by
    have := alt_map (Finsupp.applyAddHom μ) C i l
    simp only [Finsupp.applyAddHom_apply] at this
    rw [this]
    simp only [C, Finsupp.onFinset_apply, g]
    split_ifs
    · rfl
    · exact alt_zero i l
  have hCsupp (i l : Fin e) (ν : Fin e → ℕ) (hν : alt C i l ν ≠ 0) : j ≤ fs336_deg ν := by
    rw [hCapp] at hν
    split_ifs at hν with h
    · exact h.ge
    · exact absurd rfl hν
  refine ⟨C, fun i ν hν ↦ ?_⟩
  by_contra hlt
  apply hν
  have hle : fs336_deg ν ≤ j := by omega
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finset.sum_apply', bbar_apply, Finsupp.smul_apply,
    smul_eq_mul, fs336_tau_vanish _ j _ (hCsupp i _) ν hle, sub_zero, hCapp]
  rcases hle.lt_or_eq with hlt' | heq
  · have hy0 : y i ν = 0 := by
      by_contra hne
      exact absurd (hy i ν hne) (by omega)
    simp only [hlt'.ne, ite_false, mul_zero, Finset.sum_const_zero, hy0, sub_zero]
  · simp only [heq, ite_true]
    rw [← hc ν heq i, sub_self]

private theorem fs336_strict_degree (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (x : (Fin e → ℕ) →₀ k) (N : ℕ) (hx : ∀ ν, fs336_deg ν < N → x ν = 0)
    (hmem : ∃ y : Fin e → ((Fin e → ℕ) →₀ k), x = ∑ i, bbar f i (y i)) :
    ∃ y : Fin e → ((Fin e → ℕ) →₀ k), x = ∑ i, bbar f i (y i) ∧ ∀ i ν, y i ν ≠ 0 → N ≤ fs336_deg ν := by
  induction N with
  | zero =>
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy, fun _ _ _ ↦ Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨y, hy, hs⟩ := ih fun ν hν ↦ hx ν (by omega)
    obtain ⟨C, hC⟩ := fs336_degree_step f hf N y hs
      (fun μ hμ ↦ by rw [← hy]; exact hx μ (by omega))
    refine ⟨fun i ↦ y i - ∑ l, bbar f l (alt C i l), ?_, hC⟩
    have hz := sum_sum_alt (fun i ↦ (bbar f i).toAddMonoidHom)
      (fun i l v ↦ bbar_comm f i l v) C
    simp only [LinearMap.toAddMonoidHom_coe] at hz
    simp only [map_sub, Finset.sum_sub_distrib, hz, sub_zero, hy]

end Degree

/-- A symbol in the tail which is a relation modulo h already has a presentation
modulo h by relations on that tail. -/
private theorem fs336_strict_tail (hr : Module.Flat S R) {N : ℕ} (g : V)
    (hg : g ∈ U.fs336_symbolTail N) (hm : g ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) :
    ∃ b : V, ∃ u : Fin U.arity → V, (∀ i, u i ∈ U.fs336_symbolTail N) ∧
      g - ∑ i, U.fs336_relation i (u i) = hA • b := by
  let I := hIdeal A
  have hI : hA ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hI0 : I = Ideal.span {hA, ((0 : ℕ) : A)} := by rw [Nat.cast_zero, Ideal.span_pair_zero]; rfl
  let f := fun i ↦ Ideal.Quotient.mk I (U.equation i)
  have hsum : ∃ y : Fin U.arity → ((Fin U.arity → ℕ) →₀ A ⧸ I),
      U.fs336_red I g = ∑ i, bbar f i (y i) := by
    obtain ⟨x, hx, r, hr', rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨u, rfl⟩ := (U.fs336_mem_relations_iff r).mp hr'
    refine ⟨fun i ↦ U.fs336_red I (u i), ?_⟩
    simp only [map_add, fs336_red_smul, Ideal.Quotient.eq_zero_iff_mem.mpr hI, zero_smul, zero_add,
      map_sum, U.fs336_reduce_relation I hI, f]
  have hz (ν : Fin U.arity → ℕ) (hν : fs336_deg ν < N) : U.fs336_red I g ν = 0 := by
    rw [fs336_red_apply, (Finsupp.mem_supported' A g).mp hg ν (not_le.mpr hν), map_zero]
  obtain ⟨y, hy, hs⟩ := fs336_strict_degree f (U.fs336_reduced_h1 hr 0 I hI0) (U.fs336_red I g) N hz hsum
  choose u hu hu0 using fun i ↦ U.fs336_red_lift I (y i)
  have hd : U.fs336_red I (g - ∑ i, U.fs336_relation i (u i)) = 0 := by
    simp only [map_sub, map_sum, U.fs336_reduce_relation I hI, hu, hy, f, sub_self]
  obtain ⟨b, c, hbc⟩ := U.fs336_decomp_pair (a := hA) (b := 0) (g - ∑ i, U.fs336_relation i (u i))
    (fun μ ↦ by
      rw [Ideal.span_pair_zero, ← Ideal.Quotient.eq_zero_iff_mem]
      change U.fs336_red I _ μ = 0
      rw [hd, Finsupp.zero_apply])
  rw [zero_smul, add_zero] at hbc
  exact ⟨b, u, fun i ↦ (Finsupp.mem_supported' A _).mpr fun ν hn ↦
    hu0 i ν (not_ne_iff.mp (mt (hs i ν) hn)), hbc⟩

end

section

private theorem fs336_split_fin_sup {α : Type*} [CompleteLattice α] {m : ℕ} (f : Fin (m+1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin m, f i.succ := by
  apply le_antisymm
  · refine iSup_le fun i ↦ Fin.cases le_sup_left (fun j ↦ ?_) i
    exact le_sup_of_le_right (le_iSup (fun i : Fin m ↦ f i.succ) j)
  · exact sup_le (le_iSup _ 0) (iSup_le fun i ↦ le_iSup _ i.succ)

private theorem fs336_weighted_succ (m N : ℕ) :
    U.fs336_weighted (m+1) (N+1) = U.fs336_symbolTail (N+1) ⊔ hA • U.fs336_weighted m N := by
  rw [fs336_weighted, fs336_weighted, fs336_split_fin_sup, Submodule.smul_sup', Submodule.smul_iSup']
  simp only [Fin.val_zero, pow_zero, one_smul, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
    pow_succ', mul_smul]
  exact sup_left_comm _ _ _

private theorem fs336_tail_le_weighted {m N : ℕ} (hm : 0 < m) :
    U.fs336_symbolTail N ≤ U.fs336_weighted m N := by
  refine le_sup_of_le_right (le_iSup_of_le (⟨0, hm⟩ : Fin m) ?_)
  simp only [pow_zero, one_smul, tsub_zero, le_refl]

private theorem fs336_weighted_cancel (m N : ℕ) (v : V) (hv : hA • v ∈ U.fs336_weighted (m+1) (N+1)) :
    v ∈ U.fs336_weighted m N := by
  rw [fs336_weighted_succ] at hv
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hv
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  have hdiff : hA • (v - z) ∈ U.fs336_symbolTail (N+1) := by
    rw [smul_sub, ← hxy, add_sub_cancel_right]
    exact hx
  have ht : v - z ∈ U.fs336_symbolTail N := by
    refine (Finsupp.mem_supported' A _).mpr fun ν hν ↦ ?_
    let : Module.Flat S A := U.flat
    apply (fs336_flat_h_regular A).left
    have h0 := (Finsupp.mem_supported' A _).mp hdiff ν (fun h ↦ hν (Nat.le_of_succ_le h))
    rw [Finsupp.smul_apply, smul_eq_mul] at h0
    exact h0.trans (mul_zero _).symm
  cases m with
  | zero => simp only [fs336_weighted, pow_zero, one_smul, top_sup_eq, Submodule.mem_top]
  | succ m =>
    exact (sub_add_cancel v z) ▸ (U.fs336_weighted (m+1) N).add_mem
      (U.fs336_tail_le_weighted (Nat.succ_pos _) ht) hz

private theorem fs336_pow_rel_iff (hr : Module.Flat S R) (m : ℕ+) (v : V) :
    v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.fs336_relations ↔
      U.fs336_realize v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A D) := by
  obtain ⟨e, he⟩ := U.fs336_relations_mod hr m
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← e.map_eq_zero_iff, he,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem fs336_cancel_relation (hr : Module.Flat S R) (m : ℕ+) (v : V)
    (hv : hA • v ∈ U.fs336_relations) :
    v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
  have hpow := (U.fs336_pow_rel_iff hr (m+1) _).mp (Submodule.mem_sup_right hv)
  obtain ⟨x, _, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hpow
  rw [PNat.add_coe, PNat.val_ofNat, pow_succ', mul_smul, map_smul] at hx
  exact (U.fs336_pow_rel_iff hr m _).mpr ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨x, Submodule.mem_top, U.fs336_regular_span hx⟩)

private theorem fs336_level_succ (m ℓ N : ℕ) :
    U.fs336_weightedLevel (m+1) ℓ (N+1) = hA • U.fs336_weightedLevel m ℓ N ⊔
      (ℓ.factorial : A) • U.fs336_symbolTail (N+1) ⊔ U.fs336_relations := by
  rw [fs336_weightedLevel, fs336_weightedLevel, fs336_weighted_succ, pow_succ', mul_smul,
    Submodule.smul_sup', Submodule.smul_sup', Submodule.smul_sup', smul_comm (ℓ.factorial : A) hA]
  rw [sup_assoc (_ ⊔ _), sup_assoc _ (hA • U.fs336_relations),
    sup_eq_right.mpr (le_sup_of_le_right (U.fs336_relations.smul_le_self_of_tower hA))]
  ac_rfl

/-- The unshifted tail contributes, after division by h, a weighted tail one step lower. -/
private theorem fs336_cancel_tail (hr : Module.Flat S R) (m : ℕ+) (ℓ N : ℕ) (v g : V)
    (hg : g ∈ U.fs336_symbolTail (N+1))
    (hv : hA • v - (ℓ.factorial : A) • g ∈ U.fs336_relations) :
    v ∈ U.fs336_weightedLevel m ℓ N := by
  have hscale : (ℓ.factorial : A) • g ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
    have h1 : hA • v ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations :=
      Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    simpa only [sub_sub_cancel] using sub_mem h1 (Submodule.mem_sup_right hv)
  have hm : g ∈ hA • (⊤ : Submodule A V) ⊔ U.fs336_relations := by
    rcases eq_or_lt_of_le (show 1 ≤ ℓ.factorial from Nat.factorial_pos ℓ) with h1 | hlt
    · rwa [← h1, Nat.cast_one, one_smul] at hscale
    · exact U.fs336_cancel_nat_mod_h hr hlt hscale
  obtain ⟨b, u, hu, he⟩ := U.fs336_strict_tail hr g hg hm
  have hb : b ∈ U.fs336_weighted m N := by
    apply U.fs336_weighted_cancel
    rw [← he]
    have hin := U.fs336_tail_le_weighted (N := N+1) (Nat.succ_pos (m : ℕ))
    refine sub_mem (hin hg) (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact U.fs336_relation_preserves_weight (m+1) _ i (Submodule.mem_map_of_mem (hin (hu i)))
  have hrel : hA • (v - (ℓ.factorial : A) • b) ∈ U.fs336_relations := by
    rw [smul_sub, smul_comm hA, ← he, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hv (U.fs336_relations.smul_mem _ ((U.fs336_mem_relations_iff _).mpr ⟨u, rfl⟩))
  have hle : hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.fs336_relations ≤ U.fs336_weightedLevel m ℓ N :=
    sup_le_sup_right le_sup_left _
  have hsub := hle (U.fs336_cancel_relation hr m _ hrel)
  exact (sub_add_cancel v ((ℓ.factorial : A) • b)) ▸ add_mem hsub
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hb)))

/-- Left exactness on the cokernels in (3.3.12), including the degree shift. -/
private theorem fs336_level_cancel (hr : Module.Flat S R) (m : ℕ+) (ℓ N : ℕ) (v : V)
    (hv : hA • v ∈ U.fs336_weightedLevel ((m : ℕ)+1) ℓ (N+1)) :
    v ∈ U.fs336_weightedLevel m ℓ N := by
  rw [fs336_level_succ] at hv
  obtain ⟨x, hx, r, hr', hxr⟩ := Submodule.mem_sup.mp hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hsub := U.fs336_cancel_tail hr m ℓ N (v - u) g hg (by
    rw [smul_sub, ← hxr, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    exact hr')
  exact (sub_add_cancel v u) ▸ add_mem hsub hu

private theorem fs336_realize_level_iff (hr : Module.Flat S R) (m : ℕ+) (k : ℕ) (v : V) :
    U.fs336_realize v ∈ U.level m k ↔
      v ∈ (hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.fs336_symbolTail k) ⊔
        U.fs336_relations := by
  rw [level, fs336_tail_eq_map, sup_right_comm]
  constructor
  · intro hmem
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨t, ht, rfl⟩ := hz
    refine Submodule.mem_sup.mpr ⟨v - algebraMap S A (d k) • t,
      (U.fs336_pow_rel_iff hr m _).mpr ?_, _, Submodule.smul_mem_pointwise_smul _ _ _ ht,
      sub_add_cancel _ _⟩
    rw [map_sub, map_smul, ← he, add_sub_cancel_right]
    exact hx
  · intro hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [map_add, map_smul]
    exact add_mem (Submodule.mem_sup_left ((U.fs336_pow_rel_iff hr m x).mp hx))
      (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.mem_map_of_mem hz)))

/-- The two cofinality inclusions transfer shifted cancellation to the q-factorial
diagonal. Neither diagonal precision by itself is assumed h-regular. -/
private theorem fs336_diagonal_cancel (hr : Module.Flat S R) (n : ℕ) :
    ∃ k : ℕ, ∀ x : D, hA • x ∈ U.level (k+1) (k+1) → x ∈ U.level (n+1) (n+1) := by
  let m : ℕ+ := ⟨n+1, n.succ_pos⟩
  obtain ⟨ℓ, N, hout⟩ := (U.fs336_weighted_cofinal m).2 m
  obtain ⟨k, hin⟩ := (U.fs336_weighted_cofinal (m+1)).1 ℓ (N+1)
  refine ⟨(k : ℕ) + (m : ℕ), fun x hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := U.fs336_realize_surjective x
  have hle := U.level_anti (a := ((m+1 : ℕ+) : ℕ)) (a' := (k : ℕ) + m + 1)
    (b := k) (b' := (k : ℕ) + m + 1) (by rw [PNat.add_coe, PNat.val_ofNat]; omega) (by omega)
  rw [← map_smul] at hx
  apply (U.fs336_realize_level_iff hr m m v).mpr
  apply sup_le_sup_right hout U.fs336_relations
  exact U.fs336_level_cancel hr m ℓ N v
    ((sup_le_sup_right hin U.fs336_relations) ((U.fs336_realize_level_iff hr (m+1) k _).mp (hle hx)))

private theorem fs336_diagonal_cancel_pow (hr : Module.Flat S R) (m n : ℕ) :
    ∃ k : ℕ, ∀ x : D, hA ^ m • x ∈ U.level (k+1) (k+1) → x ∈ U.level (n+1) (n+1) := by
  induction m with
  | zero => exact ⟨n, fun x hx ↦ by rwa [pow_zero, one_smul] at hx⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := U.fs336_diagonal_cancel hr j
    exact ⟨k, fun x hx ↦ hj x (hk _ (by rwa [← mul_smul, ← pow_succ']))⟩

end

/-! Passage to the limit for a scalar map with a shift in the precision.
The source filtration is J, the middle filtration is K, and T describes the
quotient by the scalar. We allow a cofinal change of indices for the projection. -/
section Sections

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

variable {J K T : ℕ → Submodule A M} {hJ : Antitone J} {hK : Antitone K} {hT : Antitone T}

private theorem fs336_section_mk_of_le (x : System.sections K hK) {v : M} {n k : ℕ} (hle : n ≤ k)
    (hv : x.val k = (K k).mkQ v) : x.val n = (K n).mkQ v := by
  rw [← fs336_sec_factor_of_le x hle, hv, Submodule.factor_mk]

/-- Lift a compatible family through the projection by correcting its representatives
by successive multiples of the scalar. -/
private theorem fs336_projection_surj (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (p : System.sections K hK →ₗ[A] System.sections T hT)
    (hp : ∀ x n v, x.val (u n) = (K (u n)).mkQ v → (p x).val n = (T n).mkQ v) :
    Function.Surjective p := by
  intro y
  choose v hv using fun n ↦ (T n).mkQ_surjective (y.val n)
  have hstep (n : ℕ) : v (n+1) - v n ∈ K n ⊔ a • (⊤ : Submodule A M) := by
    apply ht n
    exact (Submodule.Quotient.eq _).mp
      ((fs336_section_mk_of_le y (Nat.le_succ n) (hv _).symm).symm.trans (hv n).symm)
  choose w hw z hz he using fun n ↦ Submodule.mem_sup.mp (hstep n)
  let d := fun n ↦ v n - ∑ j ∈ Finset.range n, z j
  have hd (n : ℕ) : d (n+1) - d n ∈ K n := by
    have hdiff : d (n+1) - d n = w n := by
      dsimp only [d]
      rw [Finset.sum_range_succ, show v (n+1) = w n + z n + v n from
        (sub_eq_iff_eq_add.mp (he n).symm)]
      abel
    exact hdiff.symm ▸ hw n
  let x : System.sections K hK := ⟨fun n ↦ (K n).mkQ (d n), fun n ↦
    (Submodule.Quotient.eq _).mpr (hd n)⟩
  refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
  rw [hp x n (d (u n)) rfl, fs336_section_mk_of_le y (hu n) (hv _).symm]
  apply (Submodule.Quotient.eq _).mpr
  dsimp only [d]
  rw [sub_right_comm, sub_self, zero_sub]
  exact neg_mem (hs n (Submodule.sum_mem _ fun j _ ↦ hz j))

/-- If all coordinates are divisible by a, cancellation with a precision shift
makes the quotients compatible in the source filtration. -/
private theorem fs336_section_divide (a : A)
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (x : System.sections K hK) (hx : ∀ n, ∃ v, x.val n = (K n).mkQ (a • v)) :
    ∃ y : System.sections J hJ, ∀ n, ∃ v, y.val n = (J n).mkQ v ∧
      x.val n = (K n).mkQ (a • v) := by
  choose v hv using hx
  choose k hk using hc
  let t := fun n ↦ max n (k n)
  have he (n b : ℕ) (hb : k n ≤ b) : (J n).mkQ (v b) = (J n).mkQ (v (k n)) := by
    apply (Submodule.Quotient.eq _).mpr
    apply hk n
    rw [smul_sub]
    exact (Submodule.Quotient.eq _).mp
      ((fs336_section_mk_of_le x hb (hv b)).symm.trans (hv _))
  have hy : (fun n ↦ (J n).mkQ (v (t n))) ∈ System.sections J hJ := by
    intro n
    rw [Submodule.factor_mk]
    let b := max (t n) (t (n+1))
    have hb : (J (n+1)).mkQ (v b) = (J (n+1)).mkQ (v (t (n+1))) :=
      (he (n+1) b ((le_max_right _ _).trans (le_max_right _ _))).trans
        (he _ _ (le_max_right _ _)).symm
    have hb' := congrArg (Submodule.factor (hJ (Nat.le_succ n))) hb
    rw [Submodule.factor_mk, Submodule.factor_mk] at hb'
    exact hb'.symm.trans ((he n b ((le_max_right _ _).trans (le_max_left _ _))).trans
      (he _ _ (le_max_right _ _)).symm)
  exact ⟨⟨_, hy⟩, fun n ↦ ⟨v (t n), rfl, fs336_section_mk_of_le x (le_max_left _ _) (hv _)⟩⟩

private theorem fs336_scale_injective (a : A) (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (i : System.sections J hJ →ₗ[A] System.sections K hK)
    (hi : ∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v)) :
    Function.Injective i := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨k, hk⟩ := hc n
  obtain ⟨v, hv⟩ := (J (max n k)).mkQ_surjective (x.val (max n k))
  have hzero := hi x k v (fs336_section_mk_of_le x (le_max_right _ _) hv.symm)
  rw [hx] at hzero
  rw [fs336_section_mk_of_le x (le_max_left _ _) hv.symm]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (hk v ((Submodule.Quotient.mk_eq_zero _).mp hzero.symm))

private theorem fs336_scale_exact (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (i : System.sections J hJ →ₗ[A] System.sections K hK)
    (hi : ∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v))
    (p : System.sections K hK →ₗ[A] System.sections T hT)
    (hp : ∀ x n v, x.val (u n) = (K (u n)).mkQ v → (p x).val n = (T n).mkQ v) :
    Function.Exact i p := by
  intro x
  constructor
  · intro hx
    have hd (n : ℕ) : ∃ v, x.val n = (K n).mkQ (a • v) := by
      obtain ⟨w, hw⟩ := (K (u n)).mkQ_surjective (x.val (u n))
      have hz := hp x n w hw.symm
      rw [hx] at hz
      obtain ⟨s, hs', t, ht', he⟩ :=
        Submodule.mem_sup.mp (ht n ((Submodule.Quotient.mk_eq_zero _).mp hz.symm))
      obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht'
      refine ⟨v, (fs336_section_mk_of_le x (hu n) hw.symm).trans ((Submodule.Quotient.eq _).mpr ?_)⟩
      rw [← he, add_sub_cancel_right]
      exact hs'
    obtain ⟨y, hy⟩ := fs336_section_divide (hJ := hJ) a hc x hd
    refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
    obtain ⟨v, hv, hw⟩ := hy n
    exact (hi y n v hv).trans hw.symm
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := (J (u n)).mkQ_surjective (y.val (u n))
    rw [hp (i y) n _ (hi y _ v hv.symm)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (hs n (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

/-- A scalar exact sequence of towers. Cancellation may require going to a
finer level, and the projection may read a component farther along the diagonal. -/
private theorem fs336_sections_exact (hJ : Antitone J) (hK : Antitone K) (hT : Antitone T)
    (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n) (hKT : ∀ n, K (u n) ≤ T n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (hm : ∀ n, ∀ v ∈ J n, a • v ∈ K n)
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n) :
    ∃ (i : System.sections J hJ →ₗ[A] System.sections K hK)
      (p : System.sections K hK →ₗ[A] System.sections T hT),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
      (∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v)) ∧
      (∀ x n, (p x).val n = Submodule.factor (hKT n) (x.val (u n))) := by
  let f : M →ₗ[A] M := a • LinearMap.id
  have hmap : ∀ n, J n ≤ (K n).comap f := fun n v hv ↦ hm n v hv
  let i := fs336_secMap hJ hK f id hmap
  let p := fs336_secMap hK hT LinearMap.id u hKT
  have hi (x : System.sections J hJ) (n : ℕ) (v : M) (hv : x.val n = (J n).mkQ v) :
      (i x).val n = (K n).mkQ (a • v) := by
    change (J n).mapQ (K n) f (hmap n) (x.val n) = _
    rw [hv]
    rfl
  have hp (x : System.sections K hK) (n : ℕ) (v : M) (hv : x.val (u n) = (K (u n)).mkQ v) :
      (p x).val n = (T n).mkQ v := by
    change Submodule.factor (hKT n) (x.val (u n)) = _
    rw [hv, Submodule.factor_mk]
  exact ⟨i, p, fs336_scale_injective a hc i hi, fs336_scale_exact a u hu hs ht hc i hi p hp,
    fs336_projection_surj a u hu hs ht p hp, hi, fun _ _ ↦ rfl⟩

end Sections

/-- Paper: Complete Lemma A.3.3.7, p. 472. Exact sequence for the diagonal and the fixed
h-precision tower, before transporting along the cofinality equivalence. -/
private theorem fs336_exact_diagonal_sections (hr : Module.Flat S R) (m : ℕ+) :
    let T := System.sections (fun n ↦ U.level m (n+1))
      (fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle))
    IsSMulRegular U.completedModule (hA ^ (m : ℕ)) ∧
      ∃ π : U.completedModule →ₗ[A] T, Function.Surjective π ∧
        LinearMap.ker π = hA ^ (m : ℕ) • (⊤ : Submodule A U.completedModule) ∧
        ∀ (x : D) n, (π (U.toCompleted x)).val n = (U.level m (n+1)).mkQ x := by
  intro T
  let K := fun n ↦ U.level (n+1) (n+1)
  let L := fun n ↦ U.level m (n+1)
  have hK : Antitone K := fun _ _ hle ↦
    U.level_anti (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
  have hL : Antitone L := fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle)
  let a := hA ^ (m : ℕ)
  let u := fun n ↦ n + (m : ℕ)
  have hKL (n) : K (u n) ≤ L n := U.level_anti (by dsimp [u]; omega) (by dsimp [u]; omega)
  have hL' (n) : L n ≤ K n ⊔ a • (⊤ : Submodule A D) :=
    sup_le le_sup_right (le_sup_of_le_left le_sup_right)
  obtain ⟨i, p, hinj, hex, hsurj, hi, hp⟩ :=
    fs336_sections_exact hK hK hL a u (fun n ↦ Nat.le_add_right n _) hKL (fun n ↦ le_sup_left)
      hL' (fun n v hv ↦ (K n).smul_mem _ hv) (U.fs336_diagonal_cancel_pow hr m)
  have hi' (x : U.completedModule) : i x = a • x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := (K n).mkQ_surjective (x.val n)
    exact (hi x n v hv.symm).trans ((map_smul (K n).mkQ a v).trans (congrArg (a • ·) hv))
  refine ⟨fun x y hxy ↦ hinj ((hi' x).trans (hxy.trans (hi' y).symm)), p, hsurj, ?_, ?_⟩
  · change LinearMap.ker p = a • (⊤ : Submodule A (System.sections K hK))
    refine (LinearMap.exact_iff.mp hex).trans ?_
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, (hi' y).symm.trans hy⟩,
      fun ⟨y, _, hy⟩ ↦ ⟨y, (hi' y).trans hy⟩⟩
  · intro x n
    exact hp (U.toCompleted x) n

/-! ### Completion and specialization -/

local notation "M" => U.completedModule

/-- Paper: Complete Lemma A.3.3.7, p. 472. Projection to the hᵐ-layer on compatible residues.
Its values on free symbols characterize the continuous projection together with the
finite-level formulas in the cofinality comparison. -/
private theorem fs336_exists_layerProjection (_hr : Module.Flat S R) (m : ℕ+) :
    ∃ π : M →ₗ[A] U.fs336_layer m, Function.Surjective π ∧
      LinearMap.ker π = hA ^ (m : ℕ) • (⊤ : Submodule A M) ∧
      ∀ (v : V) n, (π (U.toCompleted (U.fs336_realize v))).val n =
        (U.fs336_weightedLevel m (n+1) (n+1)).mkQ v := by
  obtain ⟨_, π, hsurj, hker, hπ⟩ := U.fs336_exact_diagonal_sections _hr m
  obtain ⟨e, he⟩ := U.fs336_layer_equiv _hr m
  refine ⟨e.symm.toLinearMap.comp π, e.symm.surjective.comp hsurj, ?_, ?_⟩
  · rw [← hker]
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm.map_eq_zero_iff, LinearMap.mem_ker]
  · intro v n
    let y : U.fs336_layer m := ⟨fun k ↦ (U.fs336_weightedLevel m (k+1) (k+1)).mkQ v, fun _ ↦ rfl⟩
    have hy : π (U.toCompleted (U.fs336_realize v)) = e y := by
      exact Subtype.ext (funext fun k ↦ (hπ _ k).trans (he v y (fun _ ↦ rfl) k).symm)
    rw [LinearMap.comp_apply, hy, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Paper: Complete Lemma A.3.3.7 and Proposition A.3.3.8, pp. 472–473. Multiplication by h on the
two-precision limit is injective. -/
private theorem fs336_completed_regular (_hr : Module.Flat S R) : IsSMulRegular M hA := by
  simpa only [PNat.val_ofNat, pow_one] using (U.fs336_exact_diagonal_sections _hr 1).1

section

private theorem fs336_val_smul_pow_eq_zero {k n : ℕ} (hk : n+1 ≤ k) (x : M)
    (hx : x ∈ hA ^ k • (⊤ : Submodule A M)) : x.val n = 0 := by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (y.val n)
  rw [Submodule.coe_smul, Pi.smul_apply, ← hd, ← LinearMap.map_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, level]
  exact Submodule.mem_sup_left (fs336_scalarSubmodule_le_of_dvd (pow_dvd_pow hA hk) _
    (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

private theorem fs336_eq_zero_of_forall (x : M)
    (hx : ∀ n, x ∈ hA ^ (n+1) • (⊤ : Submodule A M)) : x = 0 :=
  Subtype.ext (funext fun n ↦ fs336_val_smul_pow_eq_zero U le_rfl x (hx n))

private theorem fs336_val_sub (x y : M) (n : ℕ) : (x - y).val n = x.val n - y.val n := rfl

private theorem fs336_val_smul (a : A) (x : M) (n : ℕ) : (a • x).val n = a • x.val n := rfl

private theorem fs336_compat (x : M) (k : ℕ) :
    Submodule.factor (U.level_anti (Nat.succ_le_succ (Nat.le_succ k))
      (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k :=
  x.2 k

private theorem fs336_val_eq_of_sub_mem {k n : ℕ} (hk : n+1 ≤ k) (x y : M)
    (h : x - y ∈ hA ^ k • (⊤ : Submodule A M)) : x.val n = y.val n := by
  rw [← sub_eq_zero, ← fs336_val_sub]
  exact fs336_val_smul_pow_eq_zero U hk _ h

/-- Componentwise limit of an h-adically Cauchy sequence in the two-precision limit. -/
private theorem fs336_exists_limit (g : ℕ → M)
    (hg : ∀ m m', m ≤ m' → g m' - g m ∈ hA ^ (m+1) • (⊤ : Submodule A M)) :
    ∃ Y : M, ∀ k, Y.val k = (g k).val k := by
  refine ⟨⟨fun k ↦ (g k).val k, fun k ↦ ?_⟩, fun k ↦ rfl⟩
  have h1 := fs336_compat U (g (k+1)) k
  have h2 := fs336_val_eq_of_sub_mem U le_rfl _ _ (hg k (k+1) (Nat.le_succ k))
  exact h1.trans h2

private theorem fs336_tail_mem (hreg : IsSMulRegular M hA) (f : ℕ → M)
    (hf : ∀ {m n}, m ≤ n → f m - f n ∈ hA ^ m • (⊤ : Submodule A M))
    (L : M) (hL : ∀ k, L.val k = (f (k+1)).val k) (n : ℕ) :
    f n - L ∈ hA ^ n • (⊤ : Submodule A M) := by
  have hy (j : ℕ) : ∃ y : M, hA ^ n • y = f (n+j) - f n := by
    have := hf (Nat.le_add_right n j)
    rw [← neg_mem_iff, neg_sub] at this
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    exact ⟨y, hy⟩
  choose y hy using hy
  have hreg' := hreg.pow n
  have hcauchy (m m' : ℕ) (hmm' : m ≤ m') :
      y (m'+1) - y (m+1) ∈ hA ^ (m+1) • (⊤ : Submodule A M) := by
    have := hf (show n + (m+1) ≤ n + (m'+1) by omega)
    rw [← neg_mem_iff, neg_sub] at this
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    have heq : y (m'+1) - y (m+1) = hA ^ (m+1) • z := by
      apply hreg'
      change hA ^ n • (y (m'+1) - y (m+1)) = hA ^ n • (hA ^ (m+1) • z)
      rw [smul_sub, hy, hy, smul_smul, ← pow_add, hz]
      abel
    rw [heq]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  obtain ⟨Y, hY⟩ := fs336_exists_limit U (fun k ↦ y (k+1)) hcauchy
  have hLY : L - f n = hA ^ n • Y := by
    refine Subtype.ext (funext fun k ↦ ?_)
    rw [fs336_val_sub, fs336_val_smul, hY, ← fs336_val_smul, hy, fs336_val_sub, hL]
    congr 1
    refine fs336_val_eq_of_sub_mem U le_rfl _ _ ?_
    have := hf (show k+1 ≤ n + (k+1) by omega)
    exact this
  rw [← neg_mem_iff, neg_sub, hLY]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. The two-precision limit is h-adically complete. -/
private theorem fs336_completed_complete (_hr : Module.Flat S R) : IsAdicComplete (hIdeal A) M := by
  have hI (n : ℕ) : (hIdeal A ^ n • ⊤ : Submodule A M) = hA ^ n • (⊤ : Submodule A M) := by
    rw [hIdeal, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  have hH : IsHausdorff (hIdeal A) M := ⟨fun x hx ↦ fs336_eq_zero_of_forall U x fun n ↦ by
    have := (SModEq.sub_mem.1 (hx (n+1)))
    rwa [sub_zero, hI] at this⟩
  refine @IsAdicComplete.mk _ _ _ _ _ _ hH ⟨fun f hf ↦ ?_⟩
  · obtain ⟨L, hL⟩ := fs336_exists_limit U (fun k ↦ f (k+1)) fun m m' hmm' ↦ by
      have := SModEq.sub_mem.1 (hf (Nat.succ_le_succ hmm'))
      rw [hI, ← neg_mem_iff, neg_sub] at this
      exact this
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, hI]
    exact fs336_tail_mem U (fs336_completed_regular U _hr) f (fun hmn ↦ by
      have := SModEq.sub_mem.1 (hf hmn); rwa [hI] at this) L hL n

section

private theorem fs336_symbolTail_le_weighted_one (N : ℕ) : U.fs336_symbolTail N ≤ U.fs336_weighted 1 N := by
  rw [fs336_weighted]
  refine le_sup_of_le_right (le_iSup_of_le (⟨0, Nat.one_pos⟩ : Fin 1) ?_)
  rw [show ((⟨0, Nat.one_pos⟩ : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_smul, Nat.sub_zero]

/-- Modulo `hV + relations`, the precision-one weighted level is the factorial multiple of
the image of the degree tail. -/
private theorem fs336_mem_weightedLevel_one_iff {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (hN0 : N0 = hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) (e : (V ⧸ N0) ≃+ Eo) (J : ℕ → Ideal Eo)
    (hJ : ∀ k, (fun v ↦ e (N0.mkQ v)) '' (U.fs336_symbolTail k : Set V) = (J k : Set Eo))
    (ℓ N : ℕ) (v : V) :
    v ∈ U.fs336_weightedLevel 1 ℓ N ↔ e (N0.mkQ v) ∈ (ℓ.factorial : Eo) • J N := by
  have hsmul (t : V) : e (N0.mkQ ((ℓ.factorial : A) • t)) = (ℓ.factorial : Eo) * e (N0.mkQ t) := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul]
  constructor
  · intro hv
    rw [fs336_weightedLevel] at hv
    obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a, ha, w', hw', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw'
    rw [fs336_weighted, iSup_unique] at hw
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
    have ht' : t ∈ U.fs336_symbolTail N := by
      rwa [show ((default : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_smul, Nat.sub_zero] at ht
    have hq : N0.mkQ (a + (ℓ.factorial : A) • (b + t) + r) = N0.mkQ ((ℓ.factorial : A) • t) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have : a + (ℓ.factorial : A) • (b + t) + r - (ℓ.factorial : A) • t =
          (a + (ℓ.factorial : A) • b) + r := by rw [smul_add]; abel
      rw [this, hN0]
      refine add_mem (Submodule.mem_sup_left (add_mem ?_ ?_)) (Submodule.mem_sup_right hr)
      · rwa [pow_one] at ha
      · exact Submodule.smul_of_tower_mem _ _ (by rwa [pow_one] at hb)
    rw [hq, hsmul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (by rw [← SetLike.mem_coe, ← hJ]; exact ⟨t, ht', rfl⟩)
  · intro hv
    obtain ⟨y, hy, hyv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
    rw [← SetLike.mem_coe, ← hJ] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hq : N0.mkQ v = N0.mkQ ((ℓ.factorial : A) • t) :=
      e.injective (by rw [hsmul, ← hyv, smul_eq_mul])
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hN0] at hq
    obtain ⟨c, hc, r, hr, hcr⟩ := Submodule.mem_sup.1 hq
    have hv' : v = (c + (ℓ.factorial : A) • t) + r := by
      rw [add_right_comm, hcr]; abel
    rw [hv', fs336_weightedLevel]
    exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (by rwa [pow_one])))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _
        (fs336_symbolTail_le_weighted_one U N ht))))) (Submodule.mem_sup_right hr)

private theorem fs336_layerOne_lift {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (hN0 : N0 = hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) (e : (V ⧸ N0) ≃+ Eo) (J : ℕ → Ideal Eo)
    (hJ : ∀ k, (fun v ↦ e (N0.mkQ v)) '' (U.fs336_symbolTail k : Set V) = (J k : Set Eo))
    (G : System Eo) (hG : ∀ n, G.level n = (n.factorial : Eo) • J n) (y : G.limit) :
    ∃ w : ℕ → V, (fun n ↦ (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ (w n)) ∈ U.fs336_layer 1 ∧
      ∀ n, Ideal.Quotient.mk (G.level n) (e (N0.mkQ (w n))) = y.val n := by
  have hiff := fs336_mem_weightedLevel_one_iff U hN0 e J hJ
  choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (y.val (n+1))
  choose w hw using fun n ↦ Submodule.mkQ_surjective N0 (e.symm (a n))
  have hew (n : ℕ) : e (N0.mkQ (w n)) = a n := by rw [hw, e.apply_symm_apply]
  have hstep (n : ℕ) : Ideal.Quotient.mk (G.level (n+1)) (a n) =
      Ideal.Quotient.mk (G.level (n+1)) (a (n+1)) := by
    rw [ha n, ← G.compat y (Nat.le_succ (n+1)), ← ha (n+1), Ideal.Quotient.factor_mk]
  have hzmem : (fun n ↦ (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ (w n)) ∈ U.fs336_layer 1 := by
    intro n
    beta_reduce
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      hiff, map_sub, map_sub, hew, hew, ← hG]
    exact Ideal.Quotient.eq.1 (hstep n).symm
  refine ⟨w, hzmem, fun n ↦ ?_⟩
  rw [hew, ← G.compat y (Nat.le_succ n), ← ha n, Ideal.Quotient.factor_mk]

/-- Paper: Complete Lemma A.3.3.5, p. 471. The precision-one layer is the factorial limit of the
classical quotient: for the classical presentation `V ⧸ (h V + relations) ≃+ Eo` with the
degree tails `J k` and a system `G` whose levels are `n! • J n`, there is an additive bijection
`Φ` from the precision-one layer onto `G.limit`, computed on representatives by the classical
evaluation `e ∘ mkQ`. -/
private theorem fs336_layerOne_equiv {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (hN0 : N0 = hA • (⊤ : Submodule A V) ⊔ U.fs336_relations) (e : (V ⧸ N0) ≃+ Eo) (J : ℕ → Ideal Eo)
    (hJ : ∀ k, (fun v ↦ e (N0.mkQ v)) '' (U.fs336_symbolTail k : Set V) = (J k : Set Eo))
    (G : System Eo) (hG : ∀ n, G.level n = (n.factorial : Eo) • J n) :
    ∃ Φ : U.fs336_layer 1 →+ G.limit, Function.Bijective Φ ∧
      ∀ (z : U.fs336_layer 1) (v : ℕ → V),
        (∀ n, z.val n = (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ (v n)) →
        ∀ n, (Φ z).val n = Ideal.Quotient.mk (G.level n) (e (N0.mkQ (v n))) := by
  have hiff := fs336_mem_weightedLevel_one_iff U hN0 e J hJ
  have hC (n : ℕ) (v w : V)
      (h : (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ v = (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ w) :
      Ideal.Quotient.mk (G.level n) (e (N0.mkQ v)) =
        Ideal.Quotient.mk (G.level n) (e (N0.mkQ w)) := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
    rw [Ideal.Quotient.eq, ← map_sub e, ← map_sub N0.mkQ]
    exact G.anti (Nat.le_succ n) (by rw [hG]; exact (hiff _ _ _).1 h)
  choose lift hlift using fun n (c : V ⧸ U.fs336_weightedLevel 1 (n+1) (n+1)) ↦
    Submodule.mkQ_surjective _ c
  have hdesc (z : U.fs336_layer 1) (n : ℕ) :
      (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ (lift (n+1) (z.val (n+1))) = z.val n := by
    have h1 := hlift (n+1) (z.val (n+1))
    have h2 : Submodule.factor (U.fs336_weightedLevel_anti 1 (Nat.le_succ n)) (z.val (n+1)) = z.val n :=
      z.2 n
    generalize lift (n+1) (z.val (n+1)) = x at h1 ⊢
    rw [← h2, ← h1, Submodule.factor_mk]
  have hmem (z : U.fs336_layer 1) :
      (fun n ↦ Ideal.Quotient.mk (G.level n) (e (N0.mkQ (lift n (z.val n))))) ∈ G.limit := by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [System.step, Ideal.Quotient.factor_mk]
    exact hC n _ _ (by rw [hdesc, hlift])
  have hchar (z : U.fs336_layer 1) (v : ℕ → V)
      (hv : ∀ n, z.val n = (U.fs336_weightedLevel 1 (n+1) (n+1)).mkQ (v n)) (n : ℕ) :
      Ideal.Quotient.mk (G.level n) (e (N0.mkQ (lift n (z.val n)))) =
        Ideal.Quotient.mk (G.level n) (e (N0.mkQ (v n))) :=
    hC n _ _ (by rw [hlift, hv])
  let Φ : U.fs336_layer 1 →+ G.limit := AddMonoidHom.mk' (fun z ↦ ⟨_, hmem z⟩) fun z z' ↦
    Subtype.ext (funext fun n ↦ by
      have := hchar (z + z') (fun n ↦ lift n (z.val n) + lift n (z'.val n))
        (fun n ↦ by rw [map_add, hlift, hlift]; rfl) n
      refine this.trans ?_
      rw [map_add N0.mkQ, map_add e, map_add (Ideal.Quotient.mk _)]
      rfl)
  refine ⟨Φ, ⟨(injective_iff_map_eq_zero Φ).2 fun z hz ↦ ?_, fun y ↦ ?_⟩, hchar⟩
  · refine Subtype.ext (funext fun n ↦ ?_)
    have h0 : Ideal.Quotient.mk (G.level (n+1)) (e (N0.mkQ (lift (n+1) (z.val (n+1))))) = 0 :=
      congrArg (fun w : G.limit ↦ w.val (n+1)) hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hG, ← hiff] at h0
    rw [← hdesc z n, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 h0
  · obtain ⟨w, hw, he⟩ := fs336_layerOne_lift U hN0 e J hJ G hG y
    refine ⟨⟨_, hw⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    exact (hchar ⟨_, hw⟩ w (fun _ ↦ rfl) n).trans (he n)

/-- The classical evaluation is linear over the reduction of A. -/
private theorem fs336_classical_smul {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (e : (V ⧸ N0) ≃+ Eo) (φ : A →+* Eo) (Pν : (Fin U.arity → ℕ) → Eo)
    (he : ∀ ν (c : A), e (N0.mkQ (Finsupp.single ν c)) = φ c * Pν ν) (b : A) (v : V) :
    e (N0.mkQ (b • v)) = φ b * e (N0.mkQ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [smul_zero, map_zero, mul_zero]
  | add v w hv hw => simp only [smul_add, map_add, hv, hw, mul_add]
  | single ν c => rw [Finsupp.smul_single, smul_eq_mul, he, he, map_mul, mul_assoc]

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. The canonical specialization has kernel hM and
is onto the factorial PD completion. It evaluates every polynomial multiple of a mixed symbol. -/
private theorem fs336_completed_special (_hr : Module.Flat S R) :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    ∃ ρ : M →+ F.limit, Function.Surjective ρ ∧ (∀ x, ρ x = 0 ↔ ∃ y, x = hA • y) ∧
      (∀ b : A, ∀ x, ρ (b • x) = F.of (red b) * ρ x) ∧
      ∀ ν, ρ (U.toCompleted (U.generator ν)) =
        F.of (∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i))) := by
  intro E F red
  obtain ⟨e, he, hfilt⟩ := fs336_relations_classical U _hr
  have hπ := fs336_exists_layerProjection U _hr 1
  rw [PNat.one_coe] at hπ
  obtain ⟨π, hπs, hπk, hπv⟩ := hπ
  obtain ⟨Φ, ⟨hΦi, hΦs⟩, hΦv⟩ := fs336_layerOne_equiv U rfl e _ hfilt F (fun _ ↦ rfl)
  have he' : ∀ ν (c : A), e ((hA • (⊤ : Submodule A V) ⊔ U.fs336_relations).mkQ (Finsupp.single ν c)) =
      red c * ∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i)) := fun ν c ↦ he ν c
  refine ⟨Φ.comp π.toAddMonoidHom, hΦs.comp hπs, fun x ↦ ?_, fun b x ↦ ?_, fun ν ↦ ?_⟩
  · rw [AddMonoidHom.comp_apply, map_eq_zero_iff Φ hΦi, LinearMap.toAddMonoidHom_coe,
      ← LinearMap.mem_ker, hπk, pow_one]
    constructor
    · intro hx
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
    choose v hv using fun n ↦ Submodule.mkQ_surjective (U.fs336_weightedLevel 1 (n+1) (n+1)) ((π x).val n)
    refine Subtype.ext (funext fun n ↦ ?_)
    rw [hΦv (b • π x) (fun n ↦ b • v n) (fun n ↦ by rw [map_smul, hv]; rfl) n,
      fs336_classical_smul U e red _ he' b, map_mul]
    change _ = (F.of (red b)).val n * (Φ (π x)).val n
    rw [hΦv (π x) v (fun n ↦ (hv n).symm) n]
    rfl
  · have hg : U.generator ν = U.fs336_realize (Finsupp.single ν 1) := by
      rw [fs336_realize, Finsupp.linearCombination_single, one_smul]
    refine Subtype.ext (funext fun n ↦ ?_)
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hg, hΦv _ (fun _ ↦ Finsupp.single ν 1) (hπv _) n, he', map_one, one_mul]
    rfl

end FlatCoefficients
end SitePresentation

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open Masullo.ADI.AffineDiagram (qis)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec5hTwoPositions

private theorem sec5h_a_ofFn_zero {α : Type*} {n : ℕ} (hn : n = 0) (f : Fin n → α) :
    List.ofFn f = [] := by
  subst hn
  exact List.ofFn_zero

private theorem sec5h_a_ofFn_one {α : Type*} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hn.symm⟩] := by
  subst hn
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem sec5h_a_flatMap_two {α : Type*} (f : Fin 2 → List α) :
    (List.finRange 2).flatMap f = f 0 ++ f 1 := by
  simp [List.finRange_succ]

private theorem sec5h_a_flatMap_one {α : Type*} (f : Fin 1 → List α) :
    (List.finRange 1).flatMap f = f 0 := by
  simp [List.finRange_succ]

private theorem sec5h_a_filterMap_two {α : Type*} (f : Fin 2 → Option α) :
    (List.finRange 2).filterMap f = (f 0).toList ++ (f 1).toList := by
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
    List.filterMap_cons, List.filterMap_nil]
  have h1 : Fin.succ (0 : Fin 1) = 1 := rfl
  rw [h1]
  cases f 0 <;> cases f 1 <;> rfl

end Sec5hTwoPositions

/-! ### Definition 5.5.1 and Lemma 5.5.2: families of presentations and their sequences -/

section Flags

variable (R : Type) [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.5.1, p. 539, `def:i46-word-ambient`, ADI TeX lines 4189–4203. A family of
presentations with chosen regular equations (Definition 5.2.1) of a nonzero smooth `S`-algebra `R`,
indexed by a type in an arbitrary universe (it may contain every presentation with chosen equations),
with auxiliary
étale map `C = S[t₁, …, t_d] → R`, lifts and pair selectors (`FlagData`), and a distinguished index
`∗` at which `P = A_∗` is a toric polynomial presentation with étale coordinates `g` of the kind
used in Proposition 5.4.4. No étale coordinates are attached to the other presentations. -/
structure FlagFamily (I : Type u) extends FlagData R I where
  /-- `R` is nonzero. -/
  nonzero : Nontrivial R
  /-- `R` is smooth over `S`. -/
  smooth : Algebra.Smooth S R
  /-- The distinguished index `∗`. -/
  star : I
  /-- The number of étale coordinates at `∗`. -/
  dimStar : ℕ
  /-- The étale coordinates `g` at the distinguished presentation. -/
  chart : Chart S R dimStar
  /-- The distinguished toric polynomial presentation. -/
  framed : FramedPresentation chart
  /-- `A_∗ = P` is that presentation. -/
  star_eq : fam star = framedObj chart framed

variable {R} {I : Type u}

/-- Paper: Complete Lemma A.5.5.2, p. 539, `lem:i46-subwords`, ADI TeX lines 4207–4219. For every sequence `w` the
list `v_w` regularly generates the kernel of the augmentation of `A_w`, every subsequence inclusion
is admissible (preserves the filtrations of `eq:i46-marked-symbols`), and the resulting coefficient
maps compose at every precision. -/
theorem subwords (D : FlagData R I) :
    (∀ w, List.ofFn (D.wordPres w).equation = D.wordList w ∧
      RingTheory.Sequence.IsRegular (D.wordRing w) (List.ofFn (D.wordPres w).equation) ∧
      Ideal.span (Set.range (D.wordPres w).equation) = RingHom.ker (D.wordPres w).ε.toRingHom) ∧
      (∀ {w w'} (e : w ⟶ w'), IsAdmissible (D.wordPres w) (D.wordPres w') (D.wordMap e)) ∧
      ∀ {w w' w''} (e : w ⟶ w') (e' : w' ⟶ w'') (m N : ℕ),
        (D.wordDiagram ⋙ structureFunctor R m N).map (e ≫ e') =
          (D.wordDiagram ⋙ structureFunctor R m N).map e ≫
            (D.wordDiagram ⋙ structureFunctor R m N).map e' :=
  ⟨fun w ↦ ⟨(D.wordPres_spec w).1, (D.wordPres w).regular, (D.wordPres w).generates⟩,
    fun e ↦ D.wordMap_admissible e,
    fun e e' m N ↦ (D.wordDiagram ⋙ structureFunctor R m N).map_comp e e'⟩

/-- Paper: Complete Definition A.5.5.3, p. 539, `def:i46-flag-site`. The flag site `𝒫_I`: the opposite of the
category of sequences, with only maximal sieves covering. -/
@[expose] def flagTopology (I : Type u) : GrothendieckTopology (Word I)ᵒᵖ := ⊥

/-- Paper: Complete Definition A.5.5.3, p. 539. The discrete structure sheaf `𝒟_{I;m,N}` with value
`𝒪_{q;m,N}(A_w, v_w)`. -/
@[expose] def flagCoeff (D : FlagData R I) (m N : ℕ) : Word I ⥤ ModuleCat.{0} S :=
  D.wordDiagram ⋙ structureFunctor R m N

/-- Paper: Complete Definition A.5.5.3, p. 539, `eq:i46-flag-site`. The completed structure sheaf `𝒟_I` with
value `M_w = lim_{m,N} 𝒪_{q;m,N}(A_w, v_w)`, carrying the inverse limit topology
(`completedTopology` at `A_w`). -/
@[expose] def flagCoeffHat (D : FlagData R I) : Word I ⥤ ModuleCat.{0} S :=
  D.wordDiagram ⋙ completedStructure R

/-- Paper: Complete Definition A.5.5.3, p. 539, with Definition 5.3.3 and `scalarComparisons`. The completed
structure sheaf `𝒟_I` as a diagram of `Ŝ`-modules. -/
@[expose] def flagCoeffSh (D : FlagData R I) : Word I ⥤ ModuleCat.{0} Sh :=
  D.wordDiagram ⋙ completedStructureSh R

/-- Paper: Complete Example A.5.5.4, p. 540 (two positions with the same label). For `R = Aᵢ = S[t]` with the
identity augmentation and empty list, the identity étale coordinate map, the lift `t` (the lift maps to the parameter `t`, so the auxiliary
chart is the identity) and `sᵢᵢ = 1`:
the sequence `(i, i)` has chosen list `(t₁ − t₀, U₀₁ − 1)`, and of the two maps from `(i)` to
`(i, i)` the one omitting position `0` sends `t` to `t₁` and the one omitting position `1` sends `t`
to `t₀` (so the alternating differential on `t` is `t₁ − t₀`). -/
theorem twoPositions (T : SingleData (Graph.identityChart 1))
    (hT : T.f.data.arity = 0 ∧ T.dim = 1 ∧ T.sel = 1 ∧
      ∀ k, T.f.data.ε (T.lift k) = MvPolynomial.X 0) :
    let D := T.toFlag
    let t := T.lift ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hT.2.1.symm⟩
    let w : Word Unit := ⟨1, fun _ ↦ ()⟩
    D.selIn w 0 1 = 1 ∧
      D.wordList w = [D.factorIncl w 1 t - D.factorIncl w 0 t,
        D.pairVar w ⟨(0, 1), Fin.zero_lt_one⟩ * D.selIn w 0 1 - 1] ∧
      D.wordMap (faceHom (fun _ ↦ ()) 0) (D.factorIncl _ 0 t) = D.factorIncl w 1 t ∧
      D.wordMap (faceHom (fun _ ↦ ()) 1) (D.factorIncl _ 0 t) = D.factorIncl w 0 t := by
  intro D t w
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (Algebra.TensorProduct.productMap (D.factorIncl w 0) (D.factorIncl w 1))
      hT.2.2.1).trans (map_one _)
  · have e1 := sec5h_a_flatMap_two (fun b : Fin 2 ↦
      List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e))
    have z1 : ∀ b : Fin 2,
        (List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e)) = [] :=
      fun b ↦ sec5h_a_ofFn_zero hT.1 _
    rw [z1, z1] at e1
    have e2 := sec5h_a_flatMap_one (fun b : Fin 1 ↦ List.ofFn fun k ↦
      D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k))
    have z2 : (List.ofFn fun k ↦ D.factorIncl w (0 : Fin 1).succ (D.lift _ k) -
        D.factorIncl w (0 : Fin 1).castSucc (D.lift _ k)) =
        [D.factorIncl w 1 t - D.factorIncl w 0 t] :=
      sec5h_a_ofFn_one hT.2.1 _
    rw [z2] at e2
    have e3 := sec5h_a_flatMap_two (fun b : Fin 2 ↦
      (List.finRange 2).filterMap fun c ↦
        if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none)
    rw [sec5h_a_filterMap_two, sec5h_a_filterMap_two] at e3
    have e3' : ((List.finRange 2).flatMap fun b : Fin 2 ↦
      (List.finRange 2).filterMap fun c ↦
        if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none) =
        [D.pairVar w ⟨(0, 1), Fin.zero_lt_one⟩ * D.selIn w 0 1 - 1] := by
      rw [e3]
      simp
    exact (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) e1 e2) e3')
  · exact (D.wordMap_spec (faceHom (fun _ ↦ ()) 0)).1 0 t
  · exact (D.wordMap_spec (faceHom (fun _ ↦ ()) 1)).1 0 t

end Flags

/-! ### Definition 5.5.4 and Lemma 5.5.5: transport along recorded isomorphisms -/

section Transported

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u} (D : FlagData R I)

/-- Paper: Complete Definition A.5.5.5, p. 540, `def:i46-transported-flag`. A flag with a specified
presentation with chosen equations isomorphic (in `𝒯_R`) to the flagged one, the isomorphism being
recorded in the object. -/
structure TransportedFlag where
  /-- The underlying sequence. -/
  w : Word I
  /-- The specified isomorphic presentation. -/
  X : MarkedObj R
  /-- The recorded isomorphism `A_w ≅ A`. -/
  iso : D.wordDiagram.obj w ≅ X

/-- Paper: Complete Definition A.5.5.5, p. 540, `eq:i46-flag-zigzag`. Arrows are the subsequence inclusions;
on rings an arrow is the zigzag `A ←∼ A_w → A_{w'} →∼ A'`; composition is transport along the
recorded isomorphisms. -/
instance instCategoryTransportedFlagSec5h : Category (TransportedFlag D) where
  Hom a b := a.w ⟶ b.w
  id a := 𝟙 a.w
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Paper: Complete Definition A.5.5.5, p. 540, `eq:i46-flag-zigzag`. The ring arrow of a transported flag
arrow: `A ←∼ A_w → A_{w'} →∼ A'`. -/
@[expose] def transportedDiagram : TransportedFlag D ⥤ MarkedObj R where
  obj a := a.X
  map {a b} (f : a.w ⟶ b.w) := a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom
  map_id a := by
    change a.iso.inv ≫ D.wordDiagram.map (𝟙 a.w) ≫ a.iso.hom = 𝟙 a.X
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {a b c} (f : a.w ⟶ b.w) (g : b.w ⟶ c.w) := by
    change a.iso.inv ≫ D.wordDiagram.map (f ≫ g) ≫ c.iso.hom =
      (a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom) ≫ (b.iso.inv ≫ D.wordDiagram.map g ≫ c.iso.hom)
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Paper: Complete Lemma A.5.5.6, p. 540. Forgetting the isomorphic copies. -/
@[expose] def transportedForget : TransportedFlag D ⥤ Word I where
  obj a := a.w
  map f := f

/-- Paper: Complete Lemma A.5.5.6, p. 540, `lem:i46-transported-flag`. Forgetting the isomorphic copies is an
equivalence with the category of sequences, compatible with the structure modules: the recorded
isomorphisms form a natural isomorphism `A_{w} ≅ A` of diagrams in `𝒯_R`, hence identify the
actions on every discrete structure module. -/
theorem transportedFlag :
    (transportedForget D).IsEquivalence ∧
      ∃ e : transportedForget D ⋙ D.wordDiagram ≅ transportedDiagram D, ∀ a, e.hom.app a = a.iso.hom := by
  refine ⟨?_, ?_⟩
  · have hff : (transportedForget D).FullyFaithful :=
      { preimage := fun f ↦ f
        map_preimage := fun _ ↦ rfl
        preimage_map := fun _ ↦ rfl }
    have := hff.full
    have := hff.faithful
    have : (transportedForget D).EssSurj :=
      ⟨fun w ↦ ⟨⟨w, D.wordDiagram.obj w, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩
    exact { }
  · refine ⟨NatIso.ofComponents (fun a ↦ a.iso) ?_, fun a ↦ rfl⟩
    intro a b f
    change D.wordDiagram.map f ≫ b.iso.hom =
      a.iso.hom ≫ (a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom)
    rw [Iso.hom_inv_id_assoc]

end Transported

section Sec5hB

universe w v

/-- A cochain complex with zero differentials that is exact in degree `0` has zero term there. -/
private theorem sec5h_b_exact {V : Type w} [Category.{v} V] [Abelian V] (K : CochainComplex V ℕ)
    (hd : ∀ i j, K.d i j = 0) (hK : K.ExactAt 0) : IsZero (K.X 0) := by
  rw [HomologicalComplex.exactAt_iff] at hK
  exact hK.isZero_X₂ (hd _ _) (hd _ _)

/-- A complex whose image in the derived category is zero is exact in every degree. -/
private theorem sec5h_b_Q {V : Type w} [Category.{v} V] [Abelian V] [HasDerivedCategory V]
    (K : CochainComplex V ℤ) (hz : IsZero (DerivedCategory.Q.obj K)) (n : ℤ) : K.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h1 : IsZero ((DerivedCategory.homologyFunctor V n).obj (DerivedCategory.Q.obj K)) :=
    (DerivedCategory.homologyFunctor V n).map_isZero hz
  exact h1.of_iso ((DerivedCategory.homologyFunctorFactors V n).app K).symm

end Sec5hB

section Sec5hForkC

/-- The evaluation `q ↦ 1`, `X ↦ 0` on the line. -/
private def sec5h_c_ev : P[1] →+* ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0)

private theorem sec5h_c_ev_h : sec5h_c_ev (algebraMap S P[1] h) = 0 := by
  rw [sec5h_c_ev, MvPolynomial.algebraMap_eq]
  change MvPolynomial.eval₂ (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0) (MvPolynomial.C h) = 0
  rw [MvPolynomial.eval₂_C]
  change h.eval 1 = 0
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

/-- Specializing `q` to one sends a `q`-integer to the usual integer. -/
private theorem sec5h_c_n_qInt {K : Type} [CommRing K] (f : S →+* K) (hf : f h = 0) (m : ℕ) :
    f (qInt m) = (m : K) := by
  have hx : f Polynomial.X = 1 := by
    rw [h, map_sub, map_one] at hf
    exact sub_eq_zero.mp hf
  rw [Masullo.ADII.qInt_eq_sum, map_sum]
  simp only [map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- A character of `R` killing `h` extends to the scalar localization of the ambient. -/
private theorem sec5h_c_n_rho {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    ∃ ρ : Localization (scalarDenoms A) →+* ℚ,
      ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b) := by
  let ev : A →+* ℚ := χ.comp U.ε.toRingHom
  have hS : ∀ s : S, ev (algebraMap S A s) = (χ.comp (algebraMap S R)) s := fun s ↦
    congrArg χ (U.ε.commutes s)
  have hle : scalarDenoms A ≤ (IsUnit.submonoid ℚ).comap ev := by
    rw [scalarDenoms, Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    change IsUnit (ev (algebraMap S A (qInt (n + 1))))
    rw [hS, sec5h_c_n_qInt (χ.comp (algebraMap S R)) hχ, isUnit_iff_ne_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have hunit : ∀ y : scalarDenoms A, IsUnit (ev y) := fun y ↦ hle y.2
  exact ⟨IsLocalization.lift hunit, fun b ↦ IsLocalization.lift_eq hunit b⟩

/-- Such an extension kills the positive corrected powers of kernel elements. -/
private theorem sec5h_c_n_power {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0)
    (ρ : Localization (scalarDenoms A) →+* ℚ)
    (hρ : ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b)) (v : A) (hv : U.ε v = 0)
    (n : ℕ) (hn : 0 < n) : ρ (U.power n v) = 0 := by
  have hrec := congrArg ρ ((U.power_spec v).2 n hn)
  rw [map_mul, hρ, U.ε.commutes, map_sum] at hrec
  have hq : χ (algebraMap S R (qInt n)) = (n : ℚ) :=
    sec5h_c_n_qInt (χ.comp (algebraMap S R)) hχ n
  rw [hq] at hrec
  have hz : ∀ j ∈ Finset.Icc 1 n,
      ρ (algebraMap A (Localization (scalarDenoms A))
        ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j v) * U.power (n - j) v) = 0 := by
    intro j hj
    rw [map_mul, hρ, map_mul, map_mul, map_pow, map_pow, U.ε.commutes, hχ]
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
    · rw [U.lambda.lambda_one, hv, map_zero, mul_zero, zero_mul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hj2), zero_mul, zero_mul]
  rw [Finset.sum_eq_zero hz] at hrec
  rcases mul_eq_zero.mp hrec with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.mpr hn.ne')
  · exact h0

/-- The class of `1` at precision `(1, 1)` is nonzero when `R` has a character to `ℚ` killing
`h`. -/
private theorem sec5h_c_n_one_ne_zero {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    structureMk U 1 1 (U.generator fun _ ↦ 0) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := sec5h_c_n_rho U χ hχ
  have hpow := sec5h_c_n_power U χ hχ ρ hρ
  have hsm : ∀ (c : A) (y : U.mixedSpan),
      ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) =
        χ (U.ε c) * ρ (y : Localization (scalarDenoms A)) := by
    intro c y
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hρ]
  let K : Submodule A U.mixedSpan :=
    { carrier := {y | ρ (y : Localization (scalarDenoms A)) = 0}
      add_mem' := fun {y z} hy hz ↦ by
        change ρ ((y + z : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [Submodule.coe_add, map_add, hy, hz, add_zero]
      zero_mem' := map_zero ρ
      smul_mem' := fun c y hy ↦ by
        change ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [hsm, hy, mul_zero] }
  have htail : U.tail 1 ≤ K := by
    rw [SitePresentation.tail, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    change ρ (U.mixed ν) = 0
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      have h1 : 1 ≤ ∑ i, ν i := hν
      rw [Finset.sum_eq_zero fun i _ ↦ hz i] at h1
      exact Nat.not_succ_le_zero 0 h1
    rw [SitePresentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact hpow _ (RingHom.mem_ker.mp hmem) _ (Nat.pos_of_ne_zero hi)
  have hlevel : U.level 1 1 ≤ K := by
    rw [SitePresentation.level]
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      change ρ ((algebraMap S A h ^ 1 • w : U.mixedSpan) : Localization (scalarDenoms A)) = 0
      rw [hsm, pow_one, U.ε.commutes, hχ, zero_mul]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact K.smul_mem _ (htail hw)
  intro h0
  have hmem : U.generator (fun _ ↦ 0) ∈ U.level 1 1 :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  have h1 : ρ (U.mixed fun _ ↦ 0) = 0 := hlevel hmem
  rw [SitePresentation.mixed, map_prod,
    Finset.prod_congr rfl fun i _ ↦ congrArg ρ (U.power_spec (U.equation i)).1] at h1
  simp only [map_one, Finset.prod_const_one] at h1
  exact one_ne_zero h1

/-- The completed structure sheaf has a nonzero value at every object when `R` has a character to
`ℚ` killing `h`. -/
private theorem sec5h_c_n_completed_nontrivial {R : Type} [CommRing R] [Algebra S R]
    (X : MarkedObj R)
    (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) : Nontrivial ((completedStructure R).obj X) := by
  obtain ⟨φ, hφ, -⟩ := exists_toCompletedStructure X
  refine ⟨φ (X.U.generator fun _ ↦ 0), 0, fun h0 ↦ sec5h_c_n_one_ne_zero X.U χ hχ ?_⟩
  rw [← hφ 0, h0]
  exact map_zero ((limit.π (structureTower R) (Opposite.op 0)).app X).hom

/-- Substituting two elements congruent modulo an ideal of the tensor product. -/
private theorem sec5h_c_diag {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (J : Ideal (A ⊗[S] A')) (a : A) (a' : A')
    (hJ : (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A') a' -
      (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A') a ∈ J) (p : P[1]) :
    (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) p) -
      (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') p) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have he : ∀ u v w z : A ⊗[S] A', u * w - v * z = w * (u - v) - v * (z - w) := by
      intro u v w z
      ring
    rw [he]
    exact J.sub_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hJ)

/-- Over the line with identity auxiliary chart, `1` is a pair selector for any two
presentations. -/
private theorem sec5h_c_sel {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (U : SitePresentation A P[1]) (U' : SitePresentation A' P[1]) (a : A) (a' : A')
    (ha : U.ε a = MvPolynomial.X 0) (ha' : U'.ε a' = MvPolynomial.X 0) :
    IsPairSelector U U' (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ a') (1 : A ⊗[S] A') := by
  have hid : ∀ p : P[1], U.ε (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) p) = p := by
    intro p
    have hc : U.ε.comp (MvPolynomial.aeval (fun _ : Fin 1 ↦ a)) = AlgHom.id S P[1] := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ha, Subsingleton.elim i 0]
      rfl
    exact DFunLike.congr_fun hc p
  have hid' : ∀ p : P[1], U'.ε (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') p) = p := by
    intro p
    have hc : U'.ε.comp (MvPolynomial.aeval (fun _ : Fin 1 ↦ a')) = AlgHom.id S P[1] := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ha', Subsingleton.elim i 0]
      rfl
    exact DFunLike.congr_fun hc p
  refine ⟨map_one _, ?_, ?_⟩
  · rw [mul_one, sub_self]
    exact Ideal.zero_mem _
  · intro x y hxy
    rw [one_mul]
    have hx : x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x) ∈ RingHom.ker U.ε.toRingHom := by
      rw [RingHom.mem_ker]
      change U.ε (x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) = 0
      rw [map_sub, hid, sub_self]
    have hy : y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x) ∈
        RingHom.ker U'.ε.toRingHom := by
      rw [RingHom.mem_ker]
      change U'.ε (y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x)) = 0
      rw [map_sub, hid', hxy, sub_self]
    have he : (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A') x -
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A') y =
        (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
            (x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) +
          ((Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) -
            (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x))) -
          (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
            (y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x)) := by
      rw [map_sub, map_sub]
      ring
    rw [he]
    refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
    · refine sec5h_c_diag _ a a' ?_ _
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy))

private theorem sec5h_c_arity : 0 < (diagPres 1 1).arity := by
  have hl := congrArg List.length (diagPres_spec 1 1).1
  rw [List.length_ofFn] at hl
  have h1 : (diagList 1 1).length = 1 := rfl
  rw [hl, h1]
  exact Nat.zero_lt_one

/-- A two-index family over the line: the identity presentation with empty list at `false` and the
diagonal presentation `S[x₀, x₁] ↠ S[t]` with list `(x₁ − x₀)` at `true`. -/
private theorem sec5h_c_family :
    ∃ D : FlagFamily P[1] Bool, D.star = false ∧ D.framed.data.arity = 0 ∧
      0 < (D.fam true).U.arity ∧
      ∀ X : MarkedObj P[1], Nontrivial ((completedStructure P[1]).obj X) := by
  obtain ⟨T, hT0, -⟩ := repeatedWitness
  let fam : Bool → MarkedObj P[1] := fun b ↦
    bif b then diagObj 1 1 else framedObj (Graph.identityChart 1) T.f
  have hlift : ∀ i, (fam i).U.ε ((fam i).U.onto (MvPolynomial.X 0)).choose = MvPolynomial.X 0 :=
    fun i ↦ ((fam i).U.onto (MvPolynomial.X 0)).choose_spec
  refine ⟨{ fam := fam
            dim := 1
            aux := Graph.identityChart 1
            lift := fun i _ ↦ ((fam i).U.onto (MvPolynomial.X 0)).choose
            lift_spec := fun i k ↦ by
              rw [hlift i, Graph.identityChart_map, Subsingleton.elim k 0]
              rfl
            sel := fun _ _ ↦ 1
            sel_spec := fun i j ↦ sec5h_c_sel _ _ _ _ (hlift i) (hlift j)
            nonzero := inferInstance
            smooth := inferInstance
            star := false
            dimStar := 1
            chart := Graph.identityChart 1
            framed := T.f
            star_eq := rfl }, rfl, hT0, sec5h_c_arity, fun X ↦ ?_⟩
  refine sec5h_c_n_completed_nontrivial X ((Int.castRingHom ℚ).comp sec5h_c_ev) ?_
  rw [RingHom.comp_apply, sec5h_c_ev_h, map_zero]

end Sec5hForkC

/-! ### Lemma 5.5.6 and Proposition 5.5.7: the flag coefficients -/

section FlagCoefficients

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u}

/-- Paper: Complete Lemma A.5.5.7, p. 540, proof ("We indicate where its hypotheses enter for an ambient `A`
which is `S`-flat and whose ordered regular list `v` has `S`-flat quotient `R`"), TeX lines 4268–4276.
The coefficient calculation of Proposition 3.3.7 for an arbitrary presentation with chosen equations
(Definition 5.2.1) with `S`-flat quotient: the double completion `𝒪_q(A, v)` is `h`-torsion-free and
`h`-adically complete, and reduction modulo `h` identifies it with the completion of the ordinary
divided power envelope of `A/hA ↠ R/hR` for the neighborhoods `N! J^{[N]}`, `A`-semilinearly, sending
the divided monomial `E_ν(v)` to `∏ᵢ γ_{νᵢ}(v̄ᵢ)`.

Deviation: Proposition 3.3.7 (`Presentation.completed_special`, `Sec3d`) is proved for presentations
of finite type with smooth quotient; this is its generalization to the ambients of Definition 5.2.1,
as required by the printed proof. -/
theorem siteCoeffReduction {A R' : Type} [CommRing A] [Algebra S A] [CommRing R'] [Algebra S R']
    (U : SitePresentation A R') (_hR : Module.Flat S R') :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    IsSMulRegular U.completedModule (algebraMap S A h) ∧
      IsAdicComplete (hIdeal A) U.completedModule ∧
      ∃ ρ : U.completedModule →+ F.limit, Function.Surjective ρ ∧
        (∀ x, ρ x = 0 ↔ ∃ y, x = algebraMap S A h • y) ∧
        (∀ b x, ρ (b • x) = F.of (red b) * ρ x) ∧
        ∀ ν, ρ (U.toCompleted (U.generator ν)) =
          F.of (∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i))) := by
  exact ⟨U.fs336_completed_regular _hR, U.fs336_completed_complete _hR,
    U.fs336_completed_special _hR⟩

/-- Paper: Complete Lemma A.5.5.7, p. 540, `lem:flagcoeffreduction`, ADI TeX lines 4264–4276. For every sequence `w`
(and `R` flat over `S`, e.g. smooth) the double completion `M_w` of the coefficient module of
`(A_w ↠ R, v_w)` is `h`-torsion-free and `h`-adically complete, and its quotient by `h` is the
completion of the ordinary divided power envelope of `A_w/hA_w ↠ R/hR` for the neighborhoods
`N! J^{[N]}`. -/
theorem flagCoeffReduction (D : FlagData R I) (hR : Module.Flat S R) (w : Word I) :
    let U := D.wordPres w
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal (D.wordRing w)))
    IsSMulRegular U.completedModule (algebraMap S (D.wordRing w) h) ∧
      IsAdicComplete (hIdeal (D.wordRing w)) U.completedModule ∧
      ∃ ρ : U.completedModule →+ F.limit, Function.Surjective ρ ∧
        (∀ x, ρ x = 0 ↔ ∃ y, x = algebraMap S (D.wordRing w) h • y) ∧
        ∀ b x, ρ (b • x) = F.of (red b) * ρ x := by
  intro U E F red
  obtain ⟨h1, h2, ρ, hs, hk, hm, -⟩ := siteCoeffReduction U hR
  exact ⟨h1, h2, ρ, hs, hk, hm⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541. Relabelling sequences along a map of labels `σ : I' → I`
(a subfamily, or the constant sequences `(∗, …, ∗)` for `σ = const ∗`). -/
@[expose] def relabel {I' : Type u} (σ : I' → I) : Word I' ⥤ Word I where
  obj w := ⟨w.len, σ ∘ w.letter⟩
  map e := ⟨e.emb, fun b ↦ congrArg σ (e.compat b)⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541. Restriction to the relabelled sequences commutes with the
alternating coface differentials. -/
theorem altRestrict_comm {k : Type} [CommRing k] {I' : Type u} (σ : I' → I) (F : Word I ⥤ ModuleCat.{0} k) (i j : ℕ)
    (_hij : (ComplexShape.up ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.pi fun w : Fin (i + 1) → I' ↦ LinearMap.proj (σ ∘ w)) ≫
        (altComplex (relabel σ ⋙ F)).d i j =
      (altComplex F).d i j ≫
        ModuleCat.ofHom (LinearMap.pi fun w : Fin (j + 1) → I' ↦ LinearMap.proj (σ ∘ w)) := by
  obtain rfl : i + 1 = j := _hij
  have hG : (altComplex (relabel σ ⋙ F)).d i (i + 1) = altD (relabel σ ⋙ F) i :=
    CochainComplex.of_d _ _ _
  have hF : (altComplex F).d i (i + 1) = altD F i := CochainComplex.of_d _ _ _
  rw [hG, hF]
  ext c
  funext w
  change (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (((relabel σ ⋙ F).map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))
      (fun w' ↦ c (σ ∘ w')) =
    (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((F.map (faceHom (σ ∘ w) j)).hom ∘ₗ LinearMap.proj ((σ ∘ w) ∘ j.succAbove))) c
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

/-- Paper: Complete Proposition A.5.5.8, p. 541. The restriction `r : C_I^• → C_{I'}^•` of alternating complexes
to the relabelled sequences (projection to their components). -/
@[expose] def altRestrict {k : Type} [CommRing k] {I' : Type u} (σ : I' → I) (F : Word I ⥤ ModuleCat.{0} k) :
    altComplex F ⟶ altComplex (relabel σ ⋙ F) where
  f n := ModuleCat.ofHom (LinearMap.pi fun w : Fin (n + 1) → I' ↦ LinearMap.proj (σ ∘ w))
  comm' := altRestrict_comm σ F

/-- Paper: Complete Proposition A.5.5.8, p. 541 ("compute `q-Ω^•_{R,g}` in `D(Ŝ)`"), with Proposition 3.4.3. The
image in the derived category of `Ŝ`-modules (in the universe `u` of the labels) of an `ℕ`-indexed
complex of `S`-modules: termwise `h`-adic completion with its `Ŝ`-action, lifted to the universe `u`,
extended by zero to negative degrees (for `u = 0` this is `overHat`, `Sec3i`). -/
@[expose] def overHatU : CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{u} Sh) :=
  (Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
    ((ModuleCat.uliftFunctor.{u, 0} Sh).mapHomologicalComplex (.up ℕ)) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.5.5.8, p. 541 (non-vacuity of `overHatU`). The image of `S` in degree zero is a
nonzero object of `D(Ŝ)` in every universe. -/
theorem overHatU_witness :
    ∃ C : CochainComplex (ModuleCat.{0} S) ℕ, ¬ IsZero (overHatU.{u}.obj C) := by
  refine ⟨(HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℕ) 0).obj
    (ModuleCat.of S S), fun hz ↦ ?_⟩
  let C : CochainComplex (ModuleCat.{0} S) ℕ :=
    (HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℕ) 0).obj (ModuleCat.of S S)
  let K : CochainComplex (ModuleCat.{u} Sh) ℕ :=
    ((ModuleCat.uliftFunctor.{u, 0} Sh).mapHomologicalComplex (.up ℕ)).obj
      ((Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj C)
  have hz' : IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := hz
  have h0 := sec5h_b_Q _ hz' 0
  have h1 : K.ExactAt 0 :=
    (K.extend_exactAt_iff ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).mp h0
  have hd : ∀ i j, K.d i j = 0 := by
    intro i j
    change (ModuleCat.uliftFunctor.{u, 0} Sh).map
      (Masullo.ADII.ToricPresentation.hCompletion.map (C.d i j)) = 0
    rw [HomologicalComplex.single_obj_d, Functor.map_zero, Functor.map_zero]
  have h2 : IsZero ((ModuleCat.uliftFunctor.{u, 0} Sh).obj
      (Masullo.ADII.ToricPresentation.hCompletion.obj (ModuleCat.of S S))) :=
    sec5h_b_exact K hd h1
  refine Masullo.ADII.ToricPresentation.hCompletion_witness ?_
  rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
  exact ⟨fun a b ↦ congrArg ULift.down (h2.elim (ULift.up a) (ULift.up b))⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541, `prop:flagcoeffalexander`, ADI TeX lines 4278–4334.
Restriction to the constant sequences `(∗, …, ∗)` in the distinguished polynomial presentation
induces a quasi-isomorphism `RΓ(𝒫_I, 𝒟_I) → RΓ(𝒫_{∗}, 𝒟_{∗})` of the alternating complexes; these
derived sections, formed from the `Ŝ`-diagram `𝒟_I` (`flagCoeffSh`), compute `q-Ω^•_{R,g}` in
`D(Ŝ)` (`g` the étale coordinates at `∗`); and restriction to any subfamily (an injective relabelling)
containing an index whose presentation is a toric polynomial presentation of this kind is a
quasi-isomorphism. -/
theorem flagCoeffAlexander (D : FlagFamily R I) :
    QuasiIso (altRestrict (fun _ : PUnit.{u + 1} ↦ D.star) (flagCoeffHat D.toFlagData)) ∧
      Nonempty ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} Sh) ⋙
          DerivedCategory.Q).obj (altComplex (flagCoeffSh D.toFlagData)) ≅
        overHatU.obj D.chart.complex) ∧
      ∀ {I' : Type u} (σ : I' → I), Function.Injective σ →
        (∃ (i' : I') (e : ℕ) (g' : Chart S R e) (f' : FramedPresentation g'),
          D.fam (σ i') = framedObj g' f') →
        QuasiIso (altRestrict σ (flagCoeffHat D.toFlagData)) := by
  sorry

/-- Paper: Complete Proposition A.5.5.8, p. 541, last sentence ("for nested subfamilies the restrictions
compose using the auxiliary data inherited from the whole family"): the triangle of restrictions
commutes on cochains. -/
theorem altRestrict_comp {k : Type} [CommRing k] {I' I'' : Type u} (σ : I' → I) (τ : I'' → I')
    (F : Word I ⥤ ModuleCat.{0} k) :
    altRestrict σ F ≫ altRestrict τ (relabel σ ⋙ F) = altRestrict (σ ∘ τ) F := by
  ext n c
  rfl

/-- Paper: Complete Proposition A.5.5.8, p. 541. Non-vacuity: there is a family with two indices over the line
`R = S[t]` (an identity-type presentation with empty list as `∗` and a second presentation with a
nonempty regular list), whose completed flag coefficients are nonzero on a sequence using both
labels. -/
theorem flagFamily_witness :
    ∃ (D : FlagFamily P[1] Bool), D.star = false ∧ D.framed.data.arity = 0 ∧
      0 < (D.fam true).U.arity ∧
      Nontrivial ((flagCoeffHat D.toFlagData).obj ⟨1, ![false, true]⟩) := by
  obtain ⟨D, hs, h0, h1, hn⟩ := sec5h_c_family
  exact ⟨D, hs, h0, h1, hn _⟩

/-- Paper: Complete Definition A.5.5.5 and Lemma A.5.5.6, p. 540 (joint non-vacuity). A transported flag over the
sequence `(false, true)` of a two-index family has a nonzero completed coefficient module. -/
theorem transportedWitness :
    ∃ (D : FlagFamily P[1] Bool) (a : TransportedFlag D.toFlagData),
      a.w = ⟨1, ![false, true]⟩ ∧
      Nontrivial (((transportedDiagram D.toFlagData) ⋙ completedStructure P[1]).obj a) := by
  obtain ⟨D, -, -, -, hn⟩ := sec5h_c_family
  exact ⟨D, ⟨⟨1, ![false, true]⟩, D.toFlagData.wordDiagram.obj ⟨1, ![false, true]⟩, Iso.refl _⟩,
    rfl, hn _⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541 (joint non-vacuity of the subfamily clause). The subfamily
consisting of the distinguished index, which carries a framed polynomial presentation, satisfies the
premise of the restriction clause, and the actual restriction is nonzero in degree zero. -/
theorem flagRestrictionWitness :
    ∃ (D : FlagFamily P[1] Bool) (σ : Unit → Bool),
      D.star = false ∧ Function.Injective σ ∧ σ () = D.star ∧
      (∃ (e : ℕ) (g : Chart S P[1] e) (f : FramedPresentation g), D.fam (σ ()) = framedObj g f) ∧
      (altRestrict σ (flagCoeffHat D.toFlagData)).f 0 ≠ 0 := by
  obtain ⟨D, hs, -, -, hn⟩ := sec5h_c_family
  refine ⟨D, fun _ ↦ false, hs, fun a b _ ↦ Subsingleton.elim a b, hs.symm,
    ⟨D.dimStar, D.chart, D.framed, hs ▸ D.star_eq⟩, ?_⟩
  intro h0
  have := hn (D.toFlagData.wordDiagram.obj ⟨0, fun _ ↦ false⟩)
  obtain ⟨x, hx⟩ := exists_ne (0 : (completedStructure P[1]).obj
    (D.toFlagData.wordDiagram.obj ⟨0, fun _ ↦ false⟩))
  let F := flagCoeffHat D.toFlagData
  let L : (∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩) →ₗ[S]
      (∀ w : Fin (0 + 1) → Unit, F.obj ⟨0, (fun _ : Unit ↦ false) ∘ w⟩) :=
    LinearMap.pi fun w ↦ LinearMap.proj ((fun _ : Unit ↦ false) ∘ w)
  have hL : L = 0 := congrArg ModuleCat.Hom.hom h0
  have h1 := congrFun (DFunLike.congr_fun hL (Pi.single (fun _ ↦ false) x)) (fun _ ↦ ())
  have h2 : (Pi.single (fun _ ↦ false) x : ∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩)
      (fun _ ↦ false) = 0 := h1
  have h3 : (Pi.single (fun _ ↦ false) x : ∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩)
      (fun _ ↦ false) = x := Pi.single_eq_same _ _
  exact hx (h3.symm.trans h2)

end FlagCoefficients

section Sec5hSeq

/-- The diagram equal to `S` on the pure-`b` sequences and `0` elsewhere. -/
private def sec5h_pure {I : Type u} (b : I) : Word I ⥤ ModuleCat.{0} S where
  obj w := ModuleCat.of S (PLift (∀ i, w.letter i = b) → S)
  map {w w'} e := ModuleCat.ofHom (LinearMap.funLeft S S
    (fun hw' : PLift (∀ i, w'.letter i = b) ↦
      (PLift.up fun i ↦ (e.compat i).symm.trans (hw'.down (e.emb i)) :
        PLift (∀ i, w.letter i = b))))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem sec5h_cancel {M : Type} [AddCommGroup M] (c : M) :
    (1 : ℤ) • c + (-1 : ℤ) • c = 0 := by
  rw [one_smul, neg_smul, one_smul, add_neg_cancel]

private theorem sec5h_altD_apply {k : Type} [CommRing k] {I : Type u}
    (F : Word I ⥤ ModuleCat.{0} k) (m : ℕ) (x : altTerm F m) (v : Fin (m + 2) → I) :
    (altD F m).hom x v =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (faceHom v j)).hom (x (v ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply Finset.univ (fun j : Fin (m + 2) ↦ ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.map (faceHom v j)).hom ∘ₗ LinearMap.proj (R := k)
      (φ := fun w : Fin (m + 1) → I ↦ F.obj ⟨m, w⟩) (v ∘ j.succAbove))) x).trans ?_
  rfl

private theorem sec5h_pure_cycle {I : Type u} (b : I) :
    ∃ x : (altComplex (sec5h_pure b)).X 0, x ≠ 0 ∧ ((altComplex (sec5h_pure b)).d 0 1).hom x = 0 := by
  let x : altTerm (sec5h_pure b) 0 := fun _ _ ↦ (1 : S)
  refine ⟨x, fun hx ↦ ?_, ?_⟩
  · have h1 : x (fun _ ↦ b) ⟨fun _ ↦ rfl⟩ = 0 :=
      congrFun (congrFun hx (fun _ ↦ b)) ⟨fun _ ↦ rfl⟩
    exact one_ne_zero h1
  · have hF : (altComplex (sec5h_pure b)).d 0 1 = altD (sec5h_pure b) 0 :=
      CochainComplex.of_d (altTerm (sec5h_pure b)) (altD (sec5h_pure b)) 0
    rw [hF]
    have key : ∀ v, (altD (sec5h_pure b) 0).hom x v = 0 := by
      intro v
      have hc : ∀ j : Fin (0 + 2),
          ((sec5h_pure b).map (faceHom v j)).hom (x (v ∘ j.succAbove)) =
            fun _ ↦ (1 : S) := fun _ ↦ rfl
      rw [sec5h_altD_apply, Finset.sum_congr rfl fun j _ ↦ congrArg _ (hc j)]
      refine (Fin.sum_univ_two _).trans ?_
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      exact sec5h_cancel _
    exact funext key

end Sec5hSeq

section Sec5hNotInitialHelpers

/-- The substitutions `t ↦ t + 1` and `t ↦ t - 1` of the line are mutually inverse. -/
private theorem sec5h_d_down_up (p : P[1]) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1])) p) = p := by
  have hc : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one, MvPolynomial.aeval_X,
      sub_add_cancel, AlgHom.id_apply, Subsingleton.elim i 0]
  exact DFunLike.congr_fun hc p

private theorem sec5h_d_up_down (p : P[1]) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1])) p) = p := by
  have hc : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one, MvPolynomial.aeval_X,
      add_sub_cancel_right, AlgHom.id_apply, Subsingleton.elim i 0]
  exact DFunLike.congr_fun hc p

/-- In a pre-`λ`-ring in which `1` is a line element, if `z` and `z + 1` are both line elements
then `z = 0` (compare the coefficients of `t²` in `λ_t(z + 1) = λ_t(z) λ_t(1)`). -/
private theorem sec5h_d_line_add_one {B : Type} [CommRing B] (Λ : TauCeti.PreLambdaStructure B)
    (h1 : Λ.IsLine 1) {z : B} (hz : Λ.IsLine z) (hz1 : Λ.IsLine (z + 1)) : z = 0 := by
  have hs := Λ.lambda_add_eq_add_sum 2 z 1
  rw [hz1.lambda_eq_zero le_rfl, hz.lambda_eq_zero le_rfl, zero_add] at hs
  have hf : (Finset.antidiagonal 2).filter (fun p : ℕ × ℕ ↦ p.2 ≠ 0) = {(1, 1), (0, 2)} := by
    decide
  rw [hf, Finset.sum_pair (by decide), Λ.lambda_one, Λ.lambda_one, mul_one,
    h1.lambda_eq_zero le_rfl, mul_zero, add_zero] at hs
  exact hs.symm

/-- Paper: Complete Lemma A.5.5.9, p. 542. For the presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, in which `y` is a
line element, no line element lies over `t`: it would be `y - 1`, and `y - 1`, `1`, `y` cannot all
be line elements. -/
private theorem sec5h_d_core (V : SitePresentation P[1] P[1])
    (hV : V.lambda.IsLine (MvPolynomial.X 0))
    (hε : V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1))
    (z : P[1]) (hz : V.lambda.IsLine z) (hεz : V.ε z = MvPolynomial.X 0) : False := by
  have hz' : z = MvPolynomial.X 0 - 1 := by
    have h0 := sec5h_d_down_up z
    rw [← hε, hεz, MvPolynomial.aeval_X] at h0
    exact h0.symm
  have hz1 : V.lambda.IsLine (z + 1) := by
    rw [hz', sub_add_cancel]
    exact hV
  have h0 : z = 0 := sec5h_d_line_add_one V.lambda V.special.isLine_one hz hz1
  rw [h0, map_zero] at hεz
  exact MvPolynomial.X_ne_zero (R := S) (0 : Fin 1) hεz.symm

/-- Paper: Complete Lemma A.5.5.9, p. 542. The toric presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, with empty
list. -/
private def sec5h_d_V : SitePresentation P[1] P[1] where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  ε := MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)
  onto := fun p ↦ ⟨_, sec5h_d_up_down p⟩
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    refine ((RingHom.injective_iff_ker_eq_bot _).mp ?_).symm
    exact Function.LeftInverse.injective sec5h_d_down_up
  regular := by
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]

/-- Paper: Complete Lemma A.5.5.9, p. 542. No sequence ambient of a single framed presentation of the identity
chart of the line maps admissibly to `S[y] ≅ S[t]`, `y ↦ t + 1`: the image of the coordinate in the
factor at position `0` would be a line element over `t`. -/
private theorem sec5h_d_word (T : SingleData (Graph.identityChart 1))
    (V : SitePresentation P[1] P[1]) (hV : V.lambda.IsLine (MvPolynomial.X 0))
    (hε : V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)) (w : Word Unit)
    (ρ : T.toFlag.wordRing w →ₐ[S] P[1]) (hρ : IsAdmissible (T.toFlag.wordPres w) V ρ) :
    False := by
  have hx : T.f.data.ε (MvPolynomial.X (T.f.coord 0)) = MvPolynomial.X 0 := by
    have h0 := DFunLike.congr_fun T.f.extendsChart (MvPolynomial.X 0)
    rw [Graph.identityChart_map, AlgHom.comp_apply, MvPolynomial.rename_X] at h0
    exact h0
  have hspec := T.toFlag.wordPres_spec w
  let x : (T.toFlag.fam (w.letter 0)).A := (MvPolynomial.X (T.f.coord 0) : P[T.f.vars])
  refine sec5h_d_core V hV hε (ρ (T.toFlag.factorIncl w 0 x)) ?_ ?_
  · refine (TauCeti.PreLambdaStructure.isLine_iff _).2 fun n hn ↦ ?_
    refine (hρ.1 n (T.toFlag.factorIncl w 0 x)).symm.trans ?_
    refine (congrArg ρ (hspec.2.2.2.1 0 n x)).trans ?_
    have hl : (T.toFlag.fam (w.letter 0)).U.lambda.lambda n x = 0 :=
      (T.f.toric (T.f.coord 0)).lambda_eq_zero hn
    rw [hl, map_zero, map_zero]
  · refine (DFunLike.congr_fun hρ.2.1 (T.toFlag.factorIncl w 0 x)).trans ?_
    exact (hspec.2.1 0 x).trans hx

/-- The identity presentation of the line `S[t]` with empty list (as in Example 5.5.1). -/
private def sec5h_w_pres : Presentation P[1] P[1] where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private theorem sec5h_w_isEmptyArity : IsEmpty (Fin sec5h_w_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private theorem sec5h_w_isEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

/-- The identity presentation of the line, framed for the identity chart. -/
private def sec5h_w_frame : FramedPresentation (Graph.identityChart 1) where
  toPolynomialPresentation := ⟨1, sec5h_w_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ sec5h_w_isEmptyArity sec5h_w_isEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    have := sec5h_w_isEmptyArity
    rw [Matrix.det_isEmpty]
    exact isUnit_one

/-- Single-presentation data for the identity presentation of the line, with selector `1`. -/
private def sec5h_w_single : SingleData (Graph.identityChart 1) where
  f := sec5h_w_frame
  dim := 1
  aux := Graph.identityChart 1
  lift := fun _ ↦ (MvPolynomial.X 0 : P[1])
  lift_spec := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [Graph.identityChart_map]
    rfl
  sel := (1 : P[1] ⊗[S] P[1])
  sel_spec := sec5h_c_sel _ _ _ _ rfl rfl

end Sec5hNotInitialHelpers

/-! ### Lemma 5.5.8: failure of initiality -/

section NotInitial

/-- Paper: Complete Lemma A.5.5.9, p. 542, `lem:i46-not-initial`, first assertion, ADI TeX lines 4341–4357. For the
standard parameter `t` and the identity presentation of `R = S[t]` (toric, empty list; for a framed
presentation of the identity chart an empty list forces the augmentation to be the identity
coordinate change `P = S[t] ≅ R`), and the
toric presentation `S[y] ≅ R`, `y ↦ t + 1`, with empty regular kernel list, there is no admissible
map between them: a compatible map must send `t` to `y − 1`, whereas `Ψ²(y − 1) = y² − 1 ≠ (y − 1)²`.
Consequently the comma category `(j ↓ S[y])` of the single-presentation diagram is empty, and `j`
fails the homotopy initiality criterion on `𝒯_R`. -/
theorem notInitial_comma (T : SingleData (Graph.identityChart 1)) (hT : T.f.data.arity = 0)
    (V : SitePresentation P[1] P[1])
    (hVt : V.lambda.IsLine (MvPolynomial.X 0) ∧
      V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1) ∧ V.arity = 0) :
    (∀ ρ : P[T.f.vars] →ₐ[S] P[1], ¬ IsAdmissible (T.f.data.toSite T.f.regular) V ρ) ∧
      IsEmpty (CostructuredArrow (tensorDiagram T) ⟨CommAlgCat.of S P[1], V⟩) := by
  have _ := hT
  have hx : T.f.data.ε (MvPolynomial.X (T.f.coord 0)) = MvPolynomial.X 0 := by
    have h0 := DFunLike.congr_fun T.f.extendsChart (MvPolynomial.X 0)
    rw [Graph.identityChart_map, AlgHom.comp_apply, MvPolynomial.rename_X] at h0
    exact h0
  refine ⟨fun ρ hρ ↦ ?_, ⟨fun a ↦ ?_⟩⟩
  · refine sec5h_d_core V hVt.1 hVt.2.1 (ρ (MvPolynomial.X (T.f.coord 0))) ?_ ?_
    · refine (TauCeti.PreLambdaStructure.isLine_iff _).2 fun n hn ↦ ?_
      refine (hρ.1 n (MvPolynomial.X (T.f.coord 0))).symm.trans ?_
      exact (congrArg ρ ((T.f.toric (T.f.coord 0)).lambda_eq_zero hn)).trans (map_zero ρ)
    · exact (DFunLike.congr_fun hρ.2.1 (MvPolynomial.X (T.f.coord 0))).trans hx
  · exact sec5h_d_word T V hVt.1 hVt.2.1 a.left a.hom.1 a.hom.2

/-- Paper: Complete Lemma A.5.5.9, p. 542, second assertion, ADI TeX lines 4341–4357. In a category of sequences with
a second index `b ≠ a` (`a` playing the role of `∗`) the constant-`a` sequences need not compute
derived sections: the diagram equal to `ℤ` on the pure-`b` sequences (identities between them) and `0`
elsewhere has the nonzero global section `1` on the pure-`b` sequences, while its restriction to the
constant-`a` sequences vanishes; restriction is not a quasi-isomorphism. -/
theorem notInitial_sequences {I : Type u} (a b : I) (_hab : a ≠ b) :
    ∃ F : Word I ⥤ ModuleCat.{0} S, ¬ QuasiIso (altRestrict (fun _ : PUnit.{u + 1} ↦ a) F) := by
  refine ⟨sec5h_pure b, fun hq ↦ ?_⟩
  have hsub : Subsingleton (∀ w : Fin 1 → PUnit.{u + 1}, PLift (∀ _ : Fin 1, a = b) → S) :=
    ⟨fun _ _ ↦ funext fun _ ↦ funext fun p ↦ absurd (p.down 0) _hab⟩
  have hZ : IsZero ((altComplex (relabel (fun _ : PUnit.{u + 1} ↦ a) ⋙ sec5h_pure b)).X 0) :=
    @ModuleCat.isZero_of_subsingleton _ _
      (ModuleCat.of S (∀ w : Fin 1 → PUnit.{u + 1}, PLift (∀ _ : Fin 1, a = b) → S)) hsub
  have hL : (altComplex (relabel (fun _ : PUnit.{u + 1} ↦ a) ⋙ sec5h_pure b)).ExactAt 0 :=
    ShortComplex.exact_of_isZero_X₂ _ hZ
  have hK : (altComplex (sec5h_pure b)).ExactAt 0 :=
    (quasiIsoAt_iff_exactAt' (altRestrict (fun _ : PUnit.{u + 1} ↦ a) (sec5h_pure b)) 0 hL).1
      inferInstance
  have hex := (HomologicalComplex.exactAt_iff' (altComplex (sec5h_pure b)) 0 0 1
    (by simp) (by simp)).1 hK
  obtain ⟨x, hx0, hdx⟩ := sec5h_pure_cycle b
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex x hdx
  have hd0 : (altComplex (sec5h_pure b)).d 0 0 = 0 :=
    (altComplex (sec5h_pure b)).shape 0 0 (by simp)
  apply hx0
  rw [← hy]
  change ((altComplex (sec5h_pure b)).d 0 0).hom y = 0
  rw [hd0]
  rfl

/-- Paper: Complete Lemma A.5.5.9, p. 542. Joint non-vacuity: single-presentation data for the identity
presentation of `S[t]` exist, and so does the presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, with empty
regular list (which admits its identity as an admissible endomorphism, so the obstruction concerns
the comparison with `j`). -/
theorem notInitial_witness :
    ∃ (T : SingleData (Graph.identityChart 1)) (V : SitePresentation P[1] P[1]),
      T.f.data.arity = 0 ∧
      V.lambda.IsLine (MvPolynomial.X 0) ∧
      V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1) ∧ V.arity = 0 ∧
      IsAdmissible V V (AlgHom.id S P[1]) := by
  exact ⟨sec5h_w_single, sec5h_d_V, rfl, (toric_polynomial (Fin 1)).choose_spec.2.2 0, rfl, rfl,
    isAdmissible_id _⟩

end NotInitial

end Masullo.ADI.Globalization
