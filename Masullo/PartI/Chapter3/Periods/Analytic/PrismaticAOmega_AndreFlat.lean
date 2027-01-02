module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Faithful flatness in the characteristic-p construction for André covers

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the André flatness
input (BS §§7, 10). We work with ordinary principal quotients and do not
assume the rings are noetherian.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal

variable {R D : Type} [CommRing R] [CommRing D]

/-- The homomorphism on principal quotients induced by `f`. -/
@[expose] def reduction (f : R →+* D) (a : R) :
    R ⧸ span {a} →+* D ⧸ span {f a} :=
  Ideal.quotientMap _ f ((span_singleton_le_iff_mem _).mpr (mem_span_singleton_self _))

theorem reduction_mk (f : R →+* D) (a x : R) :
    reduction f a (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

section Relations

private theorem mk_zero_iff {a x : R} :
    Ideal.Quotient.mk (span {a}) x = 0 ↔ a ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton

/-- Lift the equational criterion to the original rings. Extra diagonal columns
absorb the errors in lifting the elements, so the first equality is exact. -/
private def Splits (f : R →+* D) (a : R) : Prop :=
  ∀ {ι : Type} [Fintype ι] (r : ι → R) (x : ι → D), f a ∣ ∑ i, f (r i) * x i →
    ∃ (κ : Type) (_ : Fintype κ) (s : ι → κ → R) (y : κ → D),
      (∀ i, x i = ∑ j, f (s i j) * y j) ∧ ∀ j, a ∣ ∑ i, r i * s i j

private theorem splits_of_flat {f : R →+* D} {a : R} (h : (reduction f a).Flat) :
    Splits f a := by
  classical
  intro ι _ r x hx
  let _ := (reduction f a).toAlgebra
  have : Module.Flat (R ⧸ span {a}) (D ⧸ span {f a}) := h
  have hz : ∑ i, Ideal.Quotient.mk (span {a}) (r i) •
      Ideal.Quotient.mk (span {f a}) (x i) = 0 := by
    simpa only [RingHom.smul_toAlgebra, reduction_mk, map_sum, map_mul] using
      mk_zero_iff.mpr hx
  obtain ⟨k, c, z, he, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hz
  choose s hs using fun i j => Ideal.Quotient.mk_surjective (c i j)
  choose y hy using fun j => Ideal.Quotient.mk_surjective (z j)
  have herr (i) : f a ∣ x i - ∑ j, f (s i j) * y j := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq]
    refine (he i).trans ?_
    simp only [← hs, ← hy, RingHom.smul_toAlgebra, reduction_mk, map_sum, map_mul]
  choose w hw using herr
  refine ⟨Fin k ⊕ ι, inferInstance, fun i => Sum.elim (s i) (fun j => if i = j then a else 0),
    Sum.elim y w, ?_, ?_⟩
  · intro i
    rw [Fintype.sum_sum_type]
    simpa [apply_ite f, ite_mul, add_comm] using (sub_eq_iff_eq_add.mp (hw i))
  · rintro (j | j)
    · rw [← mk_zero_iff, map_sum]
      simpa only [Sum.elim_inl, map_mul, hs] using hc j
    · simp [mul_ite]

private theorem flat_of_splits {f : R →+* D} {a : R} (h : Splits f a) :
    (reduction f a).Flat := by
  let _ := (reduction f a).toAlgebra
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l c z hz
  choose r hr using fun i => Ideal.Quotient.mk_surjective (c i)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (z i)
  have hd : f a ∣ ∑ i, f (r i) * x i := by
    rw [← mk_zero_iff]
    simpa only [← hr, ← hx, RingHom.smul_toAlgebra, reduction_mk, map_sum, map_mul] using hz
  obtain ⟨κ, _, s, y, he, hs⟩ := h r x hd
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i j => Ideal.Quotient.mk _ (s i (e j)),
    fun j => Ideal.Quotient.mk _ (y (e j)), ?_, ?_⟩
  · intro i
    rw [← hx, he, map_sum]
    simp only [RingHom.smul_toAlgebra, reduction_mk, map_mul]
    exact (e.sum_comp fun j => Ideal.Quotient.mk (span {f a}) (f (s i j)) *
      Ideal.Quotient.mk _ (y j)).symm
  · intro j
    simpa only [map_sum, map_mul, hr] using mk_zero_iff.mpr (hs (e j))

private theorem sum_substitute {S ι κ : Type} [CommRing S] [Fintype ι] [Fintype κ]
    (r : ι → S) (s : ι → κ → S) (y : κ → S) :
    ∑ i, r i * ∑ j, s i j * y j = ∑ j, (∑ i, r i * s i j) * y j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem splits_mul {f : R →+* D} {a b : R} (ha : IsRegular (f a))
    (h : Splits f a) (hb : Splits f b) : Splits f (a * b) := by
  intro ι _ r x hx
  rw [map_mul] at hx
  obtain ⟨κ, _, s, y, he, hs⟩ := h r x (dvd_trans (dvd_mul_right ..) hx)
  choose c hc using hs
  have hd : f b ∣ ∑ j, f (c j) * y j := by
    obtain ⟨d, hd⟩ := hx
    refine ⟨d, ha.left ?_⟩
    simp only [he, sum_substitute, ← map_mul, ← map_sum, hc] at hd
    simpa only [map_mul, mul_assoc, ← Finset.mul_sum] using hd
  obtain ⟨ν, _, u, z, hu, hv⟩ := hb c y hd
  refine ⟨ν, inferInstance, fun i k => ∑ j, s i j * u j k, z, ?_, ?_⟩
  · intro i
    rw [he]
    simp only [hu, map_sum, map_mul, sum_substitute]
  · intro k
    rw [sum_substitute]
    simp only [hc, mul_assoc, ← Finset.mul_sum]
    exact mul_dvd_mul_left _ (hv k)

end Relations

section Primes

private theorem over_quotient (a : R) (P : PrimeSpectrum R) :
    P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (span {a}))) ↔ a ∈ P.asIdeal := by
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, mk_ker,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, span_singleton_le_iff_mem]

private theorem reduction_surjective_iff (f : R →+* D) (a : R) :
    Function.Surjective (PrimeSpectrum.comap (reduction f a)) ↔
      ∀ P : PrimeSpectrum R, a ∈ P.asIdeal → ∃ Q, PrimeSpectrum.comap f Q = P := by
  constructor
  · intro h P ha
    obtain ⟨U, rfl⟩ := (over_quotient a P).mpr ha
    obtain ⟨V, rfl⟩ := h U
    exact ⟨PrimeSpectrum.comap (Ideal.Quotient.mk _) V, rfl⟩
  · intro h U
    obtain ⟨Q, hQ⟩ := h _ ((over_quotient a _).mp ⟨U, rfl⟩)
    have hm : f a ∈ Q.asIdeal := by
      change a ∈ (PrimeSpectrum.comap f Q).asIdeal
      rw [hQ]
      exact (over_quotient a _).mp ⟨U, rfl⟩
    obtain ⟨V, rfl⟩ := (over_quotient (f a) Q).mpr hm
    exact ⟨V, PrimeSpectrum.comap_injective_of_surjective _
      Ideal.Quotient.mk_surjective hQ⟩

end Primes

/-- Faithful flatness lifts through all positive powers of a principal ideal.
Only regularity in the target is needed for cancellation. -/
theorem faithfullyFlat_pow {f : R →+* D} {a : R} (ha : IsRegular (f a))
    (h : (reduction f a).FaithfullyFlat) (m : ℕ) (hm : 1 ≤ m) :
    (reduction f (a ^ m)).FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective, reduction_surjective_iff] at h ⊢
  refine ⟨flat_of_splits ?_, fun P hp => h.2 P (P.isPrime.mem_of_pow_mem m hp)⟩
  induction m, hm using Nat.le_induction with
  | base => rw [pow_one]; exact splits_of_flat h.1
  | succ m _ ih =>
    rw [pow_succ']
    exact splits_mul ha (splits_of_flat h.1) ih

section Perfection

variable (p : ℕ) [hp : Fact p.Prime] [CharP D p]

local notation "ιD" => PerfectClosure.of D p
local notation "E" => PerfectClosure D p

private theorem descends (x : E) : ∃ n : ℕ, ∃ y : D, x ^ p ^ n = ιD y := by
  obtain ⟨⟨n, y⟩, rfl⟩ := PerfectClosure.mk_surjective D p x
  exact ⟨n, y, by simpa only [← coe_iterateFrobenius, iterateFrobenius_def] using
    PerfectClosure.iterate_frobenius_mk D p n y⟩

private theorem equality_descends {x y : D} (h : ιD x = ιD y) :
    ∃ n : ℕ, x ^ p ^ n = y ^ p ^ n := by
  simpa only [PerfectClosure.of_apply, PerfectClosure.mk_eq_iff, zero_add,
    ← coe_iterateFrobenius, iterateFrobenius_def] using h

private theorem family_descends {ι : Type} [Fintype ι] (x : ι → E) :
    ∃ (n : ℕ) (y : ι → D), ∀ i, x i ^ p ^ n = ιD (y i) := by
  choose m z hz using fun i => descends p (x i)
  let n := Finset.univ.sup m
  refine ⟨n, fun i => z i ^ p ^ (n - m i), fun i => ?_⟩
  have hi : m i ≤ n := Finset.le_sup (Finset.mem_univ i)
  rw [map_pow, ← hz, ← pow_mul, ← pow_add, Nat.add_sub_of_le hi]

private theorem spec_perfectClosure :
    Function.Surjective (PrimeSpectrum.comap ιD) := by
  let _ := (ιD).toAlgebra
  have : Algebra.IsIntegral D E := by
    constructor
    intro x
    obtain ⟨n, y, hy⟩ := descends p x
    apply IsIntegral.of_pow (pow_pos hp.out.pos n)
    rw [hy, ← RingHom.algebraMap_toAlgebra ιD]
    exact isIntegral_algebraMap
  intro P
  have hk : (⊥ : Ideal E).under D ≤ P.asIdeal := by
    intro x hx
    have he : ιD x = ιD 0 := (show ιD x = 0 from hx).trans (map_zero _).symm
    obtain ⟨n, hn⟩ := equality_descends p he
    rw [zero_pow (pow_pos hp.out.pos n).ne'] at hn
    exact P.isPrime.mem_of_pow_mem _ (hn.symm ▸ P.asIdeal.zero_mem)
  obtain ⟨Q, _, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal ⊥ hk
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext he⟩

/-- A regular element stays regular under perfection, even for nonreduced rings. -/
theorem isRegular_perfectClosure {a : D} (ha : IsRegular a) : IsRegular (ιD a) := by
  rw [Commute.isRegular_iff (mul_comm _), isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  obtain ⟨n, y, hy⟩ := descends p x
  have he : ιD (a ^ p ^ n * y) = ιD 0 := by
    rw [map_mul, map_pow, ← hy, ← mul_pow, hx, map_zero, zero_pow (pow_pos hp.out.pos n).ne']
  obtain ⟨m, hm⟩ := equality_descends p he
  rw [mul_pow, zero_pow (pow_pos hp.out.pos m).ne'] at hm
  have hz := isLeftRegular_iff_right_eq_zero_of_mul.mp
    ((ha.pow (p ^ n)).pow (p ^ m)).left _ hm
  apply (iterateFrobeniusEquiv E p n).injective
  rw [iterateFrobeniusEquiv_def, hy, map_zero]
  apply (iterateFrobeniusEquiv E p m).injective
  rw [iterateFrobeniusEquiv_def, ← map_pow, hz, map_zero, map_zero]

private theorem sum_pow {S ι : Type} [CommRing S] [CharP S p] [Fintype ι]
    (x : ι → S) (n : ℕ) : (∑ i, x i) ^ p ^ n = ∑ i, x i ^ p ^ n :=
  map_sum (iterateFrobenius S p n) x Finset.univ

/-- Move the elements, the witness of divisibility, and the equality to
a common stage. The last move allows nilpotents in the original algebra. -/
private theorem relation_descends {ι : Type} [Fintype ι] (r : ι → D) (x : ι → E) (a : D)
    (h : ιD a ∣ ∑ i, ιD (r i) * x i) :
    ∃ (n : ℕ) (y : ι → D), (∀ i, x i ^ p ^ n = ιD (y i)) ∧
      a ^ p ^ n ∣ ∑ i, r i ^ p ^ n * y i := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨n, z, hz⟩ := family_descends p (Option.elim · w x)
  have hy (i) : x i ^ p ^ n = ιD (z (some i)) := hz (some i)
  have hd : w ^ p ^ n = ιD (z none) := hz none
  have he : ιD (∑ i, r i ^ p ^ n * z (some i)) = ιD (a ^ p ^ n * z none) := by
    simp only [map_sum, map_mul, map_pow, ← hy, ← hd, ← mul_pow, ← sum_pow, hw]
  obtain ⟨m, hm⟩ := equality_descends p he
  refine ⟨n + m, fun i => z (some i) ^ p ^ m, fun i => ?_, z none ^ p ^ m, ?_⟩
  · rw [pow_add, pow_mul, hy, map_pow]
  · simpa only [sum_pow, mul_pow, pow_add, pow_mul] using hm

variable [CharP R p] [PerfectRing R p]

private theorem splits_perfectClosure {f : R →+* D} {a : R} (ha : IsRegular (f a))
    (h : (reduction f a).FaithfullyFlat) : Splits ((ιD).comp f) a := by
  intro ι _ r x hx
  obtain ⟨n, y, hy, hd⟩ := relation_descends p (fun i => f (r i)) x (f a) hx
  have hf := (faithfullyFlat_pow ha h (p ^ n) (pow_pos hp.out.pos n)).flat
  obtain ⟨κ, _, s, z, hs, hz⟩ := splits_of_flat hf (fun i => r i ^ p ^ n) y
    (by simpa only [map_pow] using hd)
  let e := iterateFrobeniusEquiv R p n
  let u := iterateFrobeniusEquiv E p n
  refine ⟨κ, inferInstance, fun i j => e.symm (s i j), fun j => u.symm (ιD (z j)), ?_, ?_⟩
  · intro i
    apply u.injective
    have hc (t : R) : u (((ιD).comp f) (e.symm t)) = ιD (f t) := by
      rw [iterateFrobeniusEquiv_def, ← map_pow,
        ← iterateFrobeniusEquiv_def R p n, RingEquiv.apply_symm_apply]
      rfl
    rw [map_sum]
    simp only [map_mul, hc, RingEquiv.apply_symm_apply]
    rw [iterateFrobeniusEquiv_def, hy, hs, map_sum]
    simp only [map_mul]
  · intro j
    have he := map_dvd e.symm (hz j)
    simpa only [← iterateFrobeniusEquiv_def R p n, map_sum, map_mul, e,
      RingEquiv.symm_apply_apply] using he

/-- For a perfect base the mod-`a` map to the perfection is faithfully flat.
At stage `n` the scalar map is twisted by the `n`-fold Frobenius. -/
theorem faithfullyFlat_perfectClosure {f : R →+* D} {a : R} (ha : IsRegular (f a))
    (h : (reduction f a).FaithfullyFlat) :
    (reduction ((ιD).comp f) a).FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨flat_of_splits (splits_perfectClosure p ha h), (reduction_surjective_iff _ _).mpr ?_⟩
  intro P hpP
  obtain ⟨Q, hQ⟩ := (reduction_surjective_iff f a).mp
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2 P hpP
  obtain ⟨V, rfl⟩ := spec_perfectClosure (D := D) p Q
  exact ⟨V, hQ⟩

end Perfection

section Completion

open AdicCompletion

/-- Completing at a principal ideal does not change the residue ring. -/
theorem bijective_reduction_completion (a : R) :
    Function.Bijective (reduction (algebraMap R (AdicCompletion (span {a}) R)) a) := by
  let I := span {a}
  let g := algebraMap R (AdicCompletion I R)
  have hk : RingHom.ker (evalOneₐ I).toRingHom = span {g a} := by
    rw [ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton a)]
    exact (Ideal.map_span g {a}).trans (by rw [Set.image_singleton])
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [reduction_mk, reduction_mk, Ideal.Quotient.eq, ← hk, RingHom.mem_ker,
      map_sub, sub_eq_zero] at h
    exact h
  · intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalOneₐ I z)
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [reduction_mk, Ideal.Quotient.eq, ← hk, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hx

/-- Regularity in the completion follows by cancelling at level `n + 1`
before projecting to level `n`. -/
theorem isRegular_completion {a : R} (ha : IsRegular a) :
    IsRegular (algebraMap R (AdicCompletion (span {a}) R) a) := by
  rw [Commute.isRegular_iff (mul_comm _), isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  apply ext_evalₐ
  intro n
  have hs := congrArg (evalₐ (span {a}) (n + 1)) hx
  rw [map_mul, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, evalₐ_mk,
    ← map_mul, _root_.map_zero, Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow,
    mem_span_singleton, pow_succ'] at hs
  obtain ⟨b, hb⟩ := hs
  rw [evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk _ (Nat.le_succ n), _root_.map_zero,
    Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]
  rw [mul_assoc] at hb
  exact ⟨b, ha.left hb⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p] [PerfectRing R p]

private theorem roots_congruent (a : R) (n : ℕ) {x y : R}
    (h : Ideal.Quotient.mk (span {a} ^ (n * p)) x = Ideal.Quotient.mk _ y) :
    Ideal.Quotient.mk (span {a} ^ n) ((frobeniusEquiv R p).symm x) =
      Ideal.Quotient.mk _ ((frobeniusEquiv R p).symm y) := by
  rw [Ideal.Quotient.eq, span_singleton_pow, mem_span_singleton, pow_mul] at h
  rw [Ideal.Quotient.eq, span_singleton_pow, mem_span_singleton]
  simpa only [map_sub, frobeniusEquiv_symm_pow] using map_dvd (frobeniusEquiv R p).symm h

private theorem completion_pow_injective (a : R) :
    Function.Injective (fun x : AdicCompletion (span {a}) R => x ^ p) := by
  intro x y h
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective _ _ y
  apply ext_evalₐ
  intro n
  have he := congrArg (evalₐ (span {a}) (n * p)) h
  rw [map_pow, map_pow, evalₐ_mk, evalₐ_mk, ← map_pow, ← map_pow] at he
  have hn := Nat.le_mul_of_pos_right n hp.out.pos
  simpa only [frobeniusEquiv_symm_pow, AdicCompletion.Ideal.mk_eq_mk _ hn, evalₐ_mk] using
    roots_congruent p a n he

private theorem completion_pow_surjective (a : R) :
    Function.Surjective (fun x : AdicCompletion (span {a}) R => x ^ p) := by
  intro x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  let t : AdicCauchySequence (span {a}) R :=
    ⟨fun n => (frobeniusEquiv R p).symm (s.val (n * p)), by
      intro m n h
      rw [SModEq.sub_mem]
      have he := roots_congruent p a m
        (AdicCompletion.Ideal.mk_eq_mk _ (Nat.mul_le_mul_right p h) s).symm
      simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp he⟩
  refine ⟨AdicCompletion.mk _ _ t, ext_evalₐ fun n => ?_⟩
  have he : (t.val n) ^ p = s.val (n * p) := frobenius_apply_frobeniusEquiv_symm R p _
  rw [map_pow, evalₐ_mk, evalₐ_mk, ← map_pow, he]
  exact AdicCompletion.Ideal.mk_eq_mk _ (Nat.le_mul_of_pos_right n hp.out.pos) s

/-- The completion of a perfect ring at a principal ideal is perfect.
At precision `n` take roots of representatives at precision `n * p`. -/
theorem perfectRing_completion (a : R) : PerfectRing (AdicCompletion (span {a}) R) p :=
  ⟨completion_pow_injective p a, completion_pow_surjective p a⟩

end Completion

/-- Completion of the target preserves faithful flatness on the residue rings. -/
theorem faithfullyFlat_completion {f : R →+* D} {a : R}
    (h : (reduction f a).FaithfullyFlat) :
    (reduction ((algebraMap D (AdicCompletion (span {f a}) D)).comp f) a).FaithfullyFlat := by
  let g := algebraMap D (AdicCompletion (span {f a}) D)
  have he : reduction (g.comp f) a = (reduction g (f a)).comp (reduction f a) := by
    ext x
    rfl
  rw [he]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h
    (.of_bijective (bijective_reduction_completion (f a)))

/-- The completed perfection is perfect, the parameter remains regular, and the
map on principal quotients is faithfully flat. -/
theorem completed_perfection (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
    [CharP D p] {f : R →+* D} {a : R} (ha : IsRegular (f a))
    (h : (reduction f a).FaithfullyFlat) :
    let g := (PerfectClosure.of D p).comp f
    let C := AdicCompletion (span {g a}) (PerfectClosure D p)
    let u := (algebraMap (PerfectClosure D p) C).comp g
    PerfectRing C p ∧ IsRegular (u a) ∧ (reduction u a).FaithfullyFlat :=
  ⟨perfectRing_completion p _, isRegular_completion (isRegular_perfectClosure p ha),
    faithfullyFlat_completion (faithfullyFlat_perfectClosure p ha h)⟩

end Masullo.Foundations.PrismaticSite.AOmega.Andre
