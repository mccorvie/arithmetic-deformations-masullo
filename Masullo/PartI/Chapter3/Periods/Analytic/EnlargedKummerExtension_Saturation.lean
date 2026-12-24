module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Descent
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Saturation_Imports

/-!
# The power-bounded ring of the framed Kummer tower

Complete I.3.5.3.1, p. 102, via BMS Lemma 3.21, p. 27.
At precision p the ground model is free over O/p by scalar extension
from the prime field. The finite stages are free over the ground model.
This permits testing divisibility by p coordinatewise. The limit inherits
saturation since every residue has a finite representative and the
transition to the limit is injective at finite precision.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Free

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]

private theorem fiber_zero {K : Type} [Field K] {u : K →+* A} {v : K →+* R}
    {l : A →+* B} {r : R →+* B} (s : Square 0 u v l r)
    (w : ℕ → A) (hw : ∀ a : A, (∀ n, w n * a = 0) → a = 0)
    (x : B) (hx : ∀ n, l (w n) * x = 0) : x = 0 := by
  let := u.toAlgebra
  let := v.toAlgebra
  let := l.toAlgebra
  let := zero_complete B
  let := zero_complete (A ⊗[K] R)
  let t := Square.tensor 0 K A R
  let e : A ⊗[K] R ≃ₐ[A] B := AlgEquiv.ofCommutes (t.equiv s) (t.equiv_left s)
  let a := ((Module.Free.chooseBasis K R).baseChange A).map e.toLinearEquiv
  apply a.forall_coord_eq_zero_iff.mp
  intro i
  apply hw
  intro n
  have h : w n • x = 0 := (Algebra.smul_def _ _).trans (hx n)
  simpa only [map_smul, smul_eq_mul, map_zero] using congrArg (a.coord i) h

private theorem special_fiber {p : ℕ} [Fact p.Prime]
    {l : A →+* B} {r : R →+* B}
    (s : Square p (algebraMap ℤ A) (algebraMap ℤ R) l r)
    (w : ℕ → A) (hw : ∀ a : A, (∀ n, (p : A) ∣ w n * a) → (p : A) ∣ a)
    (x : B) (hx : ∀ n, (p : B) ∣ l (w n) * x) : (p : B) ∣ x := by
  let e : ModK(p, 1, ℤ) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq (by rw [pow_one])).trans (Int.quotientSpanNatEquivZMod p)
  let a := Ideal.Quotient.mk (span {(p : A) ^ 1})
  let b := Ideal.Quotient.mk (span {(p : B) ^ 1})
  have h (y : ModK(p, 1, A)) (hy : ∀ n, a (w n) * y = 0) : y = 0 := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [mem_span_singleton, pow_one]
    apply hw
    intro n
    have hz : a (w n * z) = 0 := by rw [map_mul]; exact hy n
    simpa only [mem_span_singleton, pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hb : b x = 0 := by
    apply fiber_zero ((s.modulo 1).reindex e (RingEquiv.refl _)) (fun n => a (w n)) h
    intro n
    change modMap p 1 l (Ideal.Quotient.mk _ (w n)) * Ideal.Quotient.mk _ x = 0
    rw [modMap_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, pow_one]
    exact hx n
  simpa only [mem_span_singleton, pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hb

private theorem free_saturation [Algebra A B] {ι : Type} [Fintype ι]
    (a : Module.Basis ι A B) (p : ℕ) (w : ℕ → A)
    (hw : ∀ z : A, (∀ n, (p : A) ∣ w n * z) → (p : A) ∣ z)
    (x : B) (hx : ∀ n, (p : B) ∣ algebraMap A B (w n) * x) : (p : B) ∣ x := by
  rw [← a.sum_repr x]
  apply Finset.dvd_sum
  intro i _
  have hd : (p : A) ∣ a.coord i x := by
    apply hw
    intro n
    obtain ⟨y,hy⟩ := hx n
    have h : w n • x = (p : A) • y := by rw [Algebra.smul_def, Algebra.smul_def, map_natCast, hy]
    exact ⟨a.coord i y, by simpa only [map_smul, smul_eq_mul] using congrArg (a.coord i) h⟩
  have h : (p : A) ∣ a.repr x i := hd
  rw [Algebra.smul_def]
  apply dvd_mul_of_dvd_left
  simpa only [map_natCast] using map_dvd (algebraMap A B) h

end Free

section Valuation

private theorem norm_test {p : ℕ} [hp : Fact p.Prime] {r a : ℝ} (hr : 0 < r)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (he : ∀ n, w n ^ (p ^ n) = r)
    (h : ∀ n, w n * a ≤ r) : a ≤ r := by
  by_contra! ha
  have ha' := hr.trans ha
  have h1 := (div_lt_one ha').mpr ha
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr h1
  have hs := pow_le_pow_left₀ (hw n) ((le_div_iff₀ ha').mpr (h n)) (p ^ n)
  rw [he] at hs
  exact hn.not_ge (hs.trans (pow_le_pow_of_le_one (div_nonneg hr.le ha'.le)
    h1.le (Nat.lt_pow_self hp.out.one_lt).le))

private theorem dvd_norm {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (x : 𝒪[K]) : (p : 𝒪[K]) ∣ x ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ := by
  rw [(Valuation.integer.integers (NormedField.valuation (K := K))).dvd_iff_le,
    map_natCast (algebraMap (NormedField.valuation (K := K)).integer K)]
  rfl

end Valuation

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" n:max => Stage(q, c, d, g, n)
local notation "B" => Limit(q, c, d, g)
local notation "a₀" => RingHom.comp (toric q (stageMap c d 0) g)
  (algebraMap O Torus(q, O, stage q d 0))

section

private theorem coefficients (w : ℕ → O) (hw : ∀ n, w n ^ (q ^ n) = q)
    (x : O) (h : ∀ n, (q : O) ∣ w n * x) : (q : O) ∣ x := by
  rw [dvd_norm]
  apply norm_test (p := q) (prime_norm c).1 (fun n => ‖(w n : c.C)‖) (fun _ => norm_nonneg _)
  · intro n
    rw [← norm_pow, ← Subring.coe_pow, hw, Subring.coe_natCast]
  · intro n
    have ht := (dvd_norm q _).mp (h n)
    rwa [Subring.coe_mul, norm_mul] at ht

private theorem finite_saturation (w : ℕ → O) (hw : ∀ n, w n ^ (q ^ n) = q)
    (m : ℕ) (x : X m) (hx : ∀ n, (q : X m) ∣ step c d g (Nat.zero_le m) (a₀ (w n)) * x) :
    (q : X m) ∣ x := by
  let := (step c d g (Nat.zero_le m)).toAlgebra
  let := Fintype.ofFinite (Fin d → ZMod (q ^ m))
  exact free_saturation (stageBasis c d g m) q (fun n => a₀ (w n))
    (special_fiber (zeroSquare c d g) w (coefficients c w hw)) x hx

end

/-- Saturation under the coefficient roots at the first precision. -/
theorem frame_saturated (hg : g.Etale) (w : ℕ → O) (hw : ∀ n, w n ^ (q ^ n) = q)
    (x : B) (h : ∀ n, (q : B) ∣ intoLimit c d g 0 (a₀ (w n)) * x) : (q : B) ∣ x := by
  obtain ⟨m,y,hy⟩ := frameApprox c d g 1 x
  rw [pow_one] at hy
  have hd : (q : X m) ∣ y := by
    apply finite_saturation c d g w hw
    intro n
    rw [← pow_one (q : X m)]
    apply into_dvd c d g hg
    rw [map_mul, into_step, pow_one]
    have hz := dvd_mul_of_dvd_right hy (intoLimit c d g 0 (a₀ (w n)))
    rw [mul_sub] at hz
    simpa only [sub_sub_cancel] using dvd_sub (h n) hz
  have h' := map_dvd (intoLimit c d g m) hd
  rw [map_natCast] at h'
  simpa only [sub_add_cancel] using dvd_add hy h'

section

variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A]
  [IsAdicComplete (span {(l : A)}) A] [IsIntegralPerfectoid l A]

/-- The relative Frobenius test at a p-th root of p iterated p times
gives the divisibility test for p itself. -/
private theorem prime_test (hr : (l : A) ∈ A⁰) (a : A) (ha : a ^ l = l)
    (x : A) (hx : (l : A) ^ l ∣ x ^ l) : (l : A) ∣ x := by
  have : IsAdicComplete (span {a} ^ l) A := by
    rw [span_singleton_pow, ha]
    infer_instance
  have : IsAdicComplete (span {a}) A := .of_pow hl.out.ne_zero
  have hi := (frobeniusModPow_injective_iff (dvd_of_eq ha)).mp
    (IsIntegralPerfectoid.frobeniusModPow_injective (dvd_of_eq ha))
  have h (k : ℕ) (z : A) (hz : (l : A) ^ k ∣ z ^ l) : a ^ k ∣ z := by
    induction k generalizing z with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      rw [pow_succ'] at hz
      obtain ⟨y, rfl⟩ := hi z ((dvd_of_eq ha).trans ((dvd_mul_right _ _).trans hz))
      rw [mul_pow, ha] at hz
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih y ((dvd_cancel_left_mem_nonZeroDivisors hr).mp hz))
  simpa only [ha] using h l x hx

private theorem saturated_range (hr : (l : A) ∈ A⁰) (w : ℕ → A) (h₀ : w 0 = l)
    (hs : ∀ y : A, (∀ n, (l : A) ∣ w n * y) → (l : A) ∣ y)
    (x : GenericRing l A)
    (hx : ∀ n, algebraMap A _ (w n) * x ∈ (algebraMap A (GenericRing l A)).range) :
    x ∈ (algebraMap A (GenericRing l A)).range := by
  obtain ⟨y,hy⟩ := hx 0
  rw [h₀] at hy
  have h : (l : A) ∣ y := by
    apply hs
    intro n
    obtain ⟨z,hz⟩ := hx n
    refine ⟨z, away_injective (GenericRing l A) hr ?_⟩
    rw [map_mul, map_mul, hy, hz, mul_left_comm]
  obtain ⟨z,rfl⟩ := h
  refine ⟨z, (IsLocalization.Away.algebraMap_isUnit (S := GenericRing l A) (l : A)).mul_right_inj.mp ?_⟩
  rwa [← map_mul]

/-- BMS Lemma 3.21 applied with the compatible coefficient roots. -/
private theorem bounded_iff (hr : (l : A) ∈ A⁰) (w : ℕ → A) (h₀ : w 0 = l)
    (hw : ∀ n, w (n+1) ^ l = w n)
    (hs : ∀ y : A, (∀ n, (l : A) ∣ w n * y) → (l : A) ∣ y)
    (x : GenericRing l A) :
    IsPowerBounded x ↔ x ∈ (algebraMap A (GenericRing l A)).range := by
  refine ⟨fun hx => ?_, ?_⟩
  · rcases subsingleton_or_nontrivial A with ht | ht
    · have : Subsingleton (GenericRing l A) := (algebraMap A _).codomain_trivial
      exact ⟨0, Subsingleton.elim _ _⟩
    have : Fact ¬ IsUnit (l : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    have ha := (hw 0).trans h₀
    have h := (isPowerBounded_iff_forall_untilt_mul_mem_range (GenericRing.basis l A)
      hr (prime_test hr (w 1) ha)
      (Associated.of_eq (h₀.symm.trans (PreTilt.untilt_ofRoots w hw).symm))).mp hx
    exact saturated_range hr w h₀ hs x fun n => by
      simpa only [PreTilt.untilt_iterate_ofRoots] using h n
  · rintro ⟨a,rfl⟩
    exact (GenericRing.pair l A).isRingOfIntegralElements.isPowerBounded_of_mem
      (GenericRing.map_mem l A a)

end

local notation "G" => GenericRing q B

/-- Paper: BMS Lemma 3.21, p. 27, specialized to the framed étale tower.
Saturation removes the fractional powers of the pseudo-uniformizer. -/
theorem frame_powerBounded (hg : g.Etale) (x : G) :
    IsPowerBounded x ↔ x ∈ (algebraMap B G).range := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨t,ht⟩ := PreTilt.untilt_surjective (p := q) (A := O)
    (fun y => IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos) (q : O)
  let w : ℕ → O := fun n => (((frobeniusEquiv (PreTilt O q) q).symm^[n]) t).untilt
  have hw (n : ℕ) : w n ^ (q ^ n) = q :=
    (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow t n).trans ht
  let a := (intoLimit c d g 0).comp a₀
  have := integral c d g hg
  apply bounded_iff (limitRegular c d g hg) (fun n => a (w n)) _ _
    (frame_saturated c d g hg w hw) x
  · rw [show w 0 = q from ht, map_natCast]
  · intro n
    rw [← map_pow, show w (n+1) ^ q = w n from
      PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow t n]

/-- The framed model maps onto the entire power-bounded subring. -/
theorem frame_range (hg : g.Etale) : (algebraMap B G).range = powerBoundedSubring G :=
  SetLike.ext fun x => (frame_powerBounded c d g hg x).symm.trans mem_powerBoundedSubring.symm

/-- The integral closure defining the Huber plus ring coincides with the
model image and with the power-bounded ring on the framed tower. -/
theorem frame_plus (hg : g.Etale) :
    (GenericRing.pair q B).plus = powerBoundedSubring G := by
  refine le_antisymm (GenericRing.pair q B).isRingOfIntegralElements.le_powerBoundedSubring ?_
  rw [← frame_range c d g hg, ← GenericRing.presentation_ring]
  exact GenericRing.presentation_le q B

end Masullo.Foundations.PrismaticSite.EnlargedKummer
