module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Plus_Imports

/-!
# The Huber pair at infinite Kummer level

Paper: Complete, I.3.5.3.1, p. 102, via BS 17.2. Inverting p in the
integral closure gives the generic colimit. The completion of the closure
is still integrally closed after inverting p. We use the coefficient
approximation argument of Huber, Lemma 2.4.3(iv), with divisibility
in the adic completion in place of topological closure.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Approximation

variable {R L T : Type} [CommRing R] [CommRing L] [CommRing T] [Algebra R L]

private theorem perturb [IsIntegrallyClosedIn R L] (u : L →+* T) (G : Subring T)
    (pull : ∀ x, u x ∈ G → x ∈ (algebraMap R L).range)
    (close : ∀ y ∈ G, ∀ z : T, ∃ a : R, (u (algebraMap R L a) - y) * z ∈ G)
    (x : L) (hx : IsIntegral G (u x)) : x ∈ (algebraMap R L).range := by
  obtain ⟨n, c, hc, he⟩ := isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mp hx
  choose! d hd using fun i (h : i < n+1) => close (c i) (hc i h) (u x ^ i)
  let e := x ^ (n+1) + ∑ i ∈ Finset.range (n+1), algebraMap R L (d i) * x ^ i
  have eq : u e = ∑ i ∈ Finset.range (n+1), (u (algebraMap R L (d i)) - c i) * u x ^ i := by
    simp only [e, map_add, map_pow, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left he, sub_eq_add_neg, add_comm]
  obtain ⟨a, ha⟩ := pull e (eq.symm ▸ G.sum_mem fun i hi => hd i (Finset.mem_range.mp hi))
  apply (IsIntegrallyClosedIn.isIntegral_iff (R := R)).mp
  refine isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mpr
    ⟨n, fun i => Nat.casesOn i (d 0 - a) fun j => d (j+1), ?_⟩
  rw [Finset.sum_range_succ']
  change x ^ (n+1) + ((∑ i ∈ Finset.range n, d (i+1) • x ^ (i+1)) + (d 0 - a) • x ^ 0) = 0
  simp only [Algebra.smul_def, map_sub, ha, e, Finset.sum_range_succ', pow_zero, mul_one]
  ring

variable (p : ℕ) [Fact p.Prime] [IsLocalization.Away (p : R) L]
local notation "B" => PComp(p, R)
local notation "D" => GenericRing p B
local notation "j" => algebraMap R B
local notation "i" => algebraMap R L
local notation "k" => algebraMap B D
local notation "f" => localMap p L D j

private theorem pullback_range (hr : (p : R) ∈ R⁰) (x : L) (hx : f x ∈ (k).range) :
    x ∈ (i).range := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : R) x
  have h := congrArg f ha
  rw [map_mul, ← hb, map_pow, localMap_apply, localMap_apply, map_natCast j,
    ← map_pow, ← map_mul, (away_injective D (completion_regular hr)).eq_iff] at h
  obtain ⟨v, hv⟩ := (KummerTorus.dvd_iff p n a).mp (by rw [← h]; exact dvd_mul_left _ _)
  refine ⟨v, ((IsLocalization.Away.algebraMap_isUnit (S := L) (p : R)).pow n).mul_left_inj.mp ?_⟩
  rw [ha, hv, map_mul, map_pow, mul_comm]

private theorem close_coeff (y : D) (hy : y ∈ (k).range) (z : D) :
    ∃ a : R, (f (i a) - y) * z ∈ (k).range := by
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : B) z
  obtain ⟨a, v, hv⟩ := approx p n b
  refine ⟨a, -(v * w), ?_⟩
  rw [localMap_apply, ← map_sub, ← neg_sub, hv, map_neg, map_neg, map_mul, map_mul, map_pow,
    ← hw]
  ring

private theorem plus_range [IsIntegrallyClosedIn R L] (hr : (p : R) ∈ R⁰) :
    (GenericRing.pair p B).plus = (k).range := by
  apply le_antisymm
  · intro x hx
    change IsIntegral (GenericRing.presentation p B).ringOfDefinition x at hx
    rw [GenericRing.presentation_ring] at hx
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) x
    obtain ⟨a, v, hv⟩ := approx p n b
    let l := ((IsLocalization.Away.algebraMap_isUnit (S := L) (p : R)).pow n).unit
    let y := i a * (↑l⁻¹ : L)
    have hy : y * i (p : R) ^ n = i a := by
      change _ * (l : L) = _
      rw [show y = i a * (↑l⁻¹ : L) from rfl, mul_assoc, Units.inv_mul, mul_one]
    have hy' : f y = x - k v := by
      apply ((IsLocalization.Away.algebraMap_isUnit (S := D) (p : B)).pow n).mul_left_inj.mp
      have e := congrArg f hy
      rw [map_mul, map_pow, localMap_apply, localMap_apply, map_natCast j] at e
      rw [e, sub_mul, hb, mul_comm (k v), ← map_pow, ← map_mul, ← map_sub]
      exact congrArg k (by rw [← hv, sub_sub_cancel])
    have h := perturb f (k).range (pullback_range p hr) (close_coeff p) y
    rw [hy'] at h
    obtain ⟨d, hd⟩ := h (hx.sub (isIntegral_algebraMap (x := (⟨k v, v, rfl⟩ : (k).range))))
    refine ⟨j d + v, ?_⟩
    rw [map_add, ← localMap_apply p L D j, hd, hy', sub_add_cancel]
  · rintro _ ⟨a, rfl⟩
    exact GenericRing.map_mem p B a

end Approximation

section Kummer

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "L" => GenericLimit c b U
local notation "R" => (plus c b U)
local notation "B" => Completed c b U
local notation "D" => GenericRing q B

/-- The integral elements in the enlarged generic limit recover it on inverting p. -/
theorem kummer_away : IsLocalization.Away (q : R) L := by
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    exact prime_unit c b U
  · intro z
    obtain ⟨n, y, rfl⟩ := exists_stage c b U z
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (q : Aux(q, c, b, U, n)) y
    refine ⟨k, toPlus c b U n a, ?_⟩
    change _ = (toPlus c b U n a).val
    rw [toPlus_val, modelToK_apply, ← ha, map_mul, map_pow, map_natCast, map_natCast,
      map_natCast]
  · intro x y h
    exact ⟨0, congrArg ((q : R) ^ 0 * ·) (Subtype.ext h)⟩

private theorem plusRegular : (q : R) ∈ R⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply Subtype.ext
  apply (prime_unit c b U).mul_left_eq_zero.mp
  have e := congrArg (algebraMap R L) hx
  rw [map_mul, map_natCast, map_zero] at e
  exact e

theorem kummer_regular : (q : B) ∈ B⁰ := completion_regular (plusRegular c b U)

/-- The plus subring of the completed generic Huber pair is exactly the
image of the completed integral closure, including all the additional units. -/
theorem kummer_plus : (GenericRing.pair q B).plus = (algebraMap B D).range := by
  have := kummer_away c b U
  have : IsIntegrallyClosedIn R L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  exact plus_range («L» := L) q (plusRegular c b U)

/-- The plus functions identified as a ring with the specified completion. -/
def kummerPlusEquiv : B ≃+* (GenericRing.pair q B).plus := by
  let g := (algebraMap B D).codRestrict (GenericRing.pair q B).plus (GenericRing.map_mem q B)
  refine RingEquiv.ofBijective g ⟨fun _ _ e => away_injective D (kummer_regular c b U)
    (congrArg Subtype.val e), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := show x.val ∈ (algebraMap B D).range from kummer_plus c b U ▸ x.property
  exact ⟨y, Subtype.ext hy⟩

theorem kummerPlusEquiv_apply (x : B) :
    (kummerPlusEquiv c b U x).val = algebraMap B D x := by rfl

theorem kummer_perfectoid (h : IsIntegralPerfectoid q B) :
    letI := completeSpace_of_hasBasis (GenericRing.basis q B) (kummer_regular c b U)
    letI := t2Space_of_hasBasis (GenericRing.basis q B) (kummer_regular c b U)
    IsPerfectoidTateRing q D := by
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : 𝒪[c.C]) hp.out.pos
  apply generic_perfectoid (kummer_regular c b U) (toCompleted c b U 0 (base c b U 0 (b a)))
  rw [← map_pow, ← map_pow, ← map_pow, ha, map_natCast, map_natCast, map_natCast]

end Kummer

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "B" => Completed c (coeff c F) (periodUnits c F s)

/-- Paper: Complete, I.3.5.3.1, p. 102. The generic Tate ring of the completed
normalized tower is perfectoid for every finite generating-unit enlargement. -/
theorem period_perfectoid :
    letI := completeSpace_of_hasBasis (GenericRing.basis p.val B)
      (kummer_regular c (coeff c F) (periodUnits c F s))
    letI := t2Space_of_hasBasis (GenericRing.basis p.val B)
      (kummer_regular c (coeff c F) (periodUnits c F s))
    IsPerfectoidTateRing p.val (GenericRing p.val B) :=
  kummer_perfectoid c _ _ (period_isIntegralPerfectoid c F s)

end Masullo.Foundations.PrismaticSite.ProEtale
