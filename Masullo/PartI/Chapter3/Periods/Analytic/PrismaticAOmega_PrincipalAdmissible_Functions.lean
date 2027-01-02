module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Tables
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Powers
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed
import TauCeti.RingTheory.IntegralClosure.PowRelation
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Integral.Completion
import TauCeti.Algebra.Ring.NonZeroDivisors

/-!
# Perfectoid rings of locally constant functions

Paper: BMS Lemma 5.5, p. 46, and Proposition 9.14, pp. 77–80. Let `B` be the ring of locally constant
functions from a space `T` to a ring `A` and let `A → W` be an injective map to a `p`-torsion free
ring which is integrally closed in `W[1/p]`, such that divisibility by powers of `p` can be tested in
`W`. If Frobenius is surjective on `A/p` and `p` has a `p`-th root in `B`, then the `p`-completion of
`B` is an integral perfectoid ring, its generic fibre is a perfectoid Tate ring and its plus ring is
the completion itself. Both the zero ring and the empty space `T` are allowed.

* `IsTable.dvd`: divisibility is tested on the values.
* `IsTable.closed`: `B` is integrally closed in `B[1/p]`.
* `IsTable.perfectoid`, `IsTable.perfectoidPlus`: the conclusions for the completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open Ideal KummerTorus EtaleKummerTower LocalizedTower TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

section Values

variable {T : Type} [TopologicalSpace T] {A B W : Type} [CommRing A] [CommRing B] [CommRing W]
  {ev : T → B →+* A} {p : ℕ}

/-- Divisibility of a locally constant function by a constant is tested on the values. -/
theorem IsTable.dvd (h : IsTable ev IsLocallyConstant) (a : B) (r : A) (hr : ∀ t, ev t a = r)
    (b : B) (hb : ∀ t, r ∣ ev t b) : a ∣ b := by
  classical
  let d : A → A := fun x => if hx : r ∣ x then hx.choose else 0
  have hd (x : A) (hx : r ∣ x) : x = r * d x := by
    rw [show d x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  obtain ⟨y, hy⟩ := h.fill (fun t => d (ev t b)) ((h.admissible b).comp d)
  refine ⟨y, h.separates _ _ fun t => ?_⟩
  rw [map_mul, hr, hy]
  exact hd _ (hb t)

theorem IsTable.dvd_pow (h : IsTable ev IsLocallyConstant) (n : ℕ) (b : B)
    (hb : ∀ t, (p : A) ^ n ∣ ev t b) : (p : B) ^ n ∣ b :=
  h.dvd _ _ (fun t => by rw [map_pow, map_natCast]) b hb

theorem IsTable.regular (h : IsTable ev IsLocallyConstant) (e : A →+* W)
    (he : Function.Injective e) (hW : (p : W) ∈ W⁰) : (p : B) ∈ B⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun b hb => h.separates _ _ fun t => he ?_
  have hb' := congrArg (fun x => e (ev t x)) hb
  simp only [map_mul, map_natCast, map_zero] at hb' ⊢
  exact mem_nonZeroDivisors_iff_left.mp hW _ hb'

/-- Every function is a `p`-th power modulo `p` if this holds for the values. -/
theorem IsTable.exists_root (h : IsTable ev IsLocallyConstant)
    (hf : ∀ a : A, ∃ y, (p : A) ∣ a - y ^ p) (b : B) : ∃ y, (p : B) ∣ b - y ^ p := by
  choose r hr using hf
  obtain ⟨y, hy⟩ := h.fill (fun t => r (ev t b)) ((h.admissible b).comp r)
  refine ⟨y, h.dvd _ _ (fun t => map_natCast (ev t) p) _ fun t => ?_⟩
  rw [map_sub, map_pow, hy]
  exact hr _

/-- Integral closedness in the generic fibre is tested on the values. -/
theorem IsTable.closed [Fact p.Prime] (h : IsTable ev IsLocallyConstant) (e : A →+* W)
    (he : Function.Injective e) (hd : ∀ (n : ℕ) (a : A), (p : W) ^ n ∣ e a → (p : A) ^ n ∣ a)
    (hW : (p : W) ∈ W⁰) [IsIntegrallyClosedIn W (GenericRing p W)] :
    IsIntegrallyClosedIn B (GenericRing p B) := by
  refine ⟨away_injective _ (h.regular e he hW), fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) x
    obtain ⟨y, hy⟩ : (p : B) ^ n ∣ b := h.dvd_pow n b fun t => hd n _ (by
      let u := e.comp (ev t)
      let v := localMap p (GenericRing p B) (GenericRing p W) u
      have hv : IsIntegral W (v x) := hx.map_of_comp_eq u v (RingHom.ext fun z =>
        (localMap_apply p (GenericRing p B) (GenericRing p W) u z).symm)
      obtain ⟨w, hw⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := W)).mp hv
      have hb' := congrArg v hb
      rw [map_mul, map_pow, localMap_apply, localMap_apply, map_natCast u, ← hw, ← map_pow,
        ← map_mul, (away_injective (GenericRing p W) hW).eq_iff] at hb'
      exact ⟨w, hb'.symm.trans (mul_comm _ _)⟩)
    refine ⟨y, ((IsLocalization.Away.algebraMap_isUnit (S := GenericRing p B)
      (p : B)).pow n).mul_left_inj.mp ?_⟩
    rw [hb, hy, map_mul, map_pow, mul_comm]
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

end Values

section Completion

variable {l : ℕ} [hl : Fact l.Prime] {B : Type} [CommRing B]

private theorem completion_perfectoid (hB : (l : B) ∈ B⁰) [IsIntegrallyClosedIn B (GenericRing l B)]
    (a : B) (ha : a ^ l = l) (hf : ∀ b : B, ∃ y, (l : B) ∣ b - y ^ l) :
    IsIntegralPerfectoid l PComp(l, B) := by
  have hreg : a ∈ B⁰ := (TauCeti.pow_mem_nonZeroDivisors_iff hl.out.ne_zero).mp (ha.symm ▸ hB)
  have hu : IsUnit (algebraMap B (GenericRing l B) a) := by
    apply (isUnit_pow_iff hl.out.ne_zero).mp
    rw [← map_pow, ha]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hbij : Function.Bijective (frobeniusModPow l (dvd_of_eq ha)) :=
    ⟨frobeniusModPow_injective (B := GenericRing l B) _ hu,
      (frobeniusModPow_surjective_iff _).mpr fun b => by rw [ha]; exact hf b⟩
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hreg (dvd_of_eq ha) hbij
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe (I := span {a})
    (J := span {(l : B)}) ⟨l, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, ha]
  · rw [pow_one, span_singleton_le_span_singleton]
    exact (dvd_pow_self _ hl.out.ne_zero).trans (dvd_of_eq ha)

private theorem completion_plus (hB : (l : B) ∈ B⁰) [IsIntegrallyClosedIn B (GenericRing l B)]
    (a : B) (ha : a ^ l = l) (hf : ∀ b : B, ∃ y, (l : B) ∣ b - y ^ l) :
    PerfectoidPlus l PComp(l, B) := by
  have h₁ := completion_perfectoid hB a ha hf
  have h₂ := KummerTorus.complete l B
  have h₃ := completion_regular hB
  have := closed_completion l hB
  refine ⟨h₁, h₂, h₃, pair_plus_eq l, ?_⟩
  exact generic_perfectoid (p := l) (A := PComp(l, B)) h₃ (algebraMap B PComp(l, B) a)
    (by rw [← map_pow, ha, map_natCast])

end Completion

section Conclusion

variable {T : Type} [TopologicalSpace T] {A B W : Type} [CommRing A] [CommRing B] [CommRing W]
  {ev : T → B →+* A} {p : ℕ} [Fact p.Prime]

/-- Paper: BMS Lemma 5.5, p. 46, and Proposition 9.14, pp. 77–80. The completed ring of locally
constant functions is the plus ring of a perfectoid Tate ring. -/
theorem IsTable.perfectoidPlus (h : IsTable ev IsLocallyConstant) (e : A →+* W)
    (he : Function.Injective e) (hd : ∀ (n : ℕ) (a : A), (p : W) ^ n ∣ e a → (p : A) ^ n ∣ a)
    (hW : (p : W) ∈ W⁰) [IsIntegrallyClosedIn W (GenericRing p W)]
    (hf : ∀ a : A, ∃ y, (p : A) ∣ a - y ^ p) (b : B) (hb : b ^ p = p) :
    PerfectoidPlus p PComp(p, B) :=
  have := h.closed e he hd hW
  completion_plus (h.regular e he hW) b hb (h.exists_root hf)

/-- The completed ring of locally constant functions is integral perfectoid. -/
theorem IsTable.perfectoid (h : IsTable ev IsLocallyConstant) (e : A →+* W)
    (he : Function.Injective e) (hd : ∀ (n : ℕ) (a : A), (p : W) ^ n ∣ e a → (p : A) ^ n ∣ a)
    (hW : (p : W) ∈ W⁰) [IsIntegrallyClosedIn W (GenericRing p W)]
    (hf : ∀ a : A, ∃ y, (p : A) ∣ a - y ^ p) (b : B) (hb : b ^ p = p) :
    IsIntegralPerfectoid p PComp(p, B) := (h.perfectoidPlus e he hd hW hf b hb).1

/-- The locally constant functions with their evaluations. -/
theorem locallyConstant_table (T : Type) [TopologicalSpace T] (A : Type) [CommRing A] :
    IsTable (fun t : T => LocallyConstant.evalRingHom (Y := A) t) IsLocallyConstant where
  separates _ _ h := LocallyConstant.ext h
  admissible x := x.isLocallyConstant
  fill φ hφ := ⟨⟨φ, hφ⟩, fun _ => rfl⟩

end Conclusion

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
