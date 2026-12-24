module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Generic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The p-completed integral closure

BS Theorem 17.2, p. 118. We realize the union of the generic levels by
localizing the union of their integral models. Divisibility by p^k
descends to this union, so intersecting the generic union with the
integer ring at infinity recovers precisely the integral union.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open scoped nonZeroDivisors

section Away

variable (p : ℕ) {A B : Type} [CommRing A] [CommRing B]
  (S T : Type) [CommRing S] [CommRing T] [Algebra A S] [Algebra B T]
  [IsLocalization.Away (p : A) S] [IsLocalization.Away (p : B) T]

/-- Transport along a ring homomorphism after inverting p. -/
def localMap (f : A →+* B) : S →+* T :=
  IsLocalization.Away.lift (p : A) (g := (algebraMap B T).comp f)
    (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem localMap_apply (f : A →+* B) (x : A) :
    localMap p S T f (algebraMap A S x) = algebraMap B T (f x) :=
  IsLocalization.Away.lift_eq _ _ _

theorem localMap_injective (f : A →+* B) (hf : Function.Injective f)
    (hr : (p : B) ∈ B⁰) : Function.Injective (localMap p S T f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj (p : A) x
  have e := congrArg (localMap p S T f) ha
  rw [localMap_apply, map_mul, hx, zero_mul, eq_comm,
    map_eq_zero_iff _ (away_injective T hr), map_eq_zero_iff _ hf] at e
  rw [e, map_zero] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (p : A)).pow k).mul_left_eq_zero.mp ha

private theorem intersection (f : A →+* B)
    (hr : (p : B) ∈ B⁰)
    (hd : ∀ k : ℕ, ∀ x, (p : B) ^ k ∣ f x → (p : A) ^ k ∣ x)
    (z : S) (b : B) (he : algebraMap B T b = localMap p S T f z) :
    ∃ a, algebraMap A S a = z := by
  obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj (p : A) z
  have e := congrArg (localMap p S T f) ha
  rw [map_mul, ← he, map_pow, localMap_apply, localMap_apply, map_natCast f,
    ← map_pow, ← map_mul, (away_injective T hr).eq_iff] at e
  obtain ⟨u, hu⟩ := hd k a (by rw [← e]; exact dvd_mul_left _ _)
  refine ⟨u, ((IsLocalization.Away.algebraMap_isUnit (S := S) (p : A)).pow k).mul_left_inj.mp ?_⟩
  rw [ha, hu, map_mul, map_pow, mul_comm]

/-- A p-saturated integral subalgebra is the integral closure in its
generic fibre if it embeds into a model integrally closed there. -/
theorem closureCriterion {D : Type} [CommRing D] [Algebra D S]
    (i : D →+* A) (hi : (algebraMap A S).comp i = algebraMap D S)
    (hint : ∀ a, IsIntegral D (algebraMap A S a))
    (f : A →+* B) (hf : Function.Injective f) (hr : (p : B) ∈ B⁰)
    (hd : ∀ k : ℕ, ∀ x, (p : B) ^ k ∣ f x → (p : A) ^ k ∣ x)
    [IsIntegrallyClosedIn B T] : IsIntegralClosure A D S := by
  constructor
  · intro x y hxy
    apply hf
    apply away_injective T hr
    rw [← localMap_apply p S T f, ← localMap_apply p S T f, hxy]
  · intro x
    constructor
    · intro hx
      have h : IsIntegral B (localMap p S T f x) := hx.map_of_comp_eq (f.comp i)
        (localMap p S T f) (by
          rw [← hi]
          exact RingHom.ext fun a => (localMap_apply p S T f (i a)).symm)
      obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp h
      exact intersection p S T f hr hd x b hb
    · rintro ⟨a,rfl⟩
      exact hint a

end Away

variable (p d : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]

local notation "A" n:max => Torus(p, R, stage p d n)
local notation "B" => Torus(p, R, lattice p d)
local notation "U" => (levels p d R)
local notation "V" => Localization.Away (p : U)

/-- Finite stages as subrings of the union. -/
def toUnion (n : ℕ) : A n →+* U :=
  (toLimit p d R n).toRingHom.codRestrict (levels p d R).toSubring
    (fun y => (mem_levels p d R _).mpr ⟨n,y,rfl⟩)

theorem toUnion_val (n : ℕ) (y : A n) :
    (toUnion p d R n y).val = toLimit p d R n y := by rfl

theorem toUnion_injective (n : ℕ) : Function.Injective (toUnion p d R n) := by
  intro x y h
  apply toLimit_injective p d R n
  rw [← toUnion_val, ← toUnion_val, h]

theorem exists_level (x : U) : ∃ n y, toUnion p d R n y = x := by
  obtain ⟨n,y,hy⟩ := (mem_levels p d R _).mp x.property
  exact ⟨n, y, Subtype.ext ((toUnion_val p d R n y).trans hy)⟩

/-- Every element of the generic union is already in one of the
finite generic fibres, with a single power of p as denominator. -/
theorem generic_union (z : V) :
    ∃ n, ∃ y : Localization.Away (p : A n), localMap p (Localization.Away (p : A n)) V (toUnion p d R n) y = z := by
  obtain ⟨k,x,hx⟩ := IsLocalization.Away.surj (p : U) z
  obtain ⟨n,y,rfl⟩ := exists_level p d R x
  let S := Localization.Away (p : A n)
  obtain ⟨b,hb⟩ : (algebraMap (A n) S p) ^ k ∣ algebraMap (A n) S y :=
    ((IsLocalization.Away.algebraMap_isUnit (S := S) (p : A n)).pow k).dvd
  refine ⟨n,b, ((IsLocalization.Away.algebraMap_isUnit (S := V) (p : U)).pow k).mul_left_inj.mp ?_⟩
  have e := congrArg (localMap p S V (toUnion p d R n)) hb
  rw [localMap_apply, map_mul, map_pow, localMap_apply, map_natCast (toUnion p d R n)] at e
  rw [hx, mul_comm]
  exact e.symm

theorem levels_regular (hr : (p : B) ∈ B⁰) : (p : U) ∈ U⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply Subtype.ext
  exact (mem_nonZeroDivisors_iff_right.mp hr) x.val
    (by simpa only [map_mul, map_natCast, map_zero] using!
      congrArg (levels p d R).val hx)

theorem generic_injective (hr : (p : B) ∈ B⁰) (n : ℕ) :
    Function.Injective (localMap p (Localization.Away (p : A n)) V (toUnion p d R n)) :=
  localMap_injective p _ _ _ (toUnion_injective p d R n) (levels_regular p d R hr)

/-- Scalar map from the base integral torus into the generic union. -/
@[expose, instance_reducible] def unionAlgebra : Algebra (A 0) V :=
  ((algebraMap U V).comp (toUnion p d R 0)).toAlgebra

theorem integral_level (n : ℕ) (a : A n) :
    letI := unionAlgebra p d R
    IsIntegral (A 0) (algebraMap U V (toUnion p d R n a)) := by
  let := unionAlgebra p d R
  let := baseAlgebra p d n R
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Module.Finite (A 0) (A n) := Module.Finite.of_basis (basis p d n R)
  let g := (algebraMap U V).comp (toUnion p d R n)
  refine (IsIntegral.of_finite (A 0) a).map_of_comp_eq (RingHom.id (A 0)) g ?_
  apply RingHom.ext
  intro x
  change algebraMap U V (toUnion p d R 0 x) =
    algebraMap U V (toUnion p d R n (transition p d R (Nat.zero_le n) x))
  apply congrArg (algebraMap U V)
  apply Subtype.ext
  rw [toUnion_val, toUnion_val, toLimit_transition]

/-- Paper: BS Theorem 17.2, p. 118. The directed union is the integral
closure in the union of the generic stages. Its completion is identified
by `completionLevels`. -/
theorem integralClosure (T : Type) [CommRing T] [Algebra B T]
    [IsLocalization.Away (p : B) T] [IsIntegrallyClosedIn B T] (hr : (p : B) ∈ B⁰) :
    letI := unionAlgebra p d R
    IsIntegralClosure U (A 0) V := by
  let := unionAlgebra p d R
  apply closureCriterion p V T (toUnion p d R 0) rfl _ (levels p d R).val.toRingHom
    Subtype.val_injective hr (levels_dvd p d R)
  intro a
  obtain ⟨n,y,rfl⟩ := exists_level p d R a
  exact integral_level p d R n y

end Masullo.Foundations.PrismaticSite.KummerTorus
