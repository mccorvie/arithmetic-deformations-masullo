module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Kummer
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Integral_Imports

/-!
# Integral functions at finite and infinite level

Paper: Complete, I.3.5.3.1, p. 102. Under the coordinate maps into
the generic limit, membership in the integral closure is detected on
each finite chart. In particular the union of the finite plus rings
is exactly the subring used in the perfectoid completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory TauCeti Huber Ideal
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "K" n:max => Kn(p.val, c, b, U, n)

private theorem stepInj (m n : ℕ) (h : m ≤ n) : Function.Injective (transitionK c b U m n h) := by
  induction h with
  | refl =>
    intro x y e
    exact ((directed c b U).map_self x).symm.trans (e.trans ((directed c b U).map_self y))
  | @step n h ih =>
    intro x y e
    apply ih
    apply (kummerStep_faithfullyFlat c b U n).injective
    exact ((directed c b U).map_map h n.le_succ x).trans
      (e.trans ((directed c b U).map_map h n.le_succ y).symm)

/-- Each finite level embeds into the generic limit, even with redundant units. -/
theorem intoK_injective (n : ℕ) : Function.Injective (intoK c b U n) := by
  let G := fun i => K i
  let f := fun i j h => transitionK c b U i j h
  have := directed c b U
  let a := Ring.DirectLimit.of G (fun i j h => f i j h)
  have ha : ∀ i j h x, a j (f i j h x) = a i x :=
    fun _ _ h x => Ring.DirectLimit.of_f (G := G) (f := fun i j h => f i j h) h x
  intro x y e
  apply Ring.DirectLimit.of_injective (G := G) f (stepInj c b U) n
  exact (descK_into c b U a ha n x).symm.trans
    ((congrArg (descK c b U a ha) e).trans (descK_into c b U a ha n y))

end

section

private theorem sendIntegral {R L : Type} [CommRing R] [CommRing L]
    (f : R →+* L) {M : Subring R} (N : Subring L) [IsIntegrallyClosedIn N L]
    (h : ∀ t ∈ M, f t ∈ N) {x : R} (hx : IsIntegral M x) : f x ∈ N := by
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  exact hx.map_of_comp_eq ((f.comp M.subtype).codRestrict N (fun t => h _ t.property)) f
    (RingHom.ext fun _ => rfl)

private theorem reflectIntegral {A R L : Type} [CommRing A] [CommRing R] [CommRing L]
    [Algebra A L] (f : R →+* L) (hf : Function.Injective f)
    (M : Subring R) [IsIntegrallyClosedIn M R]
    (h : ∀ a : A, ∃ t ∈ M, f t = algebraMap A L a)
    {x : R} (hx : IsIntegral A (f x)) : x ∈ M := by
  obtain ⟨n, c, hc⟩ := isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mp hx
  choose g hg he using h
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  refine isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mpr
    ⟨n, fun i => g (c i), fun _ _ => hg _, hf ?_⟩
  simp only [map_add, map_pow, map_sum, map_mul, he, map_zero, ← Algebra.smul_def]
  exact hc

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "L" => GenericLimit c b U
local notation "M" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "B" n:max => (periodModel c F s n)

/-- The coordinate inclusion of a normalized finite chart. -/
@[expose] def periodInclusion (n : ℕ) : (B n).chart.R →+* L :=
  (intoK c b U n).comp (B n).coord.toRingHom

private theorem periodInclusion_apply (n : ℕ) (x : M) :
    periodInclusion c F s n ((B n).map.toRingHom (algebraMap M (GenericRing q M) x)) =
      algebraMap A L ((formalEquiv c F).symm x) := by
  change intoK c b U n ((B n).coord _) = _
  erw [FiniteModel.over, periodMap_model]

/-- The finite analytic plus rings are the pullbacks of the normalized infinite plus ring. -/
theorem periodInclusion_mem (n : ℕ) (x : (B n).chart.R) :
    periodInclusion c F s n x ∈ plus c b U ↔ x ∈ (B n).chart.pair.plus := by
  have := (B n).chart.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  constructor
  · apply reflectIntegral («A» := A) (periodInclusion c F s n)
      ((intoK_injective c b U n).comp (B n).coord.injective) _
    intro a
    let t := (formalEquiv c F) a
    refine ⟨(B n).map.toRingHom (algebraMap M (GenericRing q M) t),
      (B n).map.map_mem_plus _ (GenericRing.map_mem q M t), ?_⟩
    rw [periodInclusion_apply, RingEquiv.symm_apply_apply]
  · intro hx
    let N := (plus c b U).toSubring
    have : IsIntegrallyClosedIn N L := inferInstanceAs
      (IsIntegrallyClosedIn (integralClosure A L) L)
    have h := (B n).finite.plus_eq
    rw [h] at hx
    refine sendIntegral (periodInclusion c F s n) («M» := (affinePair c E).plus.map
      (B n).map.toRingHom) N ?_ hx
    rintro _ ⟨t, ht, rfl⟩
    rw [affinePair_plus] at ht
    refine sendIntegral ((periodInclusion c F s n).comp (B n).map.toRingHom)
      («M» := (algebraMap M (GenericRing q M)).range) N ?_ ht
    rintro _ ⟨a, rfl⟩
    erw [RingHom.comp_apply, periodInclusion_apply]
    exact (plus c b U).algebraMap_mem _

/-- The ring completed in `Completed` is precisely the union of the finite integral functions. -/
theorem periodPlus_union (z : L) : z ∈ plus c b U ↔
    ∃ (n : ℕ) (x : (B n).chart.R), x ∈ (B n).chart.pair.plus ∧ periodInclusion c F s n x = z := by
  constructor
  · intro hz
    obtain ⟨n, t, rfl⟩ := exists_stage c b U z
    obtain ⟨x, rfl⟩ := (B n).coord.surjective t
    exact ⟨n, x, (periodInclusion_mem c F s n x).mp hz, rfl⟩
  · rintro ⟨n, x, hx, rfl⟩
    exact (periodInclusion_mem c F s n x).mpr hx

end Masullo.Foundations.PrismaticSite.ProEtale
