module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Sequential limits for the André tower

The transition maps need only kill the previous equation modulo the parameter.
The faithfully flat system consists of the quotients by **both** elements.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal

variable {D : ℕ → Type} [∀ n, CommRing (D n)] (s : (n : ℕ) → D n →+* D (n + 1))

/-- Compose a sequence of ring maps along an interval of natural numbers. -/
@[expose] def along (i j : ℕ) (h : i ≤ j) : D i →+* D j :=
  Nat.leRecOn (motive := fun j ↦ D i →+* D j) h
    (fun {n} f ↦ (s n).comp f) (RingHom.id _)

theorem alongSelf (i : ℕ) : along s i i le_rfl = RingHom.id _ :=
  Nat.leRecOn_self _

theorem alongSucc {i j : ℕ} (h : i ≤ j) :
    along s i (j + 1) (Nat.le_succ_of_le h) = (s j).comp (along s i j h) :=
  Nat.leRecOn_succ h _

instance alongDirected : DirectedSystem D (along s · · ·) where
  map_self i x := by rw [alongSelf]; rfl
  map_map k j i hij hjk x := by
    induction hjk with
    | refl => rw [alongSelf]; rfl
    | step h ih => rw [alongSucc s h, alongSucc s (hij.trans h), RingHom.comp_apply,
        RingHom.comp_apply, ih]

local notation "ι" => DirectLimit.Ring.of D (along s)
local notation "L" => DirectLimit D (along s)

theorem ofStep (i : ℕ) (x : D i) : ι (i + 1) (s i x) = ι i x := by
  have h := DirectLimit.Ring.of_f (G := D) (f := along s) (Nat.le_succ i) x
  rw [alongSucc s le_rfl, alongSelf] at h
  exact h

section

private theorem liftSequence {T : Type} [CommRing T] (u : ∀ n, D n →+* T)
    (hu : ∀ n x, u (n + 1) (s n x) = u n x) :
    ∃ f : L →+* T, ∀ n x, f (ι n x) = u n x := by
  refine ⟨DirectLimit.Ring.lift _ _ _ u ?_, fun _ _ ↦ rfl⟩
  intro i j h x
  induction h with
  | refl => rw [alongSelf]; rfl
  | step h ih => rw [alongSucc s h, RingHom.comp_apply, hu, ih]

private theorem represent (x : L) : ∃ i y, ι i y = x :=
  DirectLimit.induction _ (fun i y ↦ ⟨i, y, rfl⟩) x

private theorem eventuallyZero {i : ℕ} {x : D i} (h : ι i x = 0) :
    ∃ j, ∃ hij : i ≤ j, along s i j hij x = 0 :=
  (DirectLimit.exists_eq_zero (G := D) (f := along s) ⟨i, x⟩).mp h

end

/-- The images of the compatible parameters agree at the limit. -/
theorem ofParameter (a : ∀ n, D n) (ha : ∀ n, s n (a n) = a (n + 1)) (i : ℕ) :
    ι i (a i) = ι 0 (a 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← ha i, ofStep, ih]

/-- A compatible regular parameter remains regular in a sequential colimit. -/
theorem limitRegular (a : ∀ n, D n) (ha : ∀ n, s n (a n) = a (n + 1))
    (hr : ∀ n, IsRegular (a n)) : IsRegular (ι 0 (a 0)) := by
  refine (Commute.isRegular_iff (Commute.all _)).mpr
    (isLeftRegular_of_non_zero_divisor _ fun z hz ↦ ?_)
  obtain ⟨i, x, rfl⟩ := represent s z
  rw [← ofParameter s a ha i, ← map_mul] at hz
  obtain ⟨j, h, he⟩ := eventuallyZero s hz
  have hp : along s i j h (a i) = a j := by
    clear he
    induction h with
    | refl => rw [alongSelf]; rfl
    | step h ih => rw [alongSucc s h, RingHom.comp_apply, ih, ha]
  rw [map_mul, hp, (hr j).left.mul_left_eq_zero_iff] at he
  rw [← DirectLimit.Ring.of_f (f := along s) h, he, map_zero]

section

variable {R : Type} [CommRing R]

private theorem finiteRepresent {α : Type} (t : Finset α) (x : α → L) :
    ∃ n, ∃ y : α → D n, ∀ i ∈ t, ι n (y i) = x i := by
  classical
  choose j z hz using fun i ↦ represent s (x i)
  refine ⟨t.sup j, fun i ↦ if h : i ∈ t then along s _ _ (Finset.le_sup h) (z i)
    else 0, ?_⟩
  intro i hi
  simp only [dite_eq_left hi, DirectLimit.Ring.of_f, hz]

private theorem limitInjective (hs : ∀ n, (s n).FaithfullyFlat) (n : ℕ) :
    Function.Injective (ι n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j, h, he⟩ := eventuallyZero s hx
  induction h with
  | refl => rw [alongSelf] at he; exact he
  | step h ih =>
    rw [alongSucc s h, RingHom.comp_apply] at he
    exact ih ((hs _).injective (he.trans (map_zero _).symm))

private theorem ffCriterion {S : Type} [CommRing S] (f : R →+* S) :
    f.FaithfullyFlat ↔ f.Flat ∧ ∀ I : Ideal R, I ≠ ⊤ → (I.map f) ≠ ⊤ := by
  let := f.toAlgebra
  rw [← f.algebraMap_toAlgebra, RingHom.faithfullyFlat_algebraMap_iff,
    RingHom.flat_algebraMap_iff, Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  simp only [smul_top_eq_map, ne_eq, Submodule.restrictScalars_eq_top_iff]

private theorem flatLimit (f : R →+* L) (hi : ∀ n, Function.Injective (ι n))
    (hf : ∀ n, ∃ u : R →+* D n, u.FaithfullyFlat ∧ (ι n).comp u = f) : f.Flat := by
  let := f.toAlgebra
  rw [← f.algebraMap_toAlgebra, RingHom.flat_algebraMap_iff]
  apply Module.Flat.of_forall_isTrivialRelation
  intro l a x hx
  obtain ⟨n, y, hy⟩ := finiteRepresent s Finset.univ x
  obtain ⟨u, hu, he⟩ := hf n
  let := u.toAlgebra
  have huFlat : Module.Flat R (D n) := hu.flat
  have hlin (b : R) (z : D n) : ι n (b • z) = b • ι n z := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, u.algebraMap_toAlgebra,
      f.algebraMap_toAlgebra, ← he, RingHom.comp_apply]
  have hsum : ∑ i, a i • y i = 0 := by
    apply hi n
    rw [map_sum, map_zero]
    simpa only [hlin, fun i ↦ hy i (Finset.mem_univ i)] using hx
  obtain ⟨k, c, z, hz, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum
  refine ⟨k, c, fun j ↦ ι n (z j), fun i ↦ ?_, hc⟩
  rw [← hy i (Finset.mem_univ i), hz, map_sum]
  simp only [hlin]

private theorem properLimit (f : R →+* L) (hi : ∀ n, Function.Injective (ι n))
    (hf : ∀ n, ∃ u : R →+* D n, u.FaithfullyFlat ∧ (ι n).comp u = f)
    (I : Ideal R) (hI : I ≠ ⊤) : I.map f ≠ ⊤ := by
  intro h
  have h1 : 1 ∈ span (f '' (I : Set R)) := (Ideal.eq_top_iff_one _).mp h
  rw [Set.image_eq_range, Finsupp.mem_ideal_span_range_iff_exists_finsupp] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, y, hy⟩ := finiteRepresent s c.support c
  obtain ⟨u, hu, he⟩ := hf n
  apply ((ffCriterion u).mp hu).2 I hI
  have heq : ∑ i ∈ c.support, y i * u i.val = 1 := by
    apply hi n
    rw [map_sum, map_one]
    refine Eq.trans (Finset.sum_congr rfl fun i hci ↦ ?_) hc
    rw [map_mul, hy i hci, ← RingHom.comp_apply, he]
  rw [Ideal.eq_top_iff_one, ← heq]
  exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem u i.property)

end

/-- Sequential colimit of faithfully flat ring maps, with a faithfully flat
structure map into the initial stage. -/
theorem limitFaithfullyFlat {R : Type} [CommRing R] (u : R →+* D 0)
    (hu : u.FaithfullyFlat) (hs : ∀ n, (s n).FaithfullyFlat) :
    ((ι 0).comp u).FaithfullyFlat := by
  have hf (n : ℕ) : ∃ v : R →+* D n, v.FaithfullyFlat ∧ (ι n).comp v = (ι 0).comp u := by
    induction n with
    | zero => exact ⟨u, hu, rfl⟩
    | succ n ih =>
      obtain ⟨v, hv, he⟩ := ih
      refine ⟨(s n).comp v, RingHom.FaithfullyFlat.stableUnderComposition _ _ hv (hs n), ?_⟩
      rw [← he]
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, ofStep, RingHom.comp_apply]
  exact (ffCriterion _).mpr ⟨flatLimit s _ (limitInjective s hs) hf,
    properLimit s _ (limitInjective s hs) hf⟩

section

variable (a g : (n : ℕ) → D n)

local notation "Q" => (fun n ↦ D n ⧸ span {a n, g n})
local notation "red" => (fun n ↦ Ideal.Quotient.mk (span {a n, g n}))
local notation "J" => span {ι 0 (a 0)}
local notation "ρ" => Ideal.Quotient.mk J

variable (v : (n : ℕ) → (D n ⧸ span {a n, g n}) →+* D (n + 1) ⧸ span {a (n + 1), g (n + 1)})

local notation "κ" => DirectLimit.Ring.of Q (along v)
local notation "M" => DirectLimit Q (along v)

private theorem toReducedLimit
    (hv : ∀ n x, v n (red n x) = red (n + 1) (s n x)) :
    ∃ f : (L ⧸ J) →+* M, ∀ n x, f (ρ (ι n x)) = κ n (red n x) := by
  have h (n : ℕ) (x : D n) : κ (n + 1) (red (n + 1) (s n x)) = κ n (red n x) := by
    rw [← hv, ofStep]
  obtain ⟨u, hu⟩ := liftSequence s (fun n ↦ (κ n).comp (red n)) h
  have hk : J ≤ RingHom.ker u := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker, hu, RingHom.comp_apply]
    have hx : red 0 (a 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (Set.mem_insert _ _))
    rw [hx, map_zero]
  exact ⟨Ideal.Quotient.lift _ u (fun _ hx ↦ hk hx), hu⟩

private theorem fromReducedLimit
    (ha : ∀ n, s n (a n) = a (n + 1))
    (hg : ∀ n, a (n + 1) ∣ s n (g n))
    (hv : ∀ n x, v n (red n x) = red (n + 1) (s n x)) :
    ∃ f : M →+* (L ⧸ J), ∀ n x, f (κ n (red n x)) = ρ (ι n x) := by
  have hzero (n : ℕ) : ρ (ι n (a n)) = 0 := by
    rw [ofParameter s a ha n, Ideal.Quotient.mk_singleton_self]
  have hk (n : ℕ) : span {a n, g n} ≤ RingHom.ker ((ρ).comp (ι n)) := by
    rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply]
    refine ⟨hzero n, ?_⟩
    obtain ⟨y, hy⟩ := hg n
    rw [← ofStep s n (g n), hy, map_mul, map_mul, hzero, zero_mul]
  let u : ∀ n, Q n →+* (L ⧸ J) :=
    fun n ↦ Ideal.Quotient.lift _ ((ρ).comp (ι n)) (fun _ hx ↦ hk n hx)
  have hu (n : ℕ) (x : D n) : u n (red n x) = ρ (ι n x) := rfl
  have hc (n : ℕ) (z : Q n) : u (n + 1) (v n z) = u n z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hv, hu, hu, ofStep]
  obtain ⟨f, hf⟩ := liftSequence v u hc
  exact ⟨f, fun n x ↦ (hf n _).trans (hu n x)⟩

/-- The colimit of the double quotients is the single quotient of the colimit.
The old equation vanishes one step later modulo the parameter. Neither regularity
nor flatness is required for this identification. -/
theorem limitFiber
    (ha : ∀ n, s n (a n) = a (n + 1))
    (hg : ∀ n, a (n + 1) ∣ s n (g n))
    (hv : ∀ n x, v n (red n x) = red (n + 1) (s n x)) :
    ∃ e : M ≃+* (L ⧸ J), ∀ n x, e (κ n (red n x)) = ρ (ι n x) := by
  obtain ⟨f, hf⟩ := fromReducedLimit s a g v ha hg hv
  obtain ⟨r, hr⟩ := toReducedLimit s a g v hv
  have hl : Function.LeftInverse r f := by
    intro z
    obtain ⟨n, y, rfl⟩ := represent v z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hf, hr]
  have hright : Function.RightInverse r f := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, x, rfl⟩ := represent s y
    rw [hr, hf]
  exact ⟨RingEquiv.ofBijective f ⟨hl.injective, hright.surjective⟩, hf⟩

/-- Abstract sequential tower with regular parameters and faithfully flat maps
on the double quotients. The output map on the special fiber is specified on
the entire base ring. -/
theorem sequentialLimit {R : Type} [CommRing R] (u : R →+* Q 0)
    (ha : ∀ n, s n (a n) = a (n + 1))
    (hg : ∀ n, a (n + 1) ∣ s n (g n))
    (hr : ∀ n, IsRegular (a n))
    (hu : u.FaithfullyFlat)
    (hv : ∀ n x, v n (red n x) = red (n + 1) (s n x))
    (hflat : ∀ n, (v n).FaithfullyFlat) :
    IsRegular (ι 0 (a 0)) ∧
      ∃ w : R →+* L ⧸ J, w.FaithfullyFlat ∧
        ∀ x y, u x = red 0 y → w x = ρ (ι 0 y) := by
  obtain ⟨e, he⟩ := limitFiber s a g v ha hg hv
  refine ⟨limitRegular s a ha hr, e.toRingHom.comp ((κ 0).comp u),
    RingHom.FaithfullyFlat.stableUnderComposition _ _ (limitFaithfullyFlat v u hu hflat)
      (.of_bijective e.bijective), fun x y h ↦ ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, h]
  exact he 0 y

end

end Masullo.Foundations.PrismaticSite.AOmega.Andre
