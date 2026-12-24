module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Descent_Imports

/-!
# Descent from the infinite framed model to its finite stages

The approximation and divisibility statements are for the actual model
of the étale chart. They also give the universal property of its completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Descent

open AdicCompletion

variable (p : ℕ) {B T : Type} [CommRing B] [CommRing T]
  [IsAdicComplete (span {(p : B)}) B] [IsAdicComplete (span {(p : T)}) T]

private theorem lift_dense {R : Type} [CommRing R] (f : R →+* B)
    (hs : ∀ y, ∃ x, (p : B) ∣ y - f x)
    (hd : ∀ k x, (p : B) ^ k ∣ f x → (p : R) ^ k ∣ x) (v : R →+* T) :
    ∃ w : B →+* T, ∀ x, w (f x) = v x := by
  let a := f.toIntAlgHom
  let e := mapEquivOfSpanSingleton a (I := span {(p : R)}) rfl
    (by rw [map_natCast]; exact hs) (by rw [map_natCast]; exact hd)
  have : IsAdicComplete (span {a (p : R)}) B := by rw [map_natCast]; infer_instance
  let E := e.toRingEquiv.trans (ofAlgEquiv _).symm.toRingEquiv
  have he (x : R) : E (algebraMap R _ x) = f x := by
    change E (of _ _ x) = _
    simp only [E, e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      mapEquivOfSpanSingleton_of, ofAlgEquiv_symm_of]
    rfl
  refine ⟨(extendTo p v).comp E.symm.toRingHom, fun x => ?_⟩
  rw [← he, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, extendTo_apply]

/-- Extend a compatible family along a colimit dense mod p and
injective at every precision. -/
theorem lift_stages (X : ℕ → Type) [∀ n, CommRing (X n)]
    (s : ∀ m n, m ≤ n → X m →+* X n) (i : ∀ n, X n →+* B)
    (hi : ∀ m n h x, i n (s m n h x) = i m x)
    (hs : ∀ y, ∃ n x, (p : B) ∣ y - i n x)
    (hd : ∀ n k x, (p : B) ^ k ∣ i n x → (p : X n) ^ k ∣ x)
    (v : ∀ n, X n →+* T) (hv : ∀ m n h x, v n (s m n h x) = v m x) :
    ∃ w : B →+* T, ∀ n x, w (i n x) = v n x := by
  let t : ∀ m n, m ≤ n → X m → X n := fun m n h => s m n h
  let j := Ring.DirectLimit.of X t
  let a := Ring.DirectLimit.lift X t B i hi
  let b := Ring.DirectLimit.lift X t T v hv
  have ha (n x) : a (j n x) = i n x := Ring.DirectLimit.lift_of (G := X) (f := t) B i hi n x
  have hb (n x) : b (j n x) = v n x := Ring.DirectLimit.lift_of (G := X) (f := t) T v hv n x
  have h₁ (y) : ∃ x, (p : B) ∣ y - a x := by
    obtain ⟨n,x,h⟩ := hs y
    exact ⟨j n x, by rw [ha]; exact h⟩
  have h₂ (k : ℕ) (x) : (p : B) ^ k ∣ a x → (p : Ring.DirectLimit X t) ^ k ∣ x := by
    obtain ⟨n,y,rfl⟩ := Ring.DirectLimit.exists_of x
    intro h
    rw [ha] at h
    simpa only [map_pow, map_natCast] using map_dvd (j n) (hd n k y h)
  obtain ⟨w,hw⟩ := lift_dense p a h₁ h₂ b
  exact ⟨w, fun n x => by rw [← ha, hw, hb]⟩

end Descent

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (d : ℕ) {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" n:max => Stage(q, c, d, g, n)
local notation "B" => Limit(q, c, d, g)

theorem into_step {m n : ℕ} (h : m ≤ n) (x : X m) :
    intoLimit c d g n (step c d g h x) = intoLimit c d g m x :=
  DFunLike.congr_fun (intoLimit_step c d g h) x

/-- Approximation to arbitrary precision by a *single* finite level. -/
theorem frameApprox (k : ℕ) (x : B) :
    ∃ n y, (q : B) ^ k ∣ x - intoLimit c d g n y := by
  induction x using chart_induction q (limitMap c d) g k with
  | add x y hx hy =>
    obtain ⟨m,a,ha⟩ := hx
    obtain ⟨n,b,hb⟩ := hy
    refine ⟨max m n, step c d g (le_max_left _ _) a + step c d g (le_max_right _ _) b, ?_⟩
    rw [map_add, into_step, into_step, add_sub_add_comm]
    exact dvd_add ha hb
  | mul a r =>
    obtain ⟨n,y,hy⟩ := levels_approx q d O k a
    refine ⟨n, toric q (stageMap c d n) g y * functions q _ _ r, ?_⟩
    rw [map_mul, intoLimit_toric, intoLimit_functions, ← sub_mul]
    apply dvd_mul_of_dvd_left
    simpa only [map_pow, map_natCast, map_sub] using map_dvd (toric q (limitMap c d) g) hy
  | close x y h hy =>
    obtain ⟨n,z,hz⟩ := hy
    exact ⟨n,z,by simpa only [sub_add_sub_cancel] using dvd_add h hz⟩

theorem into_dvd (hg : g.Etale) (n k : ℕ) (x : X n)
    (h : (q : B) ^ k ∣ intoLimit c d g n x) : (q : X n) ^ k ∣ x := by
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply intoLimit_mod_injective c d g hg n k
  rw [modMap_apply, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr h)

theorem frame_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : B →+* T} (h : ∀ n x, u (intoLimit c d g n x) = v (intoLimit c d g n x)) :
    u = v := by
  apply RingHom.ext
  intro x
  apply eq_of_dvd q
  intro k
  obtain ⟨n,y,hy⟩ := frameApprox c d g k x
  have hu := map_dvd u hy
  have hv := map_dvd v hy
  rw [map_pow, map_natCast, map_sub, h] at hu
  rw [map_pow, map_natCast, map_sub] at hv
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hv

end Masullo.Foundations.PrismaticSite.EnlargedKummer
