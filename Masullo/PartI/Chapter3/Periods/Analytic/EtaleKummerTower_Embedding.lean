module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Levels

/-!
# Injectivity at finite precision

The toric inclusions remain injective after reduction modulo pᵏ.
The framed factor is flat at each precision, so base change preserves
these injections. In particular a nonzero period model gives a nonzero
completed limit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Algebra

variable {D A R B : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B]
  {f : D →+* A} {g : D →+* R} {l : A →+* B} {r : R →+* B}

theorem Square.injective (s : Square 0 f g l r) (hf : f.Etale)
    (hg : Function.Injective g) : Function.Injective l := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.Etale D A := hf
  have : Module.Flat D A := Algebra.Smooth.flat _ _
  have := zero_complete B
  have := zero_complete (A ⊗[D] R)
  let t := Square.tensor 0 D A R
  intro x y e
  apply Algebra.TensorProduct.includeLeft_injective (S := D) (A := A) (B := R) hg
  exact (s.equiv_left t x).symm.trans ((congrArg (s.equiv t) e).trans (s.equiv_left t y))

theorem Square.etale (s : Square 0 f g l r) (hg : g.Etale) : l.Etale := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.Etale D R := hg
  have := zero_complete B
  have := zero_complete (A ⊗[D] R)
  let t := Square.tensor 0 D A R
  have e : (t.equiv s).toRingHom.comp (algebraMap A (A ⊗[D] R)) = l :=
    RingHom.ext (t.equiv_left s)
  rw [← e]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr inferInstance) (.of_bijective (t.equiv s).bijective)

variable {p : ℕ}

/-- The reduction can equally be formed by reducing just the toric input. -/
theorem Square.reduceLeft (s : Square p f g l r) (k : ℕ) :
    Square 0 ((Ideal.Quotient.mk (span {(p : A) ^ k})).comp f) g (modMap p k l)
      ((Ideal.Quotient.mk _).comp r) where
  comm x := by rw [RingHom.comp_apply, modMap_apply, RingHom.comp_apply, s.comm]
  lift := by
    intro C _ _ u v h
    have h0 : u (Ideal.Quotient.mk _ ((p : A) ^ k)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _), map_zero]
    have hz : (p : C) ^ k = 0 := by simpa only [map_pow, map_natCast] using h0
    have := nil_complete hz
    obtain ⟨w, hw, hw'⟩ := s.lift (u.comp (Ideal.Quotient.mk _)) v h
    have he : ∀ x ∈ span {(p : B) ^ k}, w x = 0 := by
      intro b hb
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hb
      rw [map_mul, map_pow, map_natCast, hz, zero_mul]
    refine ⟨Ideal.Quotient.lift _ w he, ?_, hw'⟩
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [modMap_apply]
    exact hw x
  ext := by
    intro C _ _ u v hu hv
    apply (s.modulo k).ext hu
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [modMap_apply]
    exact hv x

private theorem mod_injective (u : A →+* B) (k : ℕ)
    (h : ∀ a, (p : B) ^ k ∣ u a ↔ (p : A) ^ k ∣ a) :
    Function.Injective (modMap p k u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [modMap_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, h] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr ha)

end Algebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)
local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

/-- The chart remains étale over each torus level, at every precision. -/
theorem modEtale (p : ℕ) {T : Type} [CommRing T] (f : Laurent(d) →+* T) (hg : g.Etale) (k : ℕ) :
    (modMap p k (toric p f g)).Etale :=
  ((chart p f g).reduceLeft k).etale hg

theorem intoLimitSquare (n : ℕ) :
    Square q (toric q (stageMap c d n) g) (toLimit q d O n).toRingHom
      (intoLimit c d g n) (toric q (limitMap c d) g) := by
  have e : (toLimit q d O n).toRingHom.comp (stageMap c d n) = limitMap c d :=
    RingHom.ext fun x => toLimit_transition q d O (Nat.zero_le n) (fromLaurent q d O x)
  exact ((chart q (stageMap c d n) g).cancel (i := (toLimit q d O n).toRingHom)
    (a := toric q (limitMap c d) g) (b := functions q (limitMap c d) g)
    (by rw [e]; exact chart q _ _) (intoLimit_toric c d g n) (intoLimit_functions c d g n)).flip

theorem intoLimit_mod_injective (hg : g.Etale) (n k : ℕ) :
    Function.Injective (modMap q k (intoLimit c d g n)) :=
  ((intoLimitSquare c d g n).modulo k).injective (modEtale d g q _ hg k)
    (mod_injective _ k (push_dvd q O (into q d n) (into_injective q d n) k))

theorem intoLimit_injective (hg : g.Etale) (n : ℕ) :
    Function.Injective (intoLimit c d g n) := by
  intro x y h
  apply eq_of_dvd q
  intro k
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  apply intoLimit_mod_injective c d g hg n k
  rw [modMap_apply, modMap_apply, h]

theorem step_injective (hg : g.Etale) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (step c d g h) := by
  have hi := intoLimit_injective c d g hg m
  rw [← intoLimit_step c d g h] at hi
  exact fun _ _ he => hi (congrArg (intoLimit c d g n) he)

theorem limit_nontrivial (hg : g.Etale) [Nontrivial Stage(p.val, c, d, g, 0)] : Nontrivial U :=
  (intoLimit_injective c d g hg 0).nontrivial

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
