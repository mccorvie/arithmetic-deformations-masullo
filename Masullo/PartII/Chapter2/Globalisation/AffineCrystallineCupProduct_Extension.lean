module

public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Maps from a resolution to a sequence of injective objects

Complete, Theorem II.2.3.2.1, pp. 166–167. We construct the maps between resolutions used for the
cup product on the crystalline site, and compare two of them. Complexes are written as sequences of
maps, since the maps of degree `i` used for the product commute with the differentials only up to
the sign `(-1)ⁱ`.

* `Resolves a d`: every map from a term of `X → K⁰ → K¹ → ⋯` to an injective object extends along
  the next term as soon as it vanishes on the preceding one.
* `Resolves.exists_extension`: a map `X ⟶ N⁰` whose composite with the first differential vanishes
  extends to all of `K`, if the terms of `N` are injective.
* `Resolves.exists_homotopy`: such an extension of the zero map is homotopic to zero.
-/

public section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits

/-- Choice of a sequence in which each term is found from the preceding one. -/
theorem exists_sequence {α : ℕ → Type*} {Q : ∀ n, α n → Prop} {R : ∀ n, α n → α (n + 1) → Prop}
    (x : α 0) (hx : Q 0 x) (step : ∀ n y, Q n y → ∃ z, Q (n + 1) z ∧ R n y z) :
    ∃ f : ∀ n, α n, f 0 = x ∧ ∀ n, R n (f n) (f (n + 1)) := by
  choose next hnext using step
  let g : ∀ n, {y : α n // Q n y} :=
    fun n => Nat.rec ⟨x, hx⟩ (fun n y => ⟨next n y.1 y.2, (hnext n y.1 y.2).1⟩) n
  exact ⟨fun n => (g n).1, rfl, fun n => (hnext n (g n).1 (g n).2).2⟩

variable {C : Type*} [Category* C] [Abelian C]

/-- The sequence `X → K⁰ → K¹ → ⋯` resolves `X` as far as maps to injective objects can see. -/
structure Resolves {X : C} {K : ℕ → C} (a : X ⟶ K 0) (d : ∀ n, K n ⟶ K (n + 1)) : Prop where
  aug {T : C} (_ : Injective T) (f : X ⟶ T) : ∃ g : K 0 ⟶ T, a ≫ g = f
  zero {T : C} (_ : Injective T) (f : K 0 ⟶ T) : a ≫ f = 0 → ∃ g : K 1 ⟶ T, d 0 ≫ g = f
  succ (n : ℕ) {T : C} (_ : Injective T) (f : K (n + 1) ⟶ T) :
    d n ≫ f = 0 → ∃ g : K (n + 2) ⟶ T, d (n + 1) ≫ g = f

/-- An exact sequence `0 → X → K⁰ → K¹ → ⋯` resolves `X`. -/
theorem resolves_of_exact {X : C} {K : ℕ → C} (a : X ⟶ K 0) (d : ∀ n, K n ⟶ K (n + 1))
    (ha : Mono a) (w : a ≫ d 0 = 0) (h₀ : (ShortComplex.mk a (d 0) w).Exact)
    (w' : ∀ n, d n ≫ d (n + 1) = 0) (h : ∀ n, (ShortComplex.mk (d n) (d (n + 1)) (w' n)).Exact) :
    Resolves a d where
  aug _ f := ⟨Injective.factorThru f a, Injective.comp_factorThru f a⟩
  zero _ f hf := ⟨h₀.descToInjective f hf, h₀.comp_descToInjective f hf⟩
  succ n _ _ f hf := ⟨(h n).descToInjective f hf, (h n).comp_descToInjective f hf⟩

namespace Resolves

variable {X : C} {K : ℕ → C} {a : X ⟶ K 0} {d : ∀ n, K n ⟶ K (n + 1)} {N : ℕ → C}
  {e : ∀ n, N n ⟶ N (n + 1)}

/-- A map from `X` to the first term of a sequence of injective objects extends to a resolution. -/
theorem exists_extension (h : Resolves a d) (hN : ∀ n, Injective (N n))
    (he : ∀ n, e n ≫ e (n + 1) = 0) (f : X ⟶ N 0) (hf : f ≫ e 0 = 0) :
    ∃ φ : ∀ n, K n ⟶ N n, a ≫ φ 0 = f ∧ ∀ n, φ n ≫ e n = d n ≫ φ (n + 1) := by
  obtain ⟨g, hg⟩ := h.aug (hN 0) f
  let Q : ∀ n, (K n ⟶ N n) → Prop := fun n => match n with
    | 0 => fun φ => a ≫ φ ≫ e 0 = 0
    | n + 1 => fun φ => d n ≫ φ ≫ e (n + 1) = 0
  obtain ⟨φ, h₀, h₁⟩ := exists_sequence (Q := Q) (R := fun n φ ψ => φ ≫ e n = d n ≫ ψ) g
    (show a ≫ g ≫ e 0 = 0 by rw [← Category.assoc, hg, hf]) (by
      intro n φ hφ
      have hz : ∃ ψ : K (n + 1) ⟶ N (n + 1), d n ≫ ψ = φ ≫ e n := by
        cases n with
        | zero => exact h.zero (hN 1) _ hφ
        | succ n => exact h.succ n (hN _) _ hφ
      obtain ⟨ψ, hψ⟩ := hz
      refine ⟨ψ, ?_, hψ.symm⟩
      change d n ≫ ψ ≫ e (n + 1) = 0
      rw [← Category.assoc, hψ, Category.assoc, he, comp_zero])
  exact ⟨φ, by rw [h₀, hg], h₁⟩

/-- An extension of the zero map to a resolution is homotopic to zero. -/
theorem exists_homotopy (h : Resolves a d) (hN : ∀ n, Injective (N n))
    (he : ∀ n, e n ≫ e (n + 1) = 0) (φ : ∀ n, K n ⟶ N n) (h₀ : a ≫ φ 0 = 0)
    (hφ : ∀ n, φ n ≫ e n = d n ≫ φ (n + 1)) :
    ∃ k : ∀ n, K (n + 1) ⟶ N n, φ 0 = d 0 ≫ k 0 ∧
      ∀ n, φ (n + 1) = k n ≫ e n + d (n + 1) ≫ k (n + 1) := by
  obtain ⟨g, hg⟩ := h.zero (hN 0) (φ 0) h₀
  obtain ⟨k, hk, hk'⟩ := exists_sequence (α := fun n => K (n + 1) ⟶ N n)
    (Q := fun n k => d n ≫ (φ (n + 1) - k ≫ e n) = 0)
    (R := fun n k l => φ (n + 1) = k ≫ e n + d (n + 1) ≫ l) g
    (by rw [Preadditive.comp_sub, ← Category.assoc, hg, hφ, sub_self]) (by
      intro n k hk
      obtain ⟨l, hl⟩ := h.succ n (hN (n + 1)) _ hk
      refine ⟨l, ?_, by rw [hl, add_sub_cancel]⟩
      rw [Preadditive.comp_sub, ← Category.assoc, hl, Preadditive.sub_comp, Category.assoc, he,
        comp_zero, sub_zero, hφ, sub_self])
  exact ⟨k, by rw [hk, hg], hk'⟩

end Resolves

end Masullo.PartII.Chapter2.AffineCup
