module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCut
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBands
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting components over alternating strips of the complex plane
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace

section
variable {X : Type} [TopologicalSpace X] [T2Space X] (p : C(X, ℂ))

local notation "r" => Opens.comap p
local notation "N(" z ")" => Nat.card (p ⁻¹' {z})

/-- The sum of the deficits in fibre cardinalities at the exceptional
values, with signs taken in the integers. -/
@[expose] def deficit (S : Finset ℂ) (d : ℕ) : ℤ :=
  ∑ z ∈ S, ((d : ℤ) - N(z))

private theorem count_bands (basis : DiscBasis X) (h : IsClosedMap p) (sur : Function.Surjective p)
    (fin : ∀ z, (p ⁻¹' {z}).Finite) (d : ℕ) (f : ℂ →L[ℝ] ℝ) (S : Finset ℂ)
    (hs : S.Nonempty) (hi : Set.InjOn f (S : Set ℂ))
    (B : Opens ℂ) (hc : Convex ℝ (B : Set ℂ)) (hb : ∀ z ∈ S, z ∈ B)
    (cov : IsCoveringMapOn p ((B : Set ℂ) \ S)) (hd : ∀ z ∈ B, z ∉ S → N(z) = d)
    (T : Opens ℂ) (ht : ∀ x ∈ T, ∀ z ∈ S, f z < f x) :
    Bands ((r) B) ((r) T) (deficit p S d - d) := by
  classical
  induction S using Finset.induction_on_max_value f generalizing B T with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a S ha hmax ih =>
    have hap : a ∈ insert a S := Finset.mem_insert_self _ _
    have hsub (x : ℂ) (hx : x ∈ S) : x ∈ insert a S := Finset.mem_insert_of_mem hx
    have hm (z : ℂ) (hz : z ∈ S) : f z < f a :=
      (hmax z hz).lt_of_ne (fun e => ha (hi (hsub z hz) hap e ▸ hz))
    have : Finite (p ⁻¹' {a}) := fin a
    have : Nonempty (p ⁻¹' {a}) := by
      obtain ⟨z, hz⟩ := sur a
      exact ⟨z, hz⟩
    have he : deficit p (insert a S) d - d = deficit p S d + d - N(a) - d := by
      unfold deficit
      rw [Finset.sum_insert ha]
      omega
    rcases S.eq_empty_or_nonempty with e|hne
    · subst S
      have hv : IsCoveringMapOn p ((B : Set ℂ) \ {a}) := by simpa using cov
      obtain ⟨O, ho⟩ := tiles_single_branch p B basis a (hb a hap) hc (fin a) h hv
      rw [he, show deficit p ∅ d = 0 by simp [deficit], zero_add, sub_right_comm, sub_self,
        zero_sub]
      exact Bands.single ho _
    obtain ⟨L, R, z, u, eq, hL, hR, hz, har, hal, hS, hl, hr⟩ :=
      cut_band B hc f S hne a (hb a hap) (fun x hx => hb _ (hsub x hx)) hm
    have leL : L ≤ B := eq ▸ le_sup_left
    have leR : R ≤ B := eq ▸ le_sup_right
    have out (x : ℂ) (hx : x ∈ R) : x ∉ S := fun e => (hS x e).2.not_ge (hr x hx).le
    have h₀ (x : ℂ) (hx : x ∈ L) (he : x ∉ S) : x ∉ insert a S := by
      rw [Finset.mem_insert]
      exact fun e => hal ((e.resolve_right he) ▸ hx)
    have first := ih hne (fun x hx y hy => hi (hsub x hx) (hsub y hy)) L hL
      (fun x hx => (hS x hx).1) (fun x hx => cov x ⟨leL hx.1, h₀ x hx.1 hx.2⟩)
      (fun x hx e => hd x (leL hx) (h₀ x hx e)) R
      (fun x hx y hy => (hS y hy).2.trans (hr x hx))
    have hcR : IsCoveringMapOn p ((R : Set ℂ) \ {a}) := by
      intro x hx
      apply cov
      refine ⟨leR hx.1, ?_⟩
      exact fun e => hx.2 ((Finset.mem_insert.mp e).resolve_right (out x hx.1))
    have hcI : IsCoveringMapOn p (((L : Set ℂ) ∩ (R : Set ℂ)) \ {z}) :=
      fun x hx => cov x ⟨leL hx.1.1, h₀ x hx.1.1 (out x hx.1.2)⟩
    obtain ⟨P, hp⟩ := tiles_single_branch p R basis a har hR (fin a) h hcR
    obtain ⟨Q, hq⟩ := tiles_single_branch p (L ⊓ R) basis z hz (hL.inter hR) (fin z) h hcI
    rw [map_inf] at hq
    have : Finite (p ⁻¹' {z}) := fin z
    have dis : Disjoint ((r) L) ((r) T) := by
      apply disjoint_iff_inf_le.mpr
      exact fun x hx => ((hl (p x) hx.1).not_ge (ht (p x) hx.2 a hap).le).elim
    have e := first.attach le_rfl dis hp hq
    rw [← map_sup, eq, hd z (leL hz.1) (h₀ z hz.1 (out z hz.2))] at e
    rw [he, show deficit p S d + d - N(a) - d = deficit p S d - d + d - N(a) by omega]
    exact e

/-- A finite branched covering of the plane gives a two-colour cover
whose number of edges minus vertices is the total deficit minus the
generic degree. This includes the case of no exceptional values. -/
theorem plane_bands (basis : DiscBasis X) (h : IsClosedMap p) (sur : Function.Surjective p)
    (fin : ∀ z, (p ⁻¹' {z}).Finite) (d : ℕ) (S : Finset ℂ)
    (cov : IsCoveringMapOn p (S : Set ℂ)ᶜ) (hd : ∀ z ∉ S, N(z) = d) :
    Bands (⊤ : Opens X) ⊥ (deficit p S d - d) := by
  obtain ⟨f, hi⟩ := separating_direction S
  rcases S.eq_empty_or_nonempty with e|hne
  · subst S
    have : Finite (p ⁻¹' {(0 : ℂ)}) := fin 0
    have : Nonempty (p ⁻¹' {(0 : ℂ)}) := by
      obtain ⟨x, hx⟩ := sur 0
      exact ⟨x, hx⟩
    obtain ⟨P, hp⟩ := tiles_single_branch p ⊤ basis 0 trivial convex_univ (fin 0) h
      (fun x _ => cov x (by simp))
    rw [map_top] at hp
    have he := Bands.single hp ⊥
    rw [hd 0 (by simp)] at he
    simpa only [deficit, Finset.sum_empty, zero_sub] using he
  have e := count_bands p basis h sur fin d f S hne hi ⊤ convex_univ (fun _ _ => trivial)
    (fun x hx => cov x hx.2) (fun x _ => hd x) ⊥ (fun _ h => h.elim)
  rwa [map_top, map_bot] at e

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
