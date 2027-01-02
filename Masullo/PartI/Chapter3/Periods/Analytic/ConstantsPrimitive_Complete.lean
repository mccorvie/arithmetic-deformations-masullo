module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# Annihilation by the full Witt ideal

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
For a derived p-complete module it suffices to show that Teichmüller
representatives of the nonunits act trivially modulo p. First use
factorization of nonunits to divide their images indefinitely. Then
apply the same argument to the successive tails of a Witt vector.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open TauCeti
open scoped Pointwise

section
variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {p : A}

private theorem vanishes_of_divides (hc : IsDerivedComplete (Ideal.span {p}) M)
    (S : Set M) (hd : ∀ v ∈ S, ∃ w ∈ S, v = p • w) (x : M) (hx : x ∈ S) : x = 0 := by
  have hs : S ⊆ (LinearMap.range (0 : M →ₗ[A] M) : Set M) + p • S := by
    intro v hv
    obtain ⟨w, hw, he⟩ := hd v hv
    exact ⟨0, Submodule.zero_mem _, _, Set.smul_mem_smul_set hw,
      (zero_add _).trans he.symm⟩
  obtain ⟨y,hy⟩ := hc.subset_range_of_subset_range_add_smul hc
    (Ideal.mem_span_singleton_self p) 0 hs hx
  exact hy.symm

end

section Witt

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]
    {A : Type*} [CommRing A] (f : WittVector p R →+* A)
    {M : Type*} [AddCommGroup M] [Module A M]

private theorem teich_vanish (hc : IsDerivedComplete (Ideal.span {(p : A)}) M)
    (hd : ∀ x : R, ¬ IsUnit x → ∀ m : M, ∃ n : M, f (WittVector.teichmuller p x) • m = (p : A) • n)
    (x : R) (hx : ¬ IsUnit x) (m : M) : f (WittVector.teichmuller p x) • m = 0 := by
  let S : Set M := {v | ∃ y : R, ¬ IsUnit y ∧ ∃ z : M, v = f (WittVector.teichmuller p y) • z}
  refine vanishes_of_divides hc S ?_ _ ⟨x, hx, m, rfl⟩
  rintro _ ⟨y, hy, z, rfl⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := tilted_nonunit_factors p y hy
  obtain ⟨w, hw⟩ := hd b hb z
  refine ⟨_, ⟨a, ha, w, rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_smul, hw, smul_comm]

/-- Paper: BMS Theorem 5.7, p. 47. The annihilator of a derived p-complete module
contains the Witt ideal if its reduction modulo p is killed by the nonunits. -/
theorem witt_vanish_of_mod_p (hc : IsDerivedComplete (Ideal.span {(p : A)}) M)
    (hd : ∀ x : R, ¬ IsUnit x → ∀ m : M, ∃ n : M, f (WittVector.teichmuller p x) • m = (p : A) • n)
    (x : WittVector p R) (hx : ∀ n, ¬ IsUnit (x.coeff n)) (m : M) : f x • m = 0 := by
  let S : Set M := {v | ∃ y : WittVector p R, (∀ i, ¬ IsUnit (y.teichmullerCoeff i)) ∧ v = f y • m}
  refine vanishes_of_divides hc S ?_ _ ⟨x, ?_, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, he, hz⟩ := WittVector.exists_eq_teichmuller_add_natCast_mul y
    refine ⟨_, ⟨z, fun i => by rw [hz]; exact hy _, rfl⟩, ?_⟩
    conv => lhs; rw [he]
    rw [map_add, map_mul, map_natCast, add_smul, teich_vanish f hc hd _ (hy 0), zero_add, mul_smul]
  · intro i hi
    apply hx i
    rw [← WittVector.teichmullerCoeff_pow]
    exact hi.pow _

end Witt

/-! ### Derived completeness and finite presentations -/

open scoped TensorProduct

/-- Finite presentations over a derived complete ring give derived complete modules. -/
theorem presentation_complete {R : Type*} [CommRing R] (I : Ideal R)
    (hc : IsDerivedComplete I R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] : IsDerivedComplete I M := by
  obtain ⟨n,K,e,hK⟩ := Module.FinitePresentation.exists_fin R M
  obtain ⟨m,g,hg⟩ := K.fg_iff_exists_fin_linearMap.mp hK
  have h (i : ℕ) : IsDerivedComplete I (Fin i → R) :=
    IsDerivedComplete.pi (fun _ => hc)
  have hq := (h m).quotient_range (h n) g
  rw [hg] at hq
  exact hq.of_linearEquiv e.symm

/-- Scalar extension of a finite module over a noetherian ring is derived
complete when its new coefficient ring is derived complete. -/
theorem extend_finite_complete {R S : Type 1} [CommRing R] [CommRing S]
    [IsNoetherianRing R] (f : R →+* S) (I : Ideal S) (hc : IsDerivedComplete I S)
    (M : ModuleCat.{1} R) [Module.Finite R M] :
    TauCeti.IsDerivedComplete I ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  let := Module.finitePresentation_of_finite R M
  exact presentation_complete I hc (S ⊗[R] M)

/-- Raising the ring universe preserves derived completeness for a principal ideal. -/
theorem lift_complete {R : Type} [CommRing R] (r : R)
    (hc : IsDerivedComplete (Ideal.span {r}) R) :
    IsDerivedComplete (Ideal.span {ULift.up.{1} r}) (ULift.{1} R) := by
  rw [isDerivedComplete_span_singleton_iff] at hc ⊢
  let e : (ℕ → R) ≃ (ℕ → ULift.{1} R) :=
    ⟨fun x n => ULift.up (x n), fun y n => (y n).down, fun _ => rfl, fun _ => rfl⟩
  have he : ⇑(telescope (ULift.{1} R) (ULift.up.{1} r)) = e ∘ telescope R r ∘ e.symm := by
    funext x n
    simp only [Function.comp_apply, telescope_apply]
    change _ = ULift.up (telescope R r (e.symm x) n)
    rw [telescope_apply]
    rfl
  rw [he]
  exact e.bijective.comp (hc.comp e.symm.bijective)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
