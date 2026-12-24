module

public import Masullo.PartII.Chapter3.PrimewiseComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ReducedFreeNerve_Imports

/-!
# Regularity and `p`-completeness of the reduced Čech–Alexander nerve

Complete, Theorem II.3.8.2.1, pp. 207–208.

Over a completed normalized global prism `(A, I, J_p)` with joint completion `B`,
reducing a Čech–Alexander marked prism nerve `F'` modulo `IB` yields terms on which
`p` is regular and which are classically `p`-adically complete.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti

universe u

section

-- Base change along A → A/I preserves the flatness needed to transport p-regularity.
private theorem regular_mod_map {A T : Type*} [CommRing A] [CommRing T]
    (I : Ideal A) [IsAddTorsionFree (A ⧸ I)] (c : A →+* T) (hf : c.Flat) (p : Nat.Primes) :
    IsLeftRegular (p.val : T ⧸ I.map c) := by
  let := (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).toAlgebra
  have : Module.Flat (A ⧸ I) (T ⧸ I.map c) := RingHom.flat_quotientMap c hf I
  have : HasUniqueDiv (A ⧸ I) := IsAddTorsionFree.hasUniqueDiv
  have hp : IsLeftRegular (p.val : A ⧸ I) :=
    isLeftRegular_natCast.mpr (nsmul_right_injective p.property.ne_zero)
  simpa only [map_natCast] using (hp.isSMulRegular.of_flat (S := T ⧸ I.map c)).isLeftRegular

-- The cokernel argument also works for the zero ideal, using multiplication by zero.
private theorem complete_mod_principal {T : Type*} [CommRing T] {K : Ideal T} {p : ℕ}
    (hc : IsAdicComplete (Ideal.span {(p : T)} ⊔ K) T) (hK : ∃ d : T, K = Ideal.span {d})
    (hp : IsLeftRegular (p : T ⧸ K)) :
    IsAdicComplete (Ideal.span {(p : T ⧸ K)}) (T ⧸ K) := by
  have hT : TauCeti.IsDerivedComplete (Ideal.span {(p : T)}) T :=
    (TauCeti.IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(p : T)} ⊔ K)).of_le le_sup_left
  have hr : IsSMulRegular (T ⧸ K) (p : T) := by
    rw [← isSMulRegular_algebraMap_iff (T ⧸ K), map_natCast]
    exact hp.isSMulRegular
  apply (IsAdicComplete.span_natCast_iff (R := T) p).mp
  obtain ⟨d, rfl⟩ := hK
  rw [← Ideal.range_mul' d] at hr ⊢
  exact hT.isAdicComplete_quotient_range_of_isSMulRegular hT (LinearMap.mul T T d) hr

end

/-- Paper: Complete Theorem II.3.8.2.1, pp. 207–208.
Reducing each degree of a Čech–Alexander marked diagram `F'` modulo the extended
ideal `IB` produces a `p`-torsion-free, classically `p`-adically complete ring. -/
theorem free_mod_IB_regular {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N' : Normalization G} {v' : Chart G R} {p : Nat.Primes}
    (F' : MarkedDiagram N' v' p) (hF : F'.IsCechAlexander) (q : SimplexCategory) :
    let B := CompletedBase G p
    let IB := Ideal.map (toCompletedBase G p) G.I
    let T := F'.algebras.obj q
    let S := T ⧸ IB.map (algebraMap B T)
    IsLeftRegular (p.val : S) ∧ IsAdicComplete (Ideal.span {(p.val : S)}) S := by
  dsimp only
  rw [Ideal.map_map]
  obtain ⟨hc, hf⟩ := cechAlexander_complete_flat F' hF q
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hc
  have := N'.torsionFree
  have hp := regular_mod_map G.I _ hf p
  refine ⟨hp, complete_mod_principal hc ?_ hp⟩
  rcases N'.principal with h | ⟨_, _, h⟩
  · exact ⟨0, by rw [h, Ideal.map_bot, Ideal.span_singleton_eq_bot.mpr rfl]⟩
  · rw [h, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩

end Masullo.ADIV.PrimeComparison
