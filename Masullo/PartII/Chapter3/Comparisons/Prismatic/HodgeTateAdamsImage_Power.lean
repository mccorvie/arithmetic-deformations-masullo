module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# A criterion for an integral universally injective morphism

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. An affine map in characteristic p on the source has this property once the pth powers lift.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory AlgebraicGeometry

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
  (p : ℕ) [Fact p.Prime]

theorem power_integral (h : ∀ t, ∃ x, f x = t ^ p) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom f)) := by
  apply IsIntegralHom.SpecMap_iff.mpr
  let := f.toAlgebra
  intro t
  change IsIntegral A (t : B)
  apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
  obtain ⟨x,hx⟩ := h t
  rw [← hx]
  exact isIntegral_algebraMap

theorem power_field {K : Type u} [Field K] (hp : (p : B) = 0)
    (h : ∀ t, ∃ x, f x = t ^ p) (a b : B →+* K)
    (hprev : ∀ x, a (f x) = b (f x)) : a = b := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (R := K) (Fact.out : p.Prime)).mpr
    ((map_natCast a p).symm.trans ((congrArg a hp).trans (map_zero a)))
  apply RingHom.ext
  intro t
  obtain ⟨x,hx⟩ := h t
  apply frobenius_inj K p
  change (a t) ^ p = (b t) ^ p
  rw [← map_pow, ← map_pow, ← hx, hprev]

theorem power_universallyInjective (hp : (p : B) = 0) (h : ∀ t, ∃ x, f x = t ^ p) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom f)) := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro K _ g k hg
  let a := Spec.preimage g
  let b := Spec.preimage k
  have he : CommRingCat.ofHom f ≫ a = CommRingCat.ofHom f ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    unfold a b
    rw [Spec.map_preimage, Spec.map_preimage]
    exact hg
  have e : a = b := by
    apply CommRingCat.hom_ext
    exact power_field f p hp h a.hom b.hom
      (fun x => congrArg (fun z => CommRingCat.Hom.hom z x) he)
  exact (Spec.map_preimage g).symm.trans
    ((congrArg Spec.map e).trans (Spec.map_preimage k))

end Masullo.ADIV.PrimeComparison.HodgeTateChart
