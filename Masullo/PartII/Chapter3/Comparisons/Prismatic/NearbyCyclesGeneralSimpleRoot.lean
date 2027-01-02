module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtaleHensel
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# Lifting the monic equation through the special fibre
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open Polynomial AdicConstants

variable {p : ℕ} {A R W V : Type u} [CommRing A] [CommRing R] [CommRing W] [CommRing V]

/-- Lift a standard étale point modulo p to a monic equation over the base,
retaining the reduction of the distinguished root. -/
theorem lift_simple (hw : PlusRing p W) (q : A →+* R) (hq : Function.Surjective q)
    (a : W →+* V) (ha : Function.Surjective a) (hl : IsLocalHom a)
    (hker : ∀ t, a t = 0 ↔ (p : W) ∣ t) (x : A →+* W) (x0 : R →+* V)
    (hx : x0.comp q = a.comp x) {F G : R[X]} (hm : F.Monic) {z : V}
    (hf : F.eval₂ x0 z = 0) (hd : IsUnit (F.derivative.eval₂ x0 z))
    (hg : IsUnit (G.eval₂ x0 z)) :
    ∃ (H L : A[X]) (t : W), H.map q = F ∧ L.map q = G ∧ H.Monic ∧
      a t = z ∧ H.eval₂ x t = 0 ∧ IsUnit (L.eval₂ x t) := by
  obtain ⟨H, hH, _, hmH⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective hq F) hm
  obtain ⟨L, hL⟩ := (mem_lifts _).mp (mem_lifts_of_surjective hq G)
  obtain ⟨y, hy⟩ := ha z
  have eq (K : A[X]) : a ((K.map x).eval y) = (K.map q).eval₂ x0 z := by
    rw [eval_map, hom_eval₂, hy, eval₂_map, hx]
  have h1 : IsUnit ((H.map x).derivative.eval y) := by
    apply isUnit_of_map_unit a
    rw [derivative_map, eq, ← derivative_map, hH]
    exact hd
  have h2 : IsUnit ((L.map x).eval y) := by
    apply isUnit_of_map_unit a
    rw [eq, hL]
    exact hg
  have h3 : (p : W) ^ (2 * 0 + 1) ∣ (H.map x).eval y := by
    rw [show 2 * 0 + 1 = 1 by rfl, pow_one, ← hker, eq, hH]
    exact hf
  obtain ⟨t, ht, ht1, ht2⟩ := etale_hensel (F := H.map x) (G := L.map x)
    (k := 0) (y := y) hw h1.dvd h2.dvd h3
  rw [zero_add, pow_one, ← hker, map_sub, sub_eq_zero, hy] at ht1
  rw [eval_map] at ht
  rw [pow_zero, eval_map] at ht2
  exact ⟨H, L, t, hH, hL, hmH, ht1, ht, isUnit_of_dvd_one ht2⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
