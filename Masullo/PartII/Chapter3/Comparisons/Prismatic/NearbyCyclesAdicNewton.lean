module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import Mathlib.Algebra.Polynomial.Derivative
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtaleHensel
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicRefine
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsRational

/-!
# Newton lifting on the last rational chart

Complete, Theorem II.3.8.4.1, p. 211. Starting with the numerator of the
approximate root and its denominator, use rational refinements through the
given point to obtain a Newton approximation in the chart itself. Each
refinement keeps the composite rational over the same finite étale algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Polynomial

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
  {D E T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {W : Type u} [CommRing W] {k : ℕ}

section Bounds

private theorem transport_bound {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} (ha : a ∣ (p : R) ^ k) : f a ∣ (p : S) ^ k := by
  simpa only [map_pow, map_natCast] using map_dvd f ha

private theorem impose_bounds {e : D ⟶ E} (he : RationalChart (P := P) e)
    (hw : PlusRing p W) (x : E →+* W) {a b f : E} (ha : x a ∣ (p : W) ^ k)
    (hb : x b ∣ (p : W) ^ k) (hf : (p : W) ^ (2 * k + 1) ∣ x f) :
    ∃ (Z : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (v : E ⟶ Z) (y : Z →+* W),
      RationalChart (P := P) (e ≫ v) ∧ y.comp v.hom.toRingHom = x ∧
      v.hom a ∣ (p : Z) ^ k ∧ v.hom b ∣ (p : Z) ^ k ∧
      (p : Z) ^ (2 * k + 1) ∣ v.hom f := by
  obtain ⟨U, i, hi⟩ := exists_bound (P := P) a k
  obtain ⟨u, hu⟩ := hi.lift hw x ha
  obtain ⟨V, j, hj⟩ := exists_bound (P := P) (i.hom b) k
  obtain ⟨w, hwj⟩ := hj.lift hw u ((RingHom.congr_fun hu b).symm ▸ hb :
    u (i.hom b) ∣ (p : W) ^ k)
  have hv := rational_comp_arbitrary_bound (rational_comp_arbitrary_bound he hi) hj
  have hwf : w.comp (i ≫ j).hom.toRingHom = x :=
    (congrArg (fun t : U →+* W ↦ t.comp i.hom.toRingHom) hwj).trans hu
  have hd : w ((p : V) ^ (2 * k + 1)) ∣ w ((i ≫ j).hom f) := by
    rw [map_pow, map_natCast]
    exact (RingHom.congr_fun hwf f).symm ▸ hf
  obtain ⟨Z, l, y, hl, hlf, hy⟩ :=
    rational_inequality hv hw w (dvd_refl ((p : V) ^ (2 * k + 1))) hd
  rw [map_pow, map_natCast] at hlf
  refine ⟨Z, i ≫ j ≫ l, y, ?_, ?_, transport_bound (j ≫ l).hom.toRingHom hi.2.1,
    transport_bound l.hom.toRingHom hj.2.1, hlf⟩
  · rwa [Category.assoc, Category.assoc] at hl
  · exact (congrArg (fun t : V →+* W ↦ t.comp (i ≫ j).hom.toRingHom) hy).trans hwf

end Bounds

section Equations

private theorem solve_at {e : D ⟶ E} (he : RationalChart (P := P) e)
    (hw : PlusRing p W) (x : E →+* W) (l : T ⟶ E) (t : E) {F G : T[X]}
    (hd : x (F.derivative.eval₂ l.hom.toRingHom t) ∣ (p : W) ^ k)
    (hg : x (G.eval₂ l.hom.toRingHom t) ∣ (p : W) ^ k)
    (hf : (p : W) ^ (2 * k + 1) ∣ x (F.eval₂ l.hom.toRingHom t)) :
    ∃ (Z : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (v : E ⟶ Z) (y : Z →+* W) (z : Z),
      RationalChart (P := P) (e ≫ v) ∧ y.comp v.hom.toRingHom = x ∧
      F.eval₂ (l ≫ v).hom.toRingHom z = 0 ∧ G.eval₂ (l ≫ v).hom.toRingHom z ∣ (p : Z) ^ k := by
  obtain ⟨Z, v, y, hv, hy, h₁, h₂, h₃⟩ := impose_bounds he hw x hd hg hf
  let m := (l ≫ v).hom.toRingHom
  have hm (A : T[X]) : (A.map m).eval (v.hom t) = v.hom (A.eval₂ l.hom.toRingHom t) := by
    rw [eval_map]
    exact (hom_eval₂ A l.hom.toRingHom v.hom.toRingHom t).symm
  obtain ⟨z, hz, -, hu⟩ := etale_hensel (F := F.map m) (G := G.map m) (k := k)
    (y := v.hom t) hv.1 (by rw [derivative_map, hm]; exact h₁)
    (by rw [hm]; exact h₂) (by rw [hm]; exact h₃)
  rw [eval_map] at hz hu
  exact ⟨Z, v, y, z, hv, hy, hz, hu⟩

end Equations

/-- Realize the approximate value as a quotient, impose all three Newton
bounds, then lift to an exact solution with the required open condition. -/
theorem newton_chart [IsDomain W] {e : D ⟶ E} (he : RationalChart (P := P) e)
    (hw : PlusRing p W) (y : E →+* W) (l : T ⟶ E) (x : T →+* W)
    (hx : y.comp l.hom.toRingHom = x)
    {a r : E} {m : ℕ} {u : W} (ha : a ∣ (p : E) ^ m) (hn : y a ≠ 0)
    (hr : y r = y a * u) {F G : T[X]}
    (hd : F.derivative.eval₂ x u ∣ (p : W) ^ k) (hg : G.eval₂ x u ∣ (p : W) ^ k)
    (hf : (p : W) ^ (2 * k + 1) ∣ F.eval₂ x u) :
    ∃ (Z : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (v : E ⟶ Z) (w : Z →+* W) (z : Z),
      RationalChart (P := P) (e ≫ v) ∧ w.comp v.hom.toRingHom = y ∧
      F.eval₂ (l ≫ v).hom.toRingHom z = 0 ∧ G.eval₂ (l ≫ v).hom.toRingHom z ∣ (p : Z) ^ k := by
  obtain ⟨U, i, b, hi, ⟨t, ht⟩, hb⟩ := rational_inequality he hw y ha (show y a ∣ y r from ⟨u, hr⟩)
  have hbi (f : E) : b (i.hom f) = y f := RingHom.congr_fun hb f
  have hbt : b t = u := by
    apply mul_left_cancel₀ hn
    rw [← hr, ← hbi r, ht, map_mul, hbi]
  have hbx : b.comp (l ≫ i).hom.toRingHom = x :=
    (congrArg (fun f : E →+* W ↦ f.comp l.hom.toRingHom) hb).trans hx
  have h (A : T[X]) : b (A.eval₂ (l ≫ i).hom.toRingHom t) = A.eval₂ x u := by
    rw [hom_eval₂, hbx, hbt]
  obtain ⟨Z, v, w, z, hv, hwv, hz, hu⟩ := solve_at (F := F) (G := G) (k := k)
    hi hw b (l ≫ i) t (by rwa [h]) (by rwa [h]) (by rwa [h])
  rw [Category.assoc] at hv hz hu
  exact ⟨Z, i ≫ v, w, z, hv,
    (congrArg (fun f : U →+* W ↦ f.comp i.hom.toRingHom) hwv).trans hb, hz, hu⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
