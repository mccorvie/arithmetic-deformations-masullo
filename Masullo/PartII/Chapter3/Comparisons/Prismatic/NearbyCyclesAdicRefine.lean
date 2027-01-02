module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsRational

/-!
# Rational refinements through a specified point

Complete, Theorem II.3.8.4.1, p. 211. We transport a rational chart along a
change of its source and impose an inequality on two of its elements. When
the divisor divides a power of p we need only approximate one element.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
  {B C D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {W : Type u} [CommRing W]

section Points

private theorem through_point {n : ℕ} (a : Fin n → B) (g : B) (l : ℕ)
    (hl : (p : B) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (hw : PlusRing p W) (x : B →+* W) (hx : ∀ i, x g ∣ x (a i)) :
    ∃ (E : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (e : B ⟶ E)
      (y : E →+* W), RationalChart (P := P) e ∧ (∀ i, e.hom g ∣ e.hom (a i)) ∧
      y.comp e.hom.toRingHom = x := by
  obtain ⟨E, e, hE, he, hu⟩ := exists_rationalChart (P := P) a g l hl
  let algW : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) W := (x.comp (algebraMap _ B)).toAlgebra
  let t : B ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) W :=
    CommAlgCat.ofHom { x with commutes' := fun _ ↦ rfl }
  obtain ⟨y, hy, -⟩ := hu _ hw t hx
  exact ⟨E, e, y.hom.toRingHom, ⟨hE, n, a, g, l, hl, he, hu⟩, he,
    congrArg (fun f ↦ f.hom.toRingHom) hy⟩

private theorem point_ext {c : B ⟶ C} (hc : RationalChart (P := P) c)
    (hw : PlusRing p W) {x y : C →+* W}
    (h : y.comp c.hom.toRingHom = x.comp c.hom.toRingHom) : y = x := by
  obtain ⟨_, _, _, _, _, _, hd, hu⟩ := hc
  let algW : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) W := (x.comp (algebraMap _ C)).toAlgebra
  let t : C ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) W :=
    CommAlgCat.ofHom { x with commutes' := fun _ ↦ rfl }
  have hy (r) : y (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) C r) =
      x (algebraMap _ C r) := by
    rw [← c.hom.commutes r]
    exact RingHom.congr_fun h _
  let s : C ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) W :=
    CommAlgCat.ofHom { y with commutes' := hy }
  have hs : c ≫ s = c ≫ t := CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun h))
  exact congrArg (fun f ↦ f.hom.toRingHom)
    ((hu _ hw (c ≫ t) (fun i ↦ map_dvd x (hd i))).unique hs rfl)

end Points

/-- Reimpose the inequalities of a rational chart after changing the source,
retaining both maps into the test ring. -/
theorem rational_reimpose {c : B ⟶ C} (hc : RationalChart (P := P) c)
    (j : B ⟶ D) (hw : PlusRing p W) (x : C →+* W) (z : D →+* W)
    (hz : z.comp j.hom.toRingHom = x.comp c.hom.toRingHom) :
    ∃ (E : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (e : D ⟶ E) (l : C ⟶ E) (y : E →+* W),
      RationalChart (P := P) e ∧ c ≫ l = j ≫ e ∧
      y.comp e.hom.toRingHom = z ∧ y.comp l.hom.toRingHom = x := by
  obtain ⟨n, a, g, k, hk, hd, hu⟩ := hc.2
  have hkD : (p : D) ^ k ∈ Ideal.span (insert (j.hom g) (Set.range (j.hom ∘ a))) := by
    have h : Ideal.span (insert g (Set.range a)) ≤
        (Ideal.span (insert (j.hom g) (Set.range (j.hom ∘ a)))).comap j.hom := by
      apply Ideal.span_le.mpr
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Ideal.subset_span (.inl rfl)
      · exact Ideal.subset_span (.inr ⟨i, rfl⟩)
    simpa only [Ideal.mem_comap, map_pow, map_natCast] using h hk
  have hzD (i) : z (j.hom g) ∣ z ((j.hom ∘ a) i) := by
    change (z.comp j.hom.toRingHom) g ∣ (z.comp j.hom.toRingHom) (a i)
    rw [hz]
    exact map_dvd x (hd i)
  obtain ⟨E, e, y, he, hed, hy⟩ := through_point (j.hom ∘ a) (j.hom g) k hkD hw z hzD
  obtain ⟨l, hl, -⟩ := hu E he.1 (j ≫ e) hed
  refine ⟨E, e, l, y, he, hl, hy, point_ext hc hw ?_⟩
  change y.comp (c ≫ l).hom.toRingHom = _
  rw [hl]
  exact (congrArg (fun f : D →+* W ↦ f.comp j.hom.toRingHom) hy).trans hz

section Approximation

private theorem denominator {c : B ⟶ C} {n k : ℕ} {g : B} {a : Fin n → B}
    (hk : (p : B) ^ k ∈ Ideal.span (insert g (Set.range a)))
    (hd : ∀ i, c.hom g ∣ c.hom (a i)) : c.hom g ∣ (p : C) ^ k := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {c.hom g}).comap c.hom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (hd i)
  simpa only [Ideal.mem_comap, Ideal.mem_span_singleton, map_pow, map_natCast] using h hk

end Approximation

/-- Clear an approximation with a denominator dividing a power of p. -/
theorem rational_fraction {c : B ⟶ C} (hc : RationalChart (P := P) c) (f : C) (k : ℕ) :
    ∃ (t w : B) (m : ℕ), c.hom w ∣ (p : C) ^ m ∧
      c.hom w * (p : C) ^ k ∣ c.hom t - c.hom w * f := by
  obtain ⟨hC, _, a, g, l, hl, hd, hu⟩ := hc
  obtain ⟨t, d, N, ht⟩ := rationalChart_approx a g l hl hC hd hu f k
  refine ⟨t, g ^ d * (p : B) ^ N, l * d + N, ?_, Ideal.mem_span_singleton.mp ht⟩
  rw [map_mul, map_pow, map_pow, map_natCast, pow_add, pow_mul]
  exact mul_dvd_mul_right (pow_dvd_pow_of_dvd (denominator hl hd) d) _

section Inequality

private theorem refine_source {c : B ⟶ C} (hc : RationalChart (P := P) c)
    (hw : PlusRing p W) (x : C →+* W) {s t : B} {m : ℕ}
    (hs : c.hom s ∣ (p : C) ^ m) (hx : x (c.hom s) ∣ x (c.hom t)) :
    ∃ (E : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (v : C ⟶ E) (y : E →+* W), RationalChart (P := P) (c ≫ v) ∧
      (c ≫ v).hom s ∣ (c ≫ v).hom t ∧ y.comp v.hom.toRingHom = x := by
  obtain ⟨n, a, g, l, hl, hd, hu⟩ := hc.2
  let b : Fin (n + 2) → B :=
    Fin.cons ((p : B) ^ (l + m)) (Fin.cons (g * t) (fun i ↦ s * a i))
  let z := x.comp c.hom.toRingHom
  have hz (i) : z (g * s) ∣ z (b i) := by
    rw [map_mul]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i
    · change _ ∣ z ((p : B) ^ (l + m))
      rw [map_pow, map_natCast, pow_add]
      have h₁ := map_dvd x (denominator hl hd)
      have h₂ := map_dvd x hs
      rw [map_pow, map_natCast] at h₁ h₂
      exact mul_dvd_mul h₁ h₂
    · change _ ∣ z (g * t)
      rw [map_mul]
      exact mul_dvd_mul_left _ hx
    · change _ ∣ z (s * a r)
      rw [map_mul, mul_comm (z g)]
      exact mul_dvd_mul_left _ (map_dvd x (hd r))
  obtain ⟨E, e, y, he, hb, hy⟩ := through_point b (g * s) (l + m)
    (Ideal.subset_span (.inr ⟨0, rfl⟩)) hw z hz
  have hp : e.hom g * e.hom s ∣ (p : E) ^ (l + m) := by
    simpa only [b, Fin.cons_zero, map_mul, map_pow, map_natCast] using hb 0
  obtain ⟨w, hwE⟩ := hp
  have hr := he.1.2.1.pow (l + m)
  rw [hwE] at hr
  have ha (i) : e.hom g ∣ e.hom (a i) := by
    apply hr.of_mul_left.of_mul_right.left.dvd_cancel_left.mp
    rw [mul_comm (e.hom s) (e.hom g)]
    simpa only [b, Fin.cons_succ, map_mul] using hb i.succ.succ
  obtain ⟨v, hv, -⟩ := hu E he.1 e ha
  refine ⟨E, v, y, hv.symm ▸ he, ?_, point_ext hc hw ?_⟩
  · rw [hv]
    apply hr.of_mul_left.of_mul_left.left.dvd_cancel_left.mp
    simpa only [b, Fin.cons_succ, Fin.cons_zero, map_mul] using hb (Fin.succ 0)
  · change y.comp (c ≫ v).hom.toRingHom = _
    rw [hv]
    exact hy

private theorem refine_power {c : B ⟶ C} (hc : RationalChart (P := P) c)
    (hw : PlusRing p W) (x : C →+* W) {f : C} {k : ℕ} (hx : (p : W) ^ k ∣ x f) :
    ∃ (E : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (v : C ⟶ E) (y : E →+* W), RationalChart (P := P) (c ≫ v) ∧
      (p : E) ^ k ∣ v.hom f ∧ y.comp v.hom.toRingHom = x := by
  obtain ⟨t, w, m, hwc, ht⟩ := rational_fraction hc f k
  let s := w * (p : B) ^ k
  have hs : c.hom s ∣ (p : C) ^ (m + k) := by
    dsimp only [s]
    rw [map_mul, map_pow, map_natCast, pow_add]
    exact mul_dvd_mul_right hwc _
  have hxt : x (c.hom s) ∣ x (c.hom t) := by
    have h := map_dvd x ht
    rw [map_sub, map_mul, map_mul, map_pow, map_natCast] at h
    dsimp only [s]
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    exact (dvd_sub_left (mul_dvd_mul_left _ hx)).mp h
  obtain ⟨E, v, y, hv, hd, hy⟩ := refine_source hc hw x hs hxt
  refine ⟨E, v, y, hv, ?_, hy⟩
  have h := map_dvd v.hom ht
  rw [map_sub, map_mul, map_mul, map_pow, map_natCast] at h
  dsimp only [s] at hd
  rw [map_mul, map_pow, map_natCast] at hd
  obtain ⟨u, hu⟩ := hwc
  have hr := hv.1.2.1.pow m
  have hum := congrArg v.hom hu
  rw [map_pow, map_natCast, map_mul] at hum
  rw [hum] at hr
  exact hr.of_mul_left.left.dvd_cancel_left.mp ((dvd_sub_right hd).mp h)

end Inequality

/-- Impose a divisibility true at the point, with a divisor bounded below
by a power of p, staying rational over the original source. -/
theorem rational_inequality {c : B ⟶ C} (hc : RationalChart (P := P) c)
    (hw : PlusRing p W) (x : C →+* W) {a b : C} {k : ℕ}
    (ha : a ∣ (p : C) ^ k) (hx : x a ∣ x b) :
    ∃ (E : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (v : C ⟶ E) (y : E →+* W), RationalChart (P := P) (c ≫ v) ∧
      v.hom a ∣ v.hom b ∧ y.comp v.hom.toRingHom = x := by
  obtain ⟨q, hq⟩ := ha
  rw [mul_comm] at hq
  have h (T : Type u) [CommRing T] (f : C →+* T) : (p : T) ^ k = f q * f a := by
    simpa only [map_pow, map_natCast, map_mul] using congrArg f hq
  have hxq : (p : W) ^ k ∣ x (q * b) := by
    rw [h W x, map_mul]
    exact mul_dvd_mul_left _ hx
  obtain ⟨E, v, y, hv, hd, hy⟩ := refine_power hc hw x hxq
  have hr := hv.1.2.1.pow k
  rw [h E v.hom.toRingHom] at hr hd
  rw [map_mul] at hd
  exact ⟨E, v, y, hv, hr.of_mul_left.left.dvd_cancel_left.mp hd, hy⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
