module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Bounds

/-!
# Rational bounds after the last analytic chart

Complete, Theorem II.3.8.4.1, p. 211. Approximation to precision k + 1
suffices to impose a bound at precision k on any element of a rational
chart. Clearing the approximation denominator and adjoining a power of
p give a single open rational presentation over the preceding ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory

universe u

section Algebra

variable {R D : Type u} [CommRing R] [CommRing D] {p k : ℕ}

private theorem perturb_dvd (hD : PlusRing p D) {f : D} (z : D)
    (hf : f ∣ (p : D) ^ k) : f + (p : D) ^ (k + 1) * z ∣ (p : D) ^ k := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  obtain ⟨w, hw⟩ := hf
  have hunit := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson
    (Ideal.span {(p : D)}) (Ideal.mem_span_singleton_self _)) (w * z)
  have he : f + (p : D) ^ (k + 1) * z = f * ((p : D) * (w * z) + 1) := by
    rw [mul_add, mul_one, add_comm, pow_succ, hw]
    ac_rfl
  rw [he, hunit.mul_right_dvd]
  exact ⟨w, hw⟩

private theorem regular_of_dvd_power (hD : PlusRing p D) {x : D} (hx : x ∣ (p : D) ^ k) :
    IsRegular x := by
  obtain ⟨y, hy⟩ := hx
  have hr := hD.2.1.pow k
  rw [hy] at hr
  exact hr.of_mul_left

private theorem cleared_bound_iff (hD : PlusRing p D) {u x f z : D} {s : ℕ}
    (hu : u ∣ (p : D) ^ s) (hx : x = u * (f + (p : D) ^ (k + 1) * z)) :
    f ∣ (p : D) ^ k ↔ x ∣ u * (p : D) ^ k := by
  rw [hx, (regular_of_dvd_power hD hu).left.dvd_cancel_left]
  refine ⟨perturb_dvd hD z, fun h ↦ ?_⟩
  simpa only [mul_neg, add_neg_cancel_right] using perturb_dvd hD (-z) h

private theorem chart_denominator {n l : ℕ} {g : R} {a : Fin n → R}
    (hl : (p : R) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (t : R →+* D) (ht : ∀ i, t g ∣ t (a i)) : t g ∣ (p : D) ^ l := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {t g}).comap t := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (ht i)
  have hm : t ((p : R) ^ l) ∈ Ideal.span {t g} := h hl
  rwa [Ideal.mem_span_singleton, map_pow, map_natCast] at hm

private theorem cancel_product (hD : PlusRing p D) {n L : ℕ} {g x y : D} {a : Fin n → D}
    (h : g * x ∣ (p : D) ^ L) (hy : g * x ∣ g * y) (ha : ∀ i, g * x ∣ a i * x) :
    x ∣ y ∧ ∀ i, g ∣ a i := by
  have hr := regular_of_dvd_power hD h
  refine ⟨hr.of_mul_left.left.dvd_cancel_left.mp hy, fun i ↦ ?_⟩
  exact hr.of_mul_right.left.dvd_cancel_left.mp
    (by rw [mul_comm x g, mul_comm x (a i)]; exact ha i)

end Algebra

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}
  {T A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

section Composite

private theorem map_power_bound {c : T ⟶ A} {x : T} {l : ℕ}
    (t : A ⟶ B) (h : c.hom x ∣ (p : A) ^ l) : (c ≫ t).hom x ∣ (p : B) ^ l := by
  have ht := map_dvd t.hom h
  rw [map_pow, map_natCast] at ht
  exact ht

private theorem mapped_bound_iff {c : T ⟶ A} {u x : T} {f z : A} {s k : ℕ}
    (hu : c.hom u ∣ (p : A) ^ s)
    (hx : c.hom x = c.hom u * (f + (p : A) ^ (k + 1) * z))
    {D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (hD : PlusRing p D)
    (t : A ⟶ D) :
    t.hom f ∣ (p : D) ^ k ↔ (c ≫ t).hom x ∣ (c ≫ t).hom u * (p : D) ^ k := by
  apply cleared_bound_iff hD (s := s) (z := t.hom z)
  · exact map_power_bound t hu
  · change t.hom (c.hom x) = t.hom (c.hom u) * _
    rw [hx, map_mul, map_add, map_mul, map_pow, map_natCast]

/-- A cleared approximation to f at precision k + 1 suffices to compose
the rational presentation with the domain where f divides p^k. -/
theorem rational_comp_bound_of_approximation {c : T ⟶ A} {d : A ⟶ B} {f : A} {k n l : ℕ}
    (hd : Bound d f k) {a : Fin n → T} {g : T}
    (hl : (p : T) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (hg : ∀ i, c.hom g ∣ c.hom (a i))
    (hc : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! v : A ⟶ D, c ≫ v = t)
    {e N : ℕ} {x : T} {z : A}
    (hx : c.hom x = c.hom (g ^ e * (p : T) ^ N) * (f + (p : A) ^ (k + 1) * z)) :
    RationalChart (P := P) (c ≫ d) := by
  let u := g ^ e * (p : T) ^ N
  let s := e * l + N
  have hgp : c.hom g ∣ (p : A) ^ l := chart_denominator hl c.hom.toRingHom hg
  have hu : c.hom u ∣ (p : A) ^ s := by
    dsimp only [u, s]
    rw [map_mul, map_pow, map_pow, map_natCast, pow_add, pow_mul']
    exact mul_dvd_mul_right (pow_dvd_pow_of_dvd hgp e) _
  let b : Fin (n + 2) → T := Fin.cons ((p : T) ^ (l + (s + k)))
    (Fin.cons (g * (u * (p : T) ^ k)) (fun i ↦ a i * x))
  refine ⟨hd.1, n + 2, b, g * x, l + (s + k), Ideal.subset_span (.inr ⟨0, rfl⟩), ?_, ?_⟩
  · have hxb := (mapped_bound_iff hu hx hd.1 d).mp hd.2.1
    intro i
    rw [map_mul]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i
    · change _ ∣ (c ≫ d).hom ((p : T) ^ (l + (s + k)))
      rw [map_pow, map_natCast, pow_add, pow_add]
      exact mul_dvd_mul (map_power_bound d hgp)
        (hxb.trans (mul_dvd_mul_right (map_power_bound d hu) _))
    · change _ ∣ (c ≫ d).hom (g * (u * (p : T) ^ k))
      rw [map_mul, map_mul, map_pow, map_natCast]
      exact mul_dvd_mul_left _ hxb
    · change _ ∣ (c ≫ d).hom (a r * x)
      rw [map_mul]
      exact mul_dvd_mul_right (map_dvd d.hom (hg r)) _
  · intro D hD t ht
    have h : t.hom x ∣ t.hom u * (p : D) ^ k ∧ ∀ i, t.hom g ∣ t.hom (a i) := by
      apply cancel_product hD (L := l + (s + k)) (a := fun i ↦ t.hom (a i))
      · simpa only [b, Fin.cons_zero, map_mul, map_pow, map_natCast] using ht 0
      · simpa only [b, Fin.cons_succ, Fin.cons_zero, map_mul, map_pow, map_natCast] using
          ht (Fin.succ 0)
      · intro i
        simpa only [b, Fin.cons_succ, map_mul] using ht i.succ.succ
    obtain ⟨v, hv, hvu⟩ := hc D hD t h.2
    have hf : v.hom f ∣ (p : D) ^ k := by
      rw [mapped_bound_iff hu hx hD v, hv]
      exact h.1
    obtain ⟨w, hw, hwu⟩ := hd.2.2 D hD v hf
    exact ⟨w, (Category.assoc c d w).trans ((congrArg (c ≫ ·) hw).trans hv),
      fun r hr ↦ hwu r (hvu _ ((Category.assoc c d r).symm.trans hr))⟩

end Composite

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Every analytic basis object
admits rational refinements representing bounds, given approximation on
rational charts of plus rings and representability of individual bounds.
The finite étale step supplies the plus ring at the source of the last chart. -/
theorem hasBounds_of_approximation
    (approx : ∀ (T A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (c : T ⟶ A),
      PlusRing p T → PlusRing p A → ∀ (n : ℕ) (a : Fin n → T) (g : T) (l : ℕ),
      (p : T) ^ l ∈ Ideal.span (insert g (Set.range a)) →
      (∀ i, c.hom g ∣ c.hom (a i)) →
      (∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
        ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! v : A ⟶ D, c ≫ v = t) →
      ∀ (f : A) (m : ℕ), ∃ (e N : ℕ) (x : T) (z : A),
        c.hom x = c.hom (g ^ e * (p : T) ^ N) * (f + (p : A) ^ m * z))
    (bounds : ∀ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p A →
      ∀ (f : A) (k : ℕ), ∃ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (d : A ⟶ B), Bound d f k)
    (U : AdicEt (eta X)) : HasBounds U := by
  obtain ⟨T, c, hc⟩ := exists_lastChart U
  have h : PlusRing p T ∧ RationalChart (P := P) c := by
    obtain ⟨_, _, _, _, _, _, _, _, hb, hrat, _⟩ := hc
    exact ⟨hb.1, hrat⟩
  obtain ⟨hT, hrat⟩ := h
  obtain ⟨hA, n, a, g, l, hl, hg, hu⟩ := hrat
  intro f k
  obtain ⟨B, d, hd⟩ := bounds _ hA f k
  obtain ⟨e, N, x, z, hx⟩ := approx T _ c hT hA n a g l hl hg hu f (k + 1)
  exact ⟨B, d, hd, hc.refine d (rational_comp_bound_of_approximation hd hl hg hu hx)⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
