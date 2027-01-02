module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Bounds

/-!
# Composing a rational chart with a bound from its source

For a final rational map with denominator g we can impose a further
bound f ∣ p^k coming from the preceding ring. Use denominator gf and
numerators f aᵢ, g p^k and p^(l+k), where p^l belongs to (g, aᵢ).
The last numerator ensures openness and allows cancellation in plus rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Opposite AlgebraicGeometry

universe u

section Algebra

variable {R D : Type u} [CommRing R] [CommRing D] {n : ℕ}

private theorem denominator (p l : ℕ) (g : R) (a : Fin n → R)
    (hl : (p : R) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (t : R →+* D) (ht : ∀ i, t g ∣ t (a i)) : t g ∣ (p : D) ^ l := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {t g}).comap t := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (ht i)
  have hm : t ((p : R) ^ l) ∈ Ideal.span {t g} := h hl
  rwa [Ideal.mem_span_singleton, map_pow, map_natCast] at hm

private theorem cancel_bound (p l k : ℕ) (f g : D) (a : Fin n → D)
    (hp : IsRegular (p : D)) (h : g * f ∣ (p : D) ^ (l + k))
    (hf : g * f ∣ g * (p : D) ^ k) (ha : ∀ i, g * f ∣ a i * f) :
    f ∣ (p : D) ^ k ∧ ∀ i, g ∣ a i := by
  obtain ⟨z, hz⟩ := h
  have hr := hp.pow (l + k)
  rw [hz] at hr
  have hgf := hr.of_mul_left
  refine ⟨hgf.of_mul_left.left.dvd_cancel_left.mp hf, fun i ↦ ?_⟩
  exact hgf.of_mul_right.left.dvd_cancel_left.mp
    (by rw [mul_comm f g, mul_comm f (a i)]; exact ha i)

end Algebra

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}
  {T A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

section Composite

private theorem universal {c : T ⟶ A} {d : A ⟶ B} {f : T} {k n : ℕ}
    (hd : Bound d (c.hom f) k) (g : T) (a : Fin n → T)
    (hc : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! z : A ⟶ D, c ≫ z = t)
    (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (hD : PlusRing p D)
    (t : T ⟶ D) (ht : t.hom f ∣ (p : D) ^ k ∧ ∀ i, t.hom g ∣ t.hom (a i)) :
    ∃! w : B ⟶ D, (c ≫ d) ≫ w = t := by
  obtain ⟨z, hz, hu⟩ := hc D hD t ht.2
  have h : z.hom (c.hom f) ∣ (p : D) ^ k := by
    change (c ≫ z).hom f ∣ _
    rw [hz]
    exact ht.1
  obtain ⟨w, hw, hv⟩ := hd.2.2 D hD z h
  exact ⟨w, (Category.assoc c d w).trans ((congrArg (c ≫ ·) hw).trans hz),
    fun v he ↦ hv v (hu _ ((Category.assoc c d v).symm.trans he))⟩

/-- The composite represents a single rational chart when the new bound is
on an element from the source of the first chart. -/
theorem rational_comp_bound {c : T ⟶ A} {d : A ⟶ B} {f : T} {k : ℕ}
    (hc : RationalChart (P := P) c) (hd : Bound d (c.hom f) k) :
    RationalChart (P := P) (c ≫ d) := by
  obtain ⟨-, n, a, g, l, hl, hg, hu⟩ := hc
  let b : Fin (n + 2) → T := Fin.cons ((p : T) ^ (l + k))
    (Fin.cons (g * (p : T) ^ k) (fun i ↦ a i * f))
  refine ⟨hd.1, n + 2, b, g * f, l + k, Ideal.subset_span (.inr ⟨0, rfl⟩), ?_, ?_⟩
  · have ha (i) : (c ≫ d).hom g ∣ (c ≫ d).hom (a i) := map_dvd d.hom (hg i)
    have hf : (c ≫ d).hom f ∣ (p : B) ^ k := hd.2.1
    intro i
    rw [map_mul]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i
    · change _ ∣ (c ≫ d).hom ((p : T) ^ (l + k))
      rw [map_pow, map_natCast, pow_add]
      exact mul_dvd_mul (denominator p l g a hl (c ≫ d).hom.toRingHom ha) hf
    · change _ ∣ (c ≫ d).hom (g * (p : T) ^ k)
      rw [map_mul, map_pow, map_natCast]
      exact mul_dvd_mul_left _ hf
    · change _ ∣ (c ≫ d).hom (a r * f)
      rw [map_mul]
      exact mul_dvd_mul_right (ha r) _
  · intro D hD t ht
    apply universal hd g a hu D hD t
    apply cancel_bound p l k (t.hom f) (t.hom g) (fun i ↦ t.hom (a i)) hD.2.1
    · simpa only [b, Fin.cons_zero, map_mul, map_pow, map_natCast] using ht 0
    · simpa only [b, Fin.cons_succ, Fin.cons_zero, map_mul, map_pow, map_natCast] using
        ht (Fin.succ 0)
    · intro i
      simpa only [b, Fin.cons_succ, map_mul] using ht i.succ.succ

end Composite

/-- If the final rational presentation is surjective on integral rings (in
particular if it is the identity), existence of the bounded domains suffices
for all Zariski covers. Basis membership follows from composition. -/
theorem hasBounds_of_surjective {U : AdicEt (eta X)} {c : T ⟶ (ULift.down U.unop).obj.obj}
    (hc : LastChart U c) (hs : Function.Surjective c.hom)
    (h : ∀ (f : (ULift.down U.unop).obj.obj) (k : ℕ),
      ∃ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (a : (ULift.down U.unop).obj.obj ⟶ A), Bound a f k) : HasBounds U := by
  intro f k
  obtain ⟨g, rfl⟩ := hs f
  obtain ⟨A, d, hd⟩ := h (c.hom g) k
  refine ⟨A, d, hd, hc.refine d (rational_comp_bound ?_ hd)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := hc
  exact hr

section Family

private theorem exists_divisor {ι : Type*} {R W : Type u} [CommRing R] [CommRing W]
    [IsDomain W] [ValuationRing W] (x : R →+* W) (f : ι → R)
    {b : R} (hb : b ∈ Ideal.span (Set.range f)) (h : x b ≠ 0) : ∃ i, x (f i) ∣ x b := by
  revert h
  induction hb using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact fun _ ↦ ⟨i, dvd_refl _⟩
  | zero => exact fun h ↦ (h (map_zero x)).elim
  | add a b _ _ ha hb =>
    rw [map_add]
    by_cases hz : x a = 0
    · rw [hz, zero_add]
      exact hb
    by_cases hw : x b = 0
    · rw [hw, add_zero]
      exact ha
    intro _
    rcases ValuationRing.dvd_total (x a) (x b) with hd | hd
    · obtain ⟨i, hi⟩ := ha hz
      exact ⟨i, dvd_add hi (hi.trans hd)⟩
    · obtain ⟨i, hi⟩ := hb hw
      exact ⟨i, dvd_add (hi.trans hd) hi⟩
  | smul t a _ ha =>
    rw [smul_eq_mul, map_mul]
    intro h
    obtain ⟨i, hi⟩ := ha (right_ne_zero_of_mul h)
    exact ⟨i, dvd_mul_of_dvd_right hi _⟩

private theorem principal_mem {R D : Type u} [CommRing R] [CommRing D]
    (S : Sieve (Spec (CommRingCat.of R))) (f : R)
    (hf : S (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))
    (a : R →+* D) (ha : IsUnit (a f)) : S (Spec.map (CommRingCat.ofHom a)) := by
  let t : Localization.Away f →+* D := IsLocalization.Away.lift f ha
  have e : CommRingCat.ofHom (algebraMap R (Localization.Away f)) ≫ CommRingCat.ofHom t =
      CommRingCat.ofHom a := CommRingCat.hom_ext (IsLocalization.Away.lift_comp f ha)
  have h := S.downward_closed hf (Spec.map (CommRingCat.ofHom t))
  rwa [← Spec.map_comp, e] at h

/-- A principal cover with denominators from the preceding chart and a
power of p in their span admits a covering rational refinement as soon as
these particular bounds are represented. The new final maps are rational
by the product denominator construction. The index type may be empty. -/
theorem cover_of_principal_bounds {U : AdicEt (eta X)}
    {c : T ⟶ (ULift.down U.unop).obj.obj} (hc : LastChart U c)
    (S : Sieve ((generic X).obj U)) {ι : Type*} (f : ι → T) (k : ℕ)
    (hk : (p : (ULift.down U.unop).obj.obj) ^ k ∈ Ideal.span (Set.range (fun i ↦ c.hom (f i))))
    (hs : ∀ i, let R := (ULift.down U.unop).obj.obj
      let L := Localization.Away (p : R)
      S (Spec.map (CommRingCat.ofHom (algebraMap L
        (Localization.Away (algebraMap R L (c.hom (f i))))))))
    (hb : ∀ i, ∃ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (d : (ULift.down U.unop).obj.obj ⟶ B), Bound d (c.hom (f i)) k) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  apply cover_of_points
  intro W _ _ _ _ hw _ x
  have hp : (p : W) ≠ 0 := fun e ↦ zero_ne_one (hw.2.1.left (by simp only [e, zero_mul]))
  obtain ⟨i, hi⟩ := exists_divisor x (fun i ↦ c.hom (f i)) hk
    (by rw [map_pow, map_natCast]; exact pow_ne_zero k hp)
  rw [map_pow, map_natCast] at hi
  obtain ⟨B, d, hd⟩ := hb i
  refine ⟨B, d, hc.refine d (rational_comp_bound ?_ hd), ?_, hd.lift hw x hi⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := hc
    exact hr
  · apply principal_mem _ _ (hs i) (invertMap p d.hom.toRingHom)
    erw [invertMap_apply p d.hom.toRingHom (c.hom (f i))]
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : B)) (p : B)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap B (Localization.Away (p : B))) hd.2.1)
      (by rw [map_pow]; exact hu.pow k)

end Family

end Masullo.Foundations.PrismaticSite.AdicConstants
