module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Presentation_Imports

/-!
# A polynomial presentation tested on complete Huber pairs

We use the plus ring for both the coordinate and the inverse of the
denominator. A simple root can be moved by a constant divisible by p,
naturally in the test pair. This permits moving the branch locus away
from a given point without changing the adic chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric

open TauCeti Huber Polynomial

section Rational

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] (X : Chart A) (s : A)

/-- Adjoining an integral inverse preserves strong Noetherianity. -/
theorem Chart.stronglyNoetherian [IsStronglyNoetherian A] :
    IsStronglyNoetherian (ratLoc X.presentation {1} s (X.denominator s)) :=
  X.presentation.isStronglyNoetherian_completion {1} s (Localization.Away s) (X.denominator s)
    (by rw [Finset.coe_singleton, Ideal.span_insert, Ideal.span_singleton_one, sup_top_eq])

/-- A rational restriction admits a lift whenever the inverse lies in the
target plus ring. Choose a ring of definition containing it and the original lattice. -/
theorem Chart.lift_inverse {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E] {V : Huber.Pair E}
    (a : X.pair.Hom V) (hi : ∃ y ∈ V.plus, y * a.toRingHom s = 1) :
    ∃ l : (X.localizedPair s).Hom V, l.comp (X.restrictMap s) = a := by
  obtain ⟨y, hy, he⟩ := hi
  let R := X.presentation.ringOfDefinition.map a.toRingHom
  let W := Subring.closure ({y} : Set E)
  have hr : Huber.IsBounded (R : Set E) :=
    X.presentation.isBounded_ringOfDefinition.image_of_isTateRing a.continuous_toRingHom.continuousAt
  have hw : Huber.IsBounded (W : Set E) := isBounded_subringClosure (Set.finite_singleton y)
    (by rintro _ rfl; exact V.isRingOfIntegralElements.isPowerBounded_of_mem hy)
  have h : R ⊔ W ≤ V.plus := by
    refine sup_le ?_ (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hy))
    rintro _ ⟨x, hx, rfl⟩
    exact a.map_mem_plus _ (X.le_plus hx)
  obtain ⟨P, hP, hP'⟩ := exists_pairOfDefinition_le_le (isBounded_sup R W hr hw)
    V.isRingOfIntegralElements.isOpen h
  have hr' : R ≤ P.ringOfDefinition := le_sup_left.trans hP
  have hw' : W ≤ P.ringOfDefinition := le_sup_right.trans hP
  obtain ⟨l, hl, -⟩ := X.exists_localizedLift s ⟨V, P, hP'⟩ a
    (fun x hx => hr' ⟨x, hx, rfl⟩) ⟨y, hw' (Subring.subset_closure rfl), he⟩
  exact ⟨l, hl⟩

end Rational

namespace Equation

variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {S : Huber.Pair A} {T : Huber.Pair B} {V : Huber.Pair D}

/-- Restrict a Huber pair morphism to the plus rings. -/
@[expose] def plus (a : S.Hom T) : S.plus →+* T.plus :=
  a.toRingHom.restrict S.plus T.plus a.map_mem_plus

theorem plus_apply (a : S.Hom T) (x : S.plus) : (plus a x).val = a.toRingHom x := rfl

theorem plus_comp (a : S.Hom T) (b : T.Hom V) :
    plus (b.comp a) = (plus b).comp (plus a) := by
  refine RingHom.ext fun x => Subtype.ext ?_
  rw [plus_apply, Huber.Pair.Hom.toRingHom_comp]
  rfl

theorem plus_id (S : Huber.Pair A) : plus (Huber.Pair.Hom.id S) = RingHom.id S.plus := by
  refine RingHom.ext fun x => Subtype.ext ?_
  rw [plus_apply, Huber.Pair.Hom.toRingHom_id]
  rfl

/-- A root with invertible denominator. -/
@[expose] def Solution (F G : R[X]) (i : R →+* A) (x : A) : Prop :=
  F.eval₂ i x = 0 ∧ IsUnit (G.eval₂ i x)

omit [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] [TopologicalSpace B]
  [IsTopologicalRing B] [IsHuberRing B] in
theorem Solution.map {F G : R[X]} {i : R →+* A} {x : A} (h : Solution F G i x)
    (a : A →+* B) : Solution F G (a.comp i) (a x) := by
  unfold Solution
  rw [← hom_eval₂, ← hom_eval₂, h.1, map_zero]
  exact ⟨rfl, h.2.map a⟩

/-- The universal property of a single equation and an integral inverse
among complete separated Huber pairs over the base. -/
structure Presents (F G : R[X]) (i : R →+* S.plus) (f : S.Hom T) (x : T.plus) : Prop where
  solution : Solution F G ((plus f).comp i) x
  lift : ∀ {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E] {U : Huber.Pair E}
    (a : S.Hom U) (z : U.plus), Solution F G ((plus a).comp i) z →
    ∃! l : T.Hom U, l.comp f = a ∧ plus l x = z

variable {F G : R[X]} {i : R →+* S.plus} {f : S.Hom T} {x : T.plus}

theorem Presents.map (h : Presents F G i f x) (l : T.Hom V) :
    Solution F G ((plus (l.comp f)).comp i) (plus l x) := by
  rw [plus_comp, RingHom.comp_assoc]
  exact h.solution.map (plus l)

theorem Presents.hom_ext (h : Presents F G i f x) {E : Type} [CommRing E]
    [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E] [IsHuberRing E]
    [CompleteSpace E] [T2Space E] {U : Huber.Pair E} {a b : T.Hom U}
    (hw : a.comp f = b.comp f) (hx : plus a x = plus b x) : a = b :=
  (h.lift _ _ (h.map b)).unique ⟨hw, hx⟩ ⟨rfl, rfl⟩

end Equation

namespace Equation

section Hensel

variable {R E : Type} [CommRing R] [CommRing E]

private theorem shift_root (F G : R[X]) (i : R →+* E) (n : ℕ)
    [HenselianRing E (Ideal.span {(n : E)})] (a b : R) (ha : (n : R) ∣ a)
    (hb : (n : R) ∣ b) (x : E)
    (hx : Solution (F - C a) (G * derivative F) i x) :
    ∃! y, Solution (F - C b) (G * derivative F) i y ∧ (n : E) ∣ y - x := by
  let J := Ideal.span {(n : E)}
  let q := Ideal.Quotient.mk J
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := E) (I := J))
  have qzero (t : R) (ht : (n : R) ∣ t) : q (i t) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    simpa only [map_natCast] using map_dvd i ht
  have h₁ : ((F - C b).map i).eval x ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have ha' := congrArg q hx.1
    simp only [eval₂_sub, eval₂_C, map_sub, qzero a ha, sub_zero, map_zero] at ha'
    rw [eval_map, eval₂_sub, eval₂_C, map_sub, qzero b hb, sub_zero]
    exact ha'
  have h₂ : IsUnit (q (((F - C b).map i).derivative.eval x)) := by
    rw [derivative_map, eval_map, derivative_sub, derivative_C, sub_zero]
    have hd := hx.2
    rw [eval₂_mul] at hd
    exact (isUnit_of_mul_isUnit_right hd).map q
  obtain ⟨y, ⟨hy, hy'⟩, uniq⟩ :=
    Polynomial.existsUnique_isRoot_sub_mem (J := J) _ h₁ h₂
  refine ⟨y, ⟨⟨?_, ?_⟩, Ideal.mem_span_singleton.mp hy'⟩, ?_⟩
  · simpa only [Polynomial.IsRoot, eval_map] using hy
  · apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    rw [hom_eval₂, Ideal.Quotient.eq.mpr hy', ← hom_eval₂]
    exact hx.2.map _
  · intro z hz
    exact uniq z ⟨by simpa only [Polynomial.IsRoot, eval_map] using hz.1.1,
      Ideal.mem_span_singleton.mpr hz.2⟩

private theorem plus_henselian {A : Type} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] {S : Huber.Pair A}
    [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E] [IsHuberRing E]
    [CompleteSpace E] [T2Space E] {V : Huber.Pair E}
    (a : S.Hom V) (n : ℕ) (hn : IsPseudoUniformizer (n : A)) :
    HenselianRing V.plus (Ideal.span {(n : V.plus)}) := by
  have h := hn.map a.continuous_toRingHom
  rw [map_natCast] at h
  exact henselianRing_span_singleton_of_isOpen_subring V.isRingOfIntegralElements.isOpen
    V.isRingOfIntegralElements.le_powerBoundedSubring _ (by
      rw [Subring.coe_natCast]; exact h.isTopologicallyNilpotent)

end Hensel

section Perturb

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T2Space B] {S : Huber.Pair A} {T : Huber.Pair B}
  {F G : R[X]} {i : R →+* S.plus} {f : S.Hom T} {x : T.plus}

/-- Moving the constant term by a multiple of the pseudouniformizer
leaves this presentation valid with the unique nearby coordinate. -/
theorem Presents.perturb (h : Presents F (G * derivative F) i f x)
    (n : ℕ) (hn : IsPseudoUniformizer (n : A)) (b : R) (hb : (n : R) ∣ b) :
    ∃ y, Presents (F - C b) (G * derivative F) i f y := by
  have := plus_henselian f n hn
  have h0 : F - C (0 : R) = F := by rw [map_zero, sub_zero]
  obtain ⟨y, ⟨hy, hyx⟩, -⟩ := shift_root F G ((plus f).comp i) n 0 b (dvd_zero _) hb x
    (by rw [h0]; exact h.solution)
  refine ⟨y, hy, ?_⟩
  intro E _ _ _ _ _ _ _ V a z hz
  have := plus_henselian a n hn
  obtain ⟨w, ⟨hw, hwz⟩, uniq⟩ := shift_root F G _ n b 0 hb (dvd_zero _) z hz
  rw [h0] at hw uniq
  obtain ⟨l, ⟨hl, hlx⟩, -⟩ := h.lift a w hw
  have near (m : T.Hom V) : (n : V.plus) ∣ plus m y - plus m x := by
    simpa only [map_natCast, map_sub] using map_dvd (plus m) hyx
  refine ⟨l, ⟨hl, ?_⟩, fun m hm => h.hom_ext (hm.1.trans hl.symm) ?_⟩
  · have hly := hy.map (plus l)
    rw [← RingHom.comp_assoc, ← plus_comp, hl] at hly
    exact (shift_root F G _ n 0 b (dvd_zero _) hb w (by rw [h0]; exact hw)).unique
      ⟨hly, hlx ▸ near l⟩ ⟨hz, by rw [← neg_sub]; exact dvd_neg.mpr hwz⟩
  · have hmx := h.map m
    rw [hm.1] at hmx
    rw [hlx]
    exact uniq _ ⟨hmx, by rw [← hm.2, ← neg_sub]; exact dvd_neg.mpr (near m)⟩

end Perturb
end Equation
end Masullo.Foundations.PrismaticSite.affineGeneric
