module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Bounds
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import TauCeti.RingTheory.IntegralClosure.PowRelation
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Rational charts and bounds on the analytic basis

Complete Theorem II.3.8.4.1, p. 211. Adjoin the fractions inside the
localization away from the denominator, take the integral closure after
inverting p, and complete. Clearing both denominators before completion
gives uniqueness and the approximation needed to refine the final chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory

universe u

section Fractions

variable {R D L : Type u} [CommRing R] [CommRing D] [CommRing L] {n : ℕ}

private theorem divides_power (p l : ℕ) (a : Fin n → R) (g : R)
    (hl : (p : R) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (t : R →+* D) (ht : ∀ i, t g ∣ t (a i)) : t g ∣ (p : D) ^ l := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {t g}).comap t := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (ht i)
  have hm : t ((p : R) ^ l) ∈ Ideal.span {t g} := h hl
  rwa [Ideal.mem_span_singleton, map_pow, map_natCast] at hm

private theorem descend_range (i : D →+* L) (hi : Function.Injective i)
    (f : R →+* L) (hf : ∀ x, f x ∈ i.range) :
    ∃ h : R →+* D, ∀ x, i (h x) = f x := by
  let e : D ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (f.codRestrict i.range hf),
    fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨f x, hf x⟩)⟩

private theorem extend_integral (p : ℕ) (hD : PlusRing p D) (t : R →+* D) :
    ∃ h : integralClosure R (Localization.Away (p : R)) →+* D,
      ∀ x, h (algebraMap R _ x) = t x := by
  let C := integralClosure R (Localization.Away (p : R))
  let i := algebraMap D (Localization.Away (p : D))
  obtain ⟨hi, hc⟩ := isIntegrallyClosedIn_iff.mp hD.2.2
  have he : i.comp t = (invertMap p t).comp (algebraMap R _) :=
    RingHom.ext fun x ↦ (invertMap_apply p t x).symm
  obtain ⟨h, hh⟩ := descend_range i hi ((invertMap p t).comp C.val.toRingHom)
    (fun x ↦ hc (IsIntegral.map_of_comp_eq t _ he x.property))
  exact ⟨h, fun x ↦ hi ((hh (algebraMap R C x)).trans (invertMap_apply p t x))⟩

private theorem generate_fractions (p l : ℕ) (a : Fin n → R) (g : R)
    (hl : (p : R) ^ l ∈ Ideal.span (insert g (Set.range a))) :
    ∃ (S : Type u) (_ : CommRing S) (j : R →+* S),
      (∀ i, j g ∣ j (a i)) ∧ (∀ s : S, ∃ (x : R) (d : ℕ), j x = j g ^ d * s) ∧
      ∀ (D : Type u) [CommRing D], PlusRing p D → ∀ t : R →+* D,
        (∀ i, t g ∣ t (a i)) → ∃ h : S →+* D, ∀ x, h (j x) = t x := by
  let K := Localization.Away g
  let q := algebraMap R K
  let b : Fin n → K := fun i ↦ q (a i) * IsLocalization.Away.invSelf g
  have hb (i) : q (a i) = q g * b i := by
    dsimp only [b]
    rw [mul_left_comm, show q g * IsLocalization.Away.invSelf g = 1 from
      IsLocalization.Away.mul_invSelf g, mul_one]
  let S := Algebra.adjoin R (Set.range b)
  refine ⟨S, inferInstance, algebraMap R S, fun i ↦ ?_, fun s ↦ ?_, ?_⟩
  · exact ⟨⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext (hb i)⟩
  · obtain ⟨d, x, hx⟩ := IsLocalization.Away.surj g s.val
    exact ⟨x, d, Subtype.ext (hx.symm.trans (mul_comm _ _))⟩
  intro D _ hD t ht
  let i := algebraMap D (Localization.Away (p : D))
  have hu : IsUnit ((i.comp t) g) := by
    apply isUnit_of_dvd_unit (map_dvd i (divides_power p l a g hl t ht))
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit _).pow l
  let w : K →+* Localization.Away (p : D) := IsLocalization.Away.lift g hu
  have hw (x) : w (q x) = i (t x) := IsLocalization.Away.lift_eq g hu x
  have hr (x : K) (hx : x ∈ S) : w x ∈ i.range := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨y, hy⟩ := ht r
      refine ⟨y, hu.mul_right_inj.mp ?_⟩
      change i (t g) * i y = i (t g) * w (b r)
      rw [← map_mul, ← hy, ← hw, hb, map_mul, hw]
    | algebraMap x => exact ⟨t x, (hw x).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact i.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact i.range.mul_mem hx hy
  have hi := (isIntegrallyClosedIn_iff.mp hD.2.2).1
  obtain ⟨h, hh⟩ := descend_range i hi (w.comp S.val.toRingHom) (fun x ↦ hr _ x.property)
  exact ⟨h, fun x ↦ hi ((hh (algebraMap R S x)).trans (hw x))⟩

end Fractions

section Completion

open TauCeti

variable (p : ℕ) {B : Type u} [CommRing B]

local notation "D" X:max => Localization.Away (p : X)
local notation "C" => AdicCompletion (Ideal.span {(p : B)}) B
local notation "j" => algebraMap B C
local notation "k" => algebraMap C (D C)
local notation "v" => invertMap p (j)

private theorem approx_completion (n : ℕ) (b : C) :
    ∃ a : B, ∃ t : C, b - j a = (p : C) ^ n * t := by
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_mem_map_pow (Ideal.span {(p : B)})
    (Submodule.fg_span_singleton _) n b
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  exact ⟨a, ha⟩

private theorem reflect_divisibility (n : ℕ) (a : B) (h : (p : C) ^ n ∣ j a) :
    (p : B) ^ n ∣ a := by
  let I := Ideal.span {(p : B)}
  have hq : Ideal.Quotient.mk (I ^ n) a = 0 := by
    rw [← AdicCompletion.evalₐ_of, ← Algebra.algebraMap_self_apply a,
      ← AdicCompletion.algebraMap_apply]
    obtain ⟨t, ht⟩ := h
    rw [ht, map_mul, map_pow, map_natCast]
    have hz : (p : B ⧸ I ^ n) ^ n = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (I ^ n)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      rw [show I = Ideal.span {(p : B)} from rfl, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    rw [hz, zero_mul]
  rwa [Ideal.Quotient.eq_zero_iff_mem, show I = Ideal.span {(p : B)} from rfl,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hq

private theorem completion_regular (hB : IsRegular (p : B)) : IsRegular (p : C) := by
  simpa only [map_natCast] using hB.adicCompletion

private theorem away_inj (hB : IsRegular (p : B)) :
    Function.Injective (algebraMap B (D B)) := by
  apply IsLocalization.injectiveₛ (M := Submonoid.powers (p : B))
  rintro _ ⟨m, rfl⟩
  exact hB.pow m

-- The argument of LocalizedTower.closed_completion in Part I, here for arbitrary
-- universes and the ordinary localization away from p.
variable {L T : Type u} [CommRing L] [CommRing T] [Algebra B L]

private theorem perturb [IsIntegrallyClosedIn B L] (u : L →+* T) (G : Subring T)
    (pull : ∀ x, u x ∈ G → x ∈ (algebraMap B L).range)
    (close : ∀ y ∈ G, ∀ z : T, ∃ a : B, (u (algebraMap B L a) - y) * z ∈ G)
    (x : L) (hx : IsIntegral G (u x)) : x ∈ (algebraMap B L).range := by
  obtain ⟨n, c, hc, he⟩ := isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mp hx
  choose! d hd using fun i (h : i < n + 1) => close (c i) (hc i h) (u x ^ i)
  let e := x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap B L (d i) * x ^ i
  have eq : u e = ∑ i ∈ Finset.range (n + 1), (u (algebraMap B L (d i)) - c i) * u x ^ i := by
    simp only [e, map_add, map_pow, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left he, sub_eq_add_neg, add_comm]
  obtain ⟨a, ha⟩ := pull e (eq.symm ▸ G.sum_mem fun i hi => hd i (Finset.mem_range.mp hi))
  apply (IsIntegrallyClosedIn.isIntegral_iff (R := B)).mp
  refine isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mpr
    ⟨n, fun i => Nat.casesOn i (d 0 - a) fun r => d (r + 1), ?_⟩
  rw [Finset.sum_range_succ']
  change x ^ (n + 1) + ((∑ i ∈ Finset.range n, d (i + 1) • x ^ (i + 1)) + (d 0 - a) • x ^ 0) = 0
  simp only [Algebra.smul_def, map_sub, ha, e, Finset.sum_range_succ', pow_zero, mul_one]
  ring

private theorem pull_range (hB : IsRegular (p : B)) (x : D B) (hx : v x ∈ (k).range) :
    x ∈ (algebraMap B (D B)).range := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : B) x
  have h := congrArg v ha
  rw [map_mul, ← hb, map_pow, invertMap_apply, invertMap_apply, map_natCast j,
    ← map_pow, ← map_mul, (away_inj p (completion_regular p hB)).eq_iff] at h
  obtain ⟨w, hw⟩ := reflect_divisibility p n a (by rw [← h]; exact dvd_mul_left _ _)
  refine ⟨w, ((IsLocalization.Away.algebraMap_isUnit (S := D B) (p : B)).pow n).mul_left_inj.mp ?_⟩
  rw [ha, hw, map_mul, map_pow, mul_comm]

private theorem close_range (y : D C) (hy : y ∈ (k).range) (z : D C) :
    ∃ a : B, (v (algebraMap B (D B) a) - y) * z ∈ (k).range := by
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : C) z
  obtain ⟨a, t, ht⟩ := approx_completion p n b
  refine ⟨a, -(t * w), ?_⟩
  rw [invertMap_apply, ← map_sub, ← neg_sub, ht, map_neg, map_neg, map_mul, map_mul, map_pow, ← hw]
  ring

/-- Integral closedness of `B` in `B[1/p]` is inherited by the `p`-completion. -/
private theorem closed_completion (hB : IsRegular (p : B)) [IsIntegrallyClosedIn B (D B)] :
    IsIntegrallyClosedIn C (D C) := by
  refine ⟨away_inj p (completion_regular p hB), fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : C) x
    obtain ⟨a, t, ht⟩ := approx_completion p n b
    let l := ((IsLocalization.Away.algebraMap_isUnit (S := D B) (p : B)).pow n).unit
    let y := algebraMap B (D B) a * (↑l⁻¹ : D B)
    have hy : y * algebraMap B (D B) (p : B) ^ n = algebraMap B (D B) a := by
      change _ * (l : D B) = _
      rw [show y = algebraMap B (D B) a * (↑l⁻¹ : D B) from rfl, mul_assoc, Units.inv_mul, mul_one]
    have hyv : v y = x - k t := by
      apply ((IsLocalization.Away.algebraMap_isUnit (S := D C) (p : C)).pow n).mul_left_inj.mp
      have e := congrArg v hy
      rw [map_mul, map_pow, invertMap_apply, invertMap_apply, map_natCast j] at e
      rw [e, sub_mul, hb, mul_comm (k t), ← map_pow, ← map_mul, ← map_sub]
      exact congrArg k (by rw [← ht, sub_sub_cancel])
    have hxi : IsIntegral (k).range x :=
      hx.map_of_comp_eq (k).rangeRestrict (RingHom.id _) (RingHom.ext fun _ => rfl)
    have h := perturb v (k).range (pull_range p hB) (close_range p) y
    rw [hyv] at h
    obtain ⟨d, hd⟩ := h (hxi.sub (isIntegral_algebraMap (x := (⟨k t, t, rfl⟩ : (k).range))))
    refine ⟨j d + t, ?_⟩
    rw [map_add, ← invertMap_apply p j, hd, hyv, sub_add_cancel]
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

private theorem closed_away {L : Type u} [CommRing L] [Algebra B L]
    (hu : IsUnit (algebraMap B L (p : B))) (hc : IsIntegrallyClosedIn B L) :
    IsIntegrallyClosedIn B (D B) := by
  let f : D B →ₐ[B] L := { IsLocalization.Away.lift (p : B) hu with
    commutes' := IsLocalization.Away.lift_eq _ hu }
  apply f.isIntegrallyClosedIn _ hc
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (p : B))
    f.toRingHom).mpr
  intro x y
  refine ⟨fun h ↦ congrArg f h, fun h ↦ ?_⟩
  change f _ = f _ at h
  rw [f.commutes, f.commutes] at h
  exact congrArg _ ((isIntegrallyClosedIn_iff.mp hc).1 h)

private theorem completion_plus (hc : IsIntegrallyClosedIn B (D B)) : PlusRing p C := by
  have hr : IsRegular (p : B) :=
    (IsLocalization.injective_iff_isRegular (Submonoid.powers (p : B))).mp
      (isIntegrallyClosedIn_iff.mp hc).1 ⟨_, Submonoid.mem_powers _⟩
  refine ⟨?_, completion_regular p hr, closed_completion p hr⟩
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {(p : B)})
    (Submodule.fg_span_singleton _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem normalized_plus (S : Type u) [CommRing S] :
    let A := integralClosure S (D S)
    PlusRing p (AdicCompletion (Ideal.span {(p : A)}) A) := by
  intro A
  apply completion_plus
  apply closed_away p (L := D S) _ (inferInstanceAs (IsIntegrallyClosedIn A (D S)))
  rw [map_natCast, ← map_natCast (algebraMap S (D S))]
  exact IsLocalization.Away.algebraMap_isUnit _

end Completion

section Representation

variable {R S B D : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  {n : ℕ}

private theorem extend_completion (p : ℕ) (hD : PlusRing p D) (t : B →+* D) :
    ∃! h : AdicCompletion (Ideal.span {(p : B)}) B →+* D,
      ∀ x, h (algebraMap B _ x) = t x := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  let I := Ideal.span {(p : B)}
  let J := Ideal.span {(p : D)}
  have hm : I.map t.toIntAlgHom ≤ J := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨h, hh⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I J t.toIntAlgHom hm
  have ho (x : B) : algebraMap B (AdicCompletion I B) x = AdicCompletion.of I B x := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
  refine ⟨h.toRingHom, fun x ↦ by rw [ho]; exact hh x, fun y hy ↦ ?_⟩
  have he : y.toIntAlgHom = h := by
    apply AdicCompletion.algHom_ext_of_isHausdorff I (Submodule.fg_span_singleton _) J
    · intro x
      rw [hh, ← ho]
      exact hy x
    · intro x hx
      change y _ ∈ J
      rw [← ho, hy]
      exact Ideal.map_le_iff_le_comap.mp hm hx
  exact congrArg AlgHom.toRingHom he

private theorem clear_integral (p : ℕ) (g : R) (j : R →+* S)
    (hs : ∀ s : S, ∃ (x : R) (d : ℕ), j x = j g ^ d * s) :
    let B := integralClosure S (Localization.Away (p : S))
    let b := (algebraMap S B).comp j
    ∀ y : B, ∃ (x : R) (d N : ℕ), b x = b (g ^ d * (p : R) ^ N) * y := by
  intro B b y
  obtain ⟨N, s, he⟩ := IsLocalization.Away.surj (p : S) y.val
  obtain ⟨x, d, hx⟩ := hs s
  have h : algebraMap S B s = (p : B) ^ N * y := by
    apply Subtype.ext
    change algebraMap S (Localization.Away (p : S)) s = B.val ((p : B) ^ N * y)
    rw [map_mul, map_pow, map_natCast, ← he, map_natCast, mul_comm]
    rfl
  refine ⟨x, d, N, ?_⟩
  rw [map_mul, map_pow, map_pow, map_natCast, mul_assoc, ← h]
  exact (congrArg (algebraMap S B) hx).trans (by rw [map_mul, map_pow]; rfl)

private theorem unique_cleared (p l : ℕ) (g : R) (b : R →+* B)
    (hb : ∀ y : B, ∃ (x : R) (d N : ℕ), b x = b (g ^ d * (p : R) ^ N) * y)
    (hD : PlusRing p D) (t : R →+* D) (ht : t g ∣ (p : D) ^ l)
    (u v : B →+* D) (hu : ∀ x, u (b x) = t x) (hv : ∀ x, v (b x) = t x) :
    ∀ y, u y = v y := by
  obtain ⟨w, hw⟩ := ht
  have hr := hD.2.1.pow l
  rw [hw] at hr
  intro y
  obtain ⟨x, d, N, he⟩ := hb y
  have h : IsRegular (t (g ^ d * (p : R) ^ N)) := by
    rw [map_mul, map_pow, map_pow, map_natCast]
    exact (hr.of_mul_left.pow d).mul (hD.2.1.pow N)
  apply h.left
  calc
    t (g ^ d * (p : R) ^ N) * u y = t x := by rw [← hu, ← map_mul, ← he, hu]
    _ = t (g ^ d * (p : R) ^ N) * v y := by rw [← hv, he, map_mul, hv]

private theorem approximate_cleared (p : ℕ) (g : R) (b : R →+* B)
    (hb : ∀ y : B, ∃ (x : R) (d N : ℕ), b x = b (g ^ d * (p : R) ^ N) * y) :
    let A := AdicCompletion (Ideal.span {(p : B)}) B
    let c := (algebraMap B A).comp b
    ∀ (f : A) (m : ℕ), ∃ (x : R) (d N : ℕ),
      c x - c (g ^ d * (p : R) ^ N) * f ∈
        Ideal.span {c (g ^ d * (p : R) ^ N) * (p : A) ^ m} := by
  intro A c f m
  obtain ⟨y, z, hz⟩ := approx_completion p m f
  obtain ⟨x, d, N, he⟩ := hb y
  refine ⟨x, d, N, Ideal.mem_span_singleton.mpr ⟨-z, ?_⟩⟩
  rw [show c x = c (g ^ d * (p : R) ^ N) * algebraMap B A y from
    (congrArg (algebraMap B A) he).trans (map_mul _ _ _), ← mul_sub, ← neg_sub, hz,
    mul_neg, mul_neg, mul_assoc]

private theorem represent_ring (p l : ℕ) (a : Fin n → R) (g : R)
    (hl : (p : R) ^ l ∈ Ideal.span (insert g (Set.range a))) :
    ∃ (A : Type u) (_ : CommRing A) (c : R →+* A),
      PlusRing p A ∧ (∀ i, c g ∣ c (a i)) ∧
      (∀ (D : Type u) [CommRing D], PlusRing p D → ∀ t : R →+* D,
        (∀ i, t g ∣ t (a i)) → ∃! h : A →+* D, ∀ x, h (c x) = t x) ∧
      ∀ (f : A) (m : ℕ), ∃ (x : R) (d N : ℕ),
        c x - c (g ^ d * (p : R) ^ N) * f ∈
          Ideal.span {c (g ^ d * (p : R) ^ N) * (p : A) ^ m} := by
  obtain ⟨S, _, j, hj, hs, hu⟩ := generate_fractions p l a g hl
  let B := integralClosure S (Localization.Away (p : S))
  let b := (algebraMap S B).comp j
  let A := AdicCompletion (Ideal.span {(p : B)}) B
  let i := algebraMap B A
  have hb := clear_integral p g j hs
  refine ⟨A, inferInstance, i.comp b, normalized_plus p S,
    fun r ↦ map_dvd i (map_dvd (algebraMap S B) (hj r)), ?_, approximate_cleared p g b hb⟩
  intro D _ hD t ht
  obtain ⟨s, hs⟩ := hu D hD t ht
  obtain ⟨u, hu⟩ := extend_integral p hD s
  obtain ⟨w, hw, he⟩ := extend_completion p hD u
  have h (x) : u (b x) = t x := (hu (j x)).trans (hs x)
  exact ⟨w, fun x ↦ (hw (b x)).trans (h x), fun v hv ↦ he v
    (unique_cleared p l g b hb hD t (divides_power p l a g hl t ht) (v.comp i) u hv h)⟩

end Representation

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
  {T A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} {n : ℕ}

section Charts

private theorem represent_chart (a : Fin n → T) (g : T) (l : ℕ)
    (hl : (p : T) ^ l ∈ Ideal.span (insert g (Set.range a))) :
    ∃ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (c : T ⟶ A),
      PlusRing p A ∧ (∀ i, c.hom g ∣ c.hom (a i)) ∧
      (∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
        ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! h : A ⟶ D, c ≫ h = t) ∧
      ∀ (f : A) (m : ℕ), ∃ (x : T) (d N : ℕ),
        c.hom x - c.hom (g ^ d * (p : T) ^ N) * f ∈
          Ideal.span {c.hom (g ^ d * (p : T) ^ N) * (p : A) ^ m} := by
  obtain ⟨R, _, j, hR, hj, hu, ha⟩ := represent_ring p l a g hl
  let : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) R := (j.comp (algebraMap _ T)).toAlgebra
  let c : T ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) R :=
    CommAlgCat.ofHom { j with commutes' := fun _ ↦ rfl }
  refine ⟨_, c, hR, hj, ?_, ha⟩
  intro D hD t ht
  obtain ⟨h, hh, he⟩ := hu D hD t.hom.toRingHom ht
  let z : CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) R ⟶ D :=
    CommAlgCat.ofHom { h with commutes' := fun r ↦
      (hh (algebraMap _ T r)).trans (t.hom.commutes r) }
  refine ⟨z, CommAlgCat.hom_ext (AlgHom.ext hh), fun v hv ↦ ?_⟩
  have e := he v.hom.toRingHom (fun x ↦ congrArg (fun w ↦ w.hom x) hv)
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun e))

/-- A chart representing the specified fractions on all plus rings.
The normalization takes place inside the localization at p, so even a source
with p-torsion is allowed. -/
theorem exists_rationalChart (a : Fin n → T) (g : T) (l : ℕ)
    (hl : (p : T) ^ l ∈ Ideal.span (insert g (Set.range a))) :
    ∃ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (c : T ⟶ A),
      PlusRing p A ∧ (∀ i, c.hom g ∣ c.hom (a i)) ∧
      ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
        ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! h : A ⟶ D, c ≫ h = t := by
  obtain ⟨A, c, hA, hc, hu, -⟩ := represent_chart a g l hl
  exact ⟨A, c, hA, hc, hu⟩

/-- Approximation at any precision for a fixed presentation of a rational chart.
The multiplier clearing the two denominators also multiplies the error ideal. -/
theorem rationalChart_approx {c : T ⟶ A} (a : Fin n → T) (g : T) (l : ℕ)
    (hl : (p : T) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (hA : PlusRing p A) (hc : ∀ i, c.hom g ∣ c.hom (a i))
    (hu : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! h : A ⟶ D, c ≫ h = t)
    (f : A) (m : ℕ) : ∃ (x : T) (d N : ℕ),
      c.hom x - c.hom (g ^ d * (p : T) ^ N) * f ∈
        Ideal.span {c.hom (g ^ d * (p : T) ^ N) * (p : A) ^ m} := by
  obtain ⟨B, b, hB, hb, hv, ha⟩ := represent_chart a g l hl
  obtain ⟨u, hcu, -⟩ := hu B hB b hb
  obtain ⟨v, hbv, -⟩ := hv A hA c hc
  have he : u ≫ v = 𝟙 A :=
    (hu A hA c hc).unique (by rw [← Category.assoc, hcu, hbv]) (Category.comp_id c)
  have hvb (x) : v.hom (b.hom x) = c.hom x := congrArg (fun w ↦ w.hom x) hbv
  have hvu : v.hom (u.hom f) = f := congrArg (fun w ↦ w.hom f) he
  obtain ⟨x, d, N, hx⟩ := ha (u.hom f) m
  refine ⟨x, d, N, Ideal.mem_span_singleton.mpr ?_⟩
  have h := map_dvd v.hom (Ideal.mem_span_singleton.mp hx)
  simpa only [map_sub, map_mul, map_pow, map_natCast, hvb, hvu] using h

/-- The single numerator p^k represents the bound with denominator f. -/
theorem exists_bound (f : T) (k : ℕ) :
    ∃ (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (c : T ⟶ A),
      Bound c f k := by
  obtain ⟨A, c, hA, hc, hu⟩ :=
    exists_rationalChart (fun _ : Fin 1 ↦ (p : T) ^ k) f k (Ideal.subset_span (.inr ⟨0, rfl⟩))
  refine ⟨A, c, hA, ?_, fun D hD t ht ↦ hu D hD t fun _ ↦ ?_⟩
  · simpa only [map_pow, map_natCast] using hc 0
  · rw [map_pow, map_natCast]
    exact ht

end Charts

section Refinement

private theorem perturb_divides {D : Type u} [CommRing D] (hD : PlusRing p D)
    {x y t : D} (h : t * (p : D) ∣ x - y) (hy : y ∣ t) : x ∣ t := by
  have : IsAdicComplete (Ideal.span {(p : D)}) D := hD.1
  have hj : (p : D) ∈ Ring.jacobson D :=
    IsAdicComplete.le_jacobson (Ideal.span {(p : D)}) (Ideal.subset_span rfl)
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := hy
  have he : x = y * ((p : D) * (w * z) + 1) := by
    rw [sub_eq_iff_eq_add.mp hz, hw]
    ring
  rw [he, (Ring.mem_jacobson_iff.mp hj (w * z)).mul_right_dvd]
  exact ⟨w, hw⟩

private theorem bound_iff_source {c : T ⟶ A} {f : A} {x w : T} {k q : ℕ}
    (hw : c.hom w ∣ (p : A) ^ q)
    (hx : c.hom x - c.hom w * f ∈ Ideal.span {c.hom w * (p : A) ^ (k + 1)})
    (hB : PlusRing p B) (z : A ⟶ B) :
    (c ≫ z).hom x ∣ (c ≫ z).hom (w * (p : T) ^ k) ↔ z.hom f ∣ (p : B) ^ k := by
  have hr : IsRegular (z.hom (c.hom w)) := by
    have h := map_dvd z.hom hw
    rw [map_pow, map_natCast] at h
    obtain ⟨a, ha⟩ := h
    have hp := hB.2.1.pow q
    rw [ha] at hp
    exact hp.of_mul_left
  have he := map_dvd z.hom (Ideal.mem_span_singleton.mp hx)
  rw [map_mul, map_pow, map_natCast, pow_succ, ← mul_assoc, map_sub, map_mul] at he
  rw [map_mul, map_pow, map_natCast]
  change z.hom (c.hom x) ∣ z.hom (c.hom w) * (p : B) ^ k ↔ _
  rw [← hr.left.dvd_cancel_left (b := z.hom f) (c := (p : B) ^ k)]
  exact ⟨perturb_divides hB (by rw [← neg_sub]; exact dvd_neg.mpr he),
    perturb_divides hB he⟩

private theorem composite_universal {c : T ⟶ A} {b : A ⟶ B} {f : A} {k : ℕ}
    (hb : Bound b f k) (a : Fin n → T) (g x y : T)
    (hu : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! h : A ⟶ D, c ≫ h = t)
    (he : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ z : A ⟶ D, (c ≫ z).hom x ∣ (c ≫ z).hom y ↔ z.hom f ∣ (p : D) ^ k)
    (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (hD : PlusRing p D)
    (t : T ⟶ D) (ht : (∀ i, t.hom g ∣ t.hom (a i)) ∧ t.hom x ∣ t.hom y) :
    ∃! v : B ⟶ D, (c ≫ b) ≫ v = t := by
  obtain ⟨z, hz, hzu⟩ := hu D hD t ht.1
  have h := (he D hD z).mp (by rw [hz]; exact ht.2)
  obtain ⟨v, hv, hvu⟩ := hb.2.2 D hD z h
  exact ⟨v, (Category.assoc c b v).trans ((congrArg (c ≫ ·) hv).trans hz),
    fun r hr ↦ hvu r (hzu _ ((Category.assoc c b r).symm.trans hr))⟩

private theorem composite_chart {c : T ⟶ A} {b : A ⟶ B} {f : A} {k : ℕ}
    (hb : Bound b f k) (a : Fin n → T) (g x y : T) (r : ℕ)
    (hc : ∀ i, c.hom g ∣ c.hom (a i))
    (hu : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ t : T ⟶ D, (∀ i, t.hom g ∣ t.hom (a i)) → ∃! h : A ⟶ D, c ≫ h = t)
    (he : ∀ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p D →
      ∀ z : A ⟶ D, (c ≫ z).hom x ∣ (c ≫ z).hom y ↔ z.hom f ∣ (p : D) ^ k)
    (hr : (c ≫ b).hom (g * x) ∣ (p : B) ^ r) :
    RationalChart (P := P) (c ≫ b) := by
  let u : Fin (n + 2) → T := Fin.cons ((p : T) ^ r)
    (Fin.cons (g * y) (fun i ↦ x * a i))
  refine ⟨hb.1, n + 2, u, g * x, r, Ideal.subset_span (.inr ⟨0, rfl⟩), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun s ↦ ?_) j) i
    · simpa only [u, Fin.cons_zero, map_pow, map_natCast] using hr
    · rw [show u (Fin.succ 0) = g * y from rfl, map_mul, map_mul]
      exact mul_dvd_mul_left _ ((he B hb.1 b).mpr hb.2.1)
    · rw [show u s.succ.succ = x * a s from rfl, map_mul, map_mul, mul_comm]
      exact mul_dvd_mul_left _ (map_dvd b.hom (hc s))
  intro D hD t ht
  apply composite_universal hb a g x y hu he D hD t
  have hd : t.hom g * t.hom x ∣ (p : D) ^ r := by
    simpa only [u, Fin.cons_zero, map_mul, map_pow, map_natCast] using ht 0
  obtain ⟨w, hw⟩ := hd
  have hreg := hD.2.1.pow r
  rw [hw] at hreg
  constructor
  · intro i
    apply hreg.of_mul_left.of_mul_right.left.dvd_cancel_left.mp
    rw [mul_comm (t.hom x) (t.hom g)]
    simpa only [u, Fin.cons_succ, map_mul] using ht i.succ.succ
  · apply hreg.of_mul_left.of_mul_left.left.dvd_cancel_left.mp
    simpa only [u, Fin.cons_succ, Fin.cons_zero, map_mul] using ht (Fin.succ 0)

end Refinement

/-- A bound on any element of the target of a rational chart is again
rational over its source. At precision k+1 the numerator x approximates
w f for w = g^d p^N. The new denominator is g x. -/
theorem rational_comp_arbitrary_bound {c : T ⟶ A} {b : A ⟶ B} {f : A} {k : ℕ}
    (h : RationalChart (P := P) c) (hb : Bound b f k) :
    RationalChart (P := P) (c ≫ b) := by
  obtain ⟨hA, n, a, g, l, hl, hc, hu⟩ := h
  obtain ⟨x, d, N, hx⟩ := rationalChart_approx a g l hl hA hc hu f (k + 1)
  let w := g ^ d * (p : T) ^ N
  have hg : c.hom g ∣ (p : A) ^ l := divides_power p l a g hl c.hom.toRingHom hc
  have hw : c.hom w ∣ (p : A) ^ (l * d + N) := by
    dsimp only [w]
    rw [map_mul, map_pow, map_pow, map_natCast, pow_add, pow_mul]
    exact mul_dvd_mul_right (pow_dvd_pow_of_dvd hg d) _
  let y := w * (p : T) ^ k
  have he (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (hD : PlusRing p D)
      (z : A ⟶ D) : (c ≫ z).hom x ∣ (c ≫ z).hom y ↔ z.hom f ∣ (p : D) ^ k :=
    bound_iff_source hw hx hD z
  apply composite_chart hb a g x y (l + (l * d + N + k)) hc hu he
  have hy : (c ≫ b).hom y ∣ (p : B) ^ (l * d + N + k) := by
    have hwB := map_dvd b.hom hw
    rw [map_pow, map_natCast] at hwB
    dsimp only [y]
    rw [map_mul, map_pow, map_natCast, pow_add]
    exact mul_dvd_mul_right hwB _
  have hgB := map_dvd b.hom hg
  rw [map_pow, map_natCast] at hgB
  rw [map_mul, pow_add]
  exact mul_dvd_mul hgB (((he B hb.1 b).mpr hb.2.1).trans hy)

variable {X : PadicFormalTarget P}

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Every basis object admits
representatives for all the bounds, still in the given étale basis. -/
theorem hasBounds (U : AdicEt (eta X)) : HasBounds U := by
  obtain ⟨T, c, hc⟩ := exists_lastChart U
  intro f k
  obtain ⟨B, b, hb⟩ := exists_bound f k
  refine ⟨B, b, hb, hc.refine b (rational_comp_arbitrary_bound ?_ hb)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := hc
  exact hr

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Pulling a Zariski cover
back to an analytic chart gives a cover for the all-rank adic topology. -/
theorem zariski_pullback_cover (U : AdicEt (eta X))
    (S : Sieve ((generic X).obj U)) (hs : S ∈ AlgebraicGeometry.Scheme.zariskiTopology _) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U :=
  cover_of_zariski U (hasBounds U) S hs

end Masullo.Foundations.PrismaticSite.AdicConstants
