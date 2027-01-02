module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap
import StacksFrontier.RingTheory.AdicCompletion.QuotientBijective

/-!
# Completion of an algebra at a regular pair

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Let `b` be zero or regular on an
`A`-algebra `S`, and let `p` be regular modulo `b`. The same holds on the completion of `S` at
`(p, b)`, and the completion map is an isomorphism modulo `(p, b)`. No Noetherian hypothesis is
made, since the filtered colimits of the rings of the factorial site are not Noetherian.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open CategoryTheory
open AdicCompletion (evalₐ ext_evalₐ evalₐ_mk AdicCauchySequence)
open PrimewiseComparisonUncompleted

universe u v

section Powers

variable {S : Type u} [CommRing S] {b p : S}

local notation "J" => Ideal.span (singleton p : Set S) ⊔ Ideal.span (singleton b : Set S)

private theorem pow_succ_le (n : ℕ) :
    (J) ^ (n + 1) ≤ Ideal.span {b} * (J) ^ n ⊔ Ideal.span {p ^ (n + 1)} := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, mul_one, pow_one, sup_comm]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Ideal.sup_mul]
    refine sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_left
    rw [Ideal.mul_sup]
    refine sup_le ?_ ?_
    · rw [mul_left_comm]
      refine le_sup_of_le_left (Ideal.mul_mono_right ?_)
      rw [pow_succ' _ n]
      exact Ideal.mul_mono_left le_sup_left
    · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']
      exact le_sup_right

private theorem mem_pow_succ {n : ℕ} {x : S} (hx : x ∈ (J) ^ (n + 1)) :
    ∃ j ∈ (J) ^ n, ∃ s, x = b * j + p ^ (n + 1) * s := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (pow_succ_le n hx)
  obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨j, hj, s, rfl⟩

private theorem dvd_of_pow (h : ∀ y, b ∣ p * y → b ∣ y) (n : ℕ) {y : S} (hy : b ∣ p ^ n * y) :
    b ∣ y := by
  induction n with
  | zero => rwa [pow_zero, one_mul] at hy
  | succ n ih => exact ih (h _ (by rwa [← mul_assoc, ← pow_succ']))

private theorem left_mem (hb : IsLeftRegular b) (h : ∀ y, b ∣ p * y → b ∣ y) {n : ℕ} {x : S}
    (hx : b * x ∈ (J) ^ (n + 1)) : x ∈ (J) ^ n := by
  obtain ⟨j, hj, s, hs⟩ := mem_pow_succ hx
  obtain ⟨t, rfl⟩ := dvd_of_pow h (n + 1)
    (⟨x - j, by rw [mul_sub, hs, add_sub_cancel_left]⟩ : b ∣ p ^ (n + 1) * s)
  have e : x = j + p ^ (n + 1) * t := hb (by
    change b * x = b * (j + p ^ (n + 1) * t)
    rw [hs, mul_add, mul_left_comm])
  rw [e]
  refine add_mem hj (Ideal.mul_mem_right _ _ ?_)
  exact Ideal.pow_le_pow_right n.le_succ
    (Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)) _)

private theorem right_mem (h : ∀ y, b ∣ p * y → b ∣ y) {n : ℕ} {y z : S}
    (hx : p * y - b * z ∈ (J) ^ (n + 1)) : ∃ w, y - b * w ∈ (J) ^ n := by
  obtain ⟨j, -, s, hs⟩ := mem_pow_succ hx
  obtain ⟨t, ht⟩ := h (y - p ^ n * s) ⟨z + j, by
    linear_combination hs⟩
  refine ⟨t, ?_⟩
  rw [← ht, sub_sub_cancel]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)) _)

end Powers

section Completion

variable {S : Type u} [CommRing S] {b p : S}

local notation "J" => Ideal.span (singleton p : Set S) ⊔ Ideal.span (singleton b : Set S)
local notation "ι" => algebraMap S (AdicCompletion (J) S)

private theorem eval_ι (n : ℕ) (x : S) : evalₐ (J) n (ι x) = Ideal.Quotient.mk _ x :=
  (evalₐ (J) n).commutes x

private theorem eval_mul (n : ℕ) (a x : S) {z : AdicCompletion (J) S}
    (hz : evalₐ (J) n z = Ideal.Quotient.mk _ x) :
    evalₐ (J) n (ι a * z) = Ideal.Quotient.mk _ (a * x) := by
  rw [map_mul, eval_ι, hz, map_mul]

private theorem lower {m n : ℕ} (h : m ≤ n) {z : AdicCompletion (J) S} {x : S}
    (hz : evalₐ (J) n z = Ideal.Quotient.mk _ x) : evalₐ (J) m z = Ideal.Quotient.mk _ x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (J) S z
  rw [evalₐ_mk] at hz ⊢
  rw [Ideal.Quotient.eq] at hz ⊢
  have h' := Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk (J) h f).symm
  have := add_mem h' (Ideal.pow_le_pow_right h hz)
  rwa [sub_add_sub_cancel] at this

private theorem completion_regular (hb : IsLeftRegular b) (h : ∀ y, b ∣ p * y → b ∣ y) :
    IsLeftRegular (ι b) := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun z hz => ?_
  apply ext_evalₐ
  intro n
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ (J) (n + 1) z)
  have e := eval_mul (n + 1) b x hx.symm
  rw [hz, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at e
  rw [lower n.le_succ hx.symm, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact left_mem hb h e

private theorem completion_regular_zero (hb : b = 0) (h : ∀ y, b ∣ p * y → b ∣ y)
    (z : AdicCompletion (J) S) (hz : ι p * z = 0) : z = 0 := by
  apply ext_evalₐ
  intro n
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ (J) (n + 1) z)
  have e := eval_mul (n + 1) p x hx.symm
  rw [hz, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at e
  rw [lower n.le_succ hx.symm, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨w, hw⟩ := right_mem (y := x) (z := 0) h (by rwa [mul_zero, sub_zero])
  rwa [hb, zero_mul, sub_zero, ← hb] at hw

private theorem completion_second (hb : IsLeftRegular b) (h : ∀ y, b ∣ p * y → b ∣ y)
    (y : AdicCompletion (J) S) (hy : ι b ∣ ι p * y) : ι b ∣ y := by
  obtain ⟨z, hz⟩ := hy
  have hw (n : ℕ) : ∃ w, evalₐ (J) n y = Ideal.Quotient.mk _ (b * w) := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ (J) (n + 1) y)
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (evalₐ (J) (n + 1) z)
    have e := (eval_mul (n + 1) p x hx.symm).symm.trans
      ((congrArg _ hz).trans (eval_mul (n + 1) b t ht.symm))
    obtain ⟨w, hw⟩ := right_mem h (Ideal.Quotient.eq.mp e)
    exact ⟨w, (lower n.le_succ hx.symm).trans (Ideal.Quotient.eq.mpr hw)⟩
  choose w hw using hw
  have hc (n : ℕ) : w (n + 1) ≡ w (n + 1 + 1) [SMOD ((J) ^ n • ⊤ : Submodule S S)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine left_mem hb h ?_
    rw [mul_sub]
    exact Ideal.Quotient.eq.mp ((hw (n + 1)).symm.trans (lower (n + 1).le_succ (hw (n + 2))))
  let f : AdicCauchySequence (J) S := .mk (J) S (fun n => w (n + 1)) hc
  refine ⟨AdicCompletion.mk (J) S f, ext_evalₐ fun n => ?_⟩
  exact (lower n.le_succ (hw (n + 1))).trans
    (eval_mul n b (w (n + 1)) (evalₐ_mk (J) n f)).symm

/-- Completion at `(p, b)` preserves regularity of `b` and of `p` modulo `b`. -/
theorem completion_pair (h : ∀ y, b ∣ p * y → b ∣ y) (hb : b = 0 ∨ IsLeftRegular b)
    (y : AdicCompletion (J) S) (hy : ι b ∣ ι p * y) : ι b ∣ y := by
  rcases hb with hb | hb
  · have e : ι b = 0 := by rw [hb, map_zero]
    rw [e, zero_dvd_iff] at hy ⊢
    exact completion_regular_zero hb h y hy
  · exact completion_second hb h y hy

/-- Completion at `(p, b)` preserves regularity of `b`. -/
theorem completion_first (h : ∀ y, b ∣ p * y → b ∣ y) (hb : IsLeftRegular b) :
    IsLeftRegular (ι b) :=
  completion_regular hb h

end Completion

section Fibre

variable {A S : Type u} [CommRing A] [CommRing S] {b p : A}

/-- Regularity of a pair on a module with the scalars of an algebra. -/
theorem jointRegular_of_ring {X : ModuleCat.{v} A} (c : A →+* S) (e : S ≃ X)
    (he : ∀ a x, e (c a * x) = a • e x) (hb : b = 0 ∨ IsLeftRegular (c b))
    (h : ∀ y, c b ∣ c p * y → c b ∣ y) : JointRegular b p X := by
  constructor
  · refine hb.imp_right fun hb x y hxy => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact congrArg e (hb (e.injective ((he _ _).trans (hxy.trans (he _ _).symm))))
  · intro y z hy
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨w, hw⟩ := h y ⟨z, e.injective ((he _ _).trans (hy.trans (he _ _).symm))⟩
    exact ⟨e w, (congrArg e hw).trans (he _ _)⟩

/-- Regularity of a pair on an algebra, read on its underlying module. -/
theorem ring_of_jointRegular {X : ModuleCat.{v} A} (c : A →+* S) (e : S ≃ X)
    (he : ∀ a x, e (c a * x) = a • e x) (h : JointRegular b p X) :
    (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y, c b ∣ c p * y → c b ∣ y := by
  constructor
  · exact h.first.imp_right fun hb x y hxy =>
      e.injective (hb ((he _ _).symm.trans ((congrArg e hxy).trans (he _ _))))
  · rintro y ⟨z, hz⟩
    obtain ⟨w, hw⟩ := h.second (e y) (e z) ((he _ _).symm.trans ((congrArg e hz).trans (he _ _)))
    obtain ⟨w, rfl⟩ := e.surjective w
    exact ⟨w, e.injective (hw.trans (he _ _).symm)⟩

/-- Membership in the ideal generated by a pair, read on the underlying module. -/
theorem mem_pair {X : Type v} [AddCommGroup X] [Module A X] (c : A →+* S) (e : S ≃+ X)
    (he : ∀ a x, e (c a * x) = a • e x) (x : S) :
    x ∈ (Ideal.span {p} ⊔ Ideal.span {b}).map c ↔ ∃ y z, e x = p • y + b • z := by
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hr
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hs
    exact ⟨e y, e z, by rw [map_add, he, he]⟩
  · rintro ⟨y, z, h⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ y),
      _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ z), e.injective (by rw [map_add, he, he, h])⟩

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). The completion map of an algebra at a
regular pair is an isomorphism modulo the pair, and both sides are regular. -/
theorem completion_fibre {X Y : ModuleCat.{v} A} (g : X ⟶ Y) (c : A →+* S) {H : Ideal S}
    (hH : H = (Ideal.span {p} ⊔ Ideal.span {b}).map c) (e : S ≃+ X) (i : AdicCompletion H S ≃+ Y)
    (he : ∀ a x, e (c a * x) = a • e x)
    (hi : ∀ a x, i (algebraMap S (AdicCompletion H S) (c a) * x) = a • i x)
    (hg : ∀ x, g.hom (e x) = i (algebraMap S (AdicCompletion H S) x))
    (hX : JointRegular b p X) : JointFibre b p g := by
  obtain ⟨hb, hp⟩ := ring_of_jointRegular c e.toEquiv he hX
  have hm := mem_pair (b := b) (p := p) c e he
  have hH' : H = Ideal.span {c p} ⊔ Ideal.span {c b} := by
    rw [hH, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  have hq := AdicCompletion.quotientMap_bijective H (by
    rw [hH']
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  have hn := mem_pair (b := b) (p := p) ((algebraMap S (AdicCompletion H S)).comp c) i hi
  rw [← Ideal.map_map, ← hH] at hn
  rw [← hH] at hm
  refine ⟨hX, ?_, ?_, ?_⟩
  · refine jointRegular_of_ring ((algebraMap S (AdicCompletion H S)).comp c) i.toEquiv hi ?_ ?_
    · subst hH'
      exact hb.imp_right fun h => completion_first hp h
    · subst hH'
      exact completion_pair hp (hb.imp_left fun h => by rw [h, map_zero])
  · intro x y z h
    obtain ⟨x, rfl⟩ := e.surjective x
    apply (hm x).mp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hq.1
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hn _).mpr ⟨y, z, (hg x).symm.trans h⟩)
  · intro y
    obtain ⟨y, rfl⟩ := i.surjective y
    obtain ⟨x, hx⟩ := hq.2 (Ideal.Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u, w, h⟩ := (hn _).mp (Ideal.Quotient.eq.mp hx.symm)
    exact ⟨e x, u, w, by rw [hg, ← map_sub, h]⟩

end Fibre

end Masullo.ADIV.CompletedSiteAlgebras
