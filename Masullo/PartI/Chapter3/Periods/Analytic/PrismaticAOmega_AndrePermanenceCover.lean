module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreExtension
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTower
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreWitt
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.RegularSequence
import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# A perfectoid cover with compatible roots of the prime

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary construction for the
André argument (BS §§7, 10). Without a ground field, a tilt element
initially gives a unit multiple of `p`. Normalize the Fontaine generator
to `[t] - p - p² v` and solve `[x] - p = ([t] - p - p² v) Y` on a cover.
The correction involving `p²` has a delay of two Witt coordinates, so
the same monic polynomial tower gives faithful flatness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal Polynomial WittVector TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]

section Coordinates

variable {D E : Type} [CommRing D] [CommRing E]

private def rhs (v : WittVector p A) (x : A) (Y : WittVector p A) : WittVector p A :=
  teichmuller p x - p + Y * p * p * v + p * Y

private theorem rhs_map (f : D →+* E) (v : WittVector p D) (x : D) (Y : WittVector p D) :
    WittVector.map f (rhs v x Y) = rhs (WittVector.map f v) (f x) (WittVector.map f Y) := by
  simp only [rhs, map_add, map_sub, map_mul, map_natCast, map_teichmuller]

private theorem trunc_eq {n : ℕ} {Y Z : WittVector p E}
    (h : ∀ k < n, Y.coeff k = Z.coeff k) :
    WittVector.truncate n Y = WittVector.truncate n Z := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [coeff_truncate, coeff_truncate, h k k.isLt]

private theorem trunc_coeff {n : ℕ} {Y Z : WittVector p E}
    (h : WittVector.truncate n Y = WittVector.truncate n Z) {k : ℕ} (hk : k < n) :
    Y.coeff k = Z.coeff k := by
  rw [← coeff_truncate Y ⟨k, hk⟩, ← coeff_truncate Z ⟨k, hk⟩, h]

private theorem trunc_mul_p [CharP E p] {n : ℕ} {Y Z : WittVector p E}
    (h : WittVector.truncate n Y = WittVector.truncate n Z) :
    WittVector.truncate (n + 1) (Y * (p : WittVector p E)) =
      WittVector.truncate (n + 1) (Z * (p : WittVector p E)) := by
  apply trunc_eq
  rintro (_ | k) hk
  · rw [mul_charP_coeff_zero, mul_charP_coeff_zero]
  · rw [mul_charP_coeff_succ, mul_charP_coeff_succ, trunc_coeff h (Nat.lt_of_succ_lt_succ hk)]

private theorem rhs_coeff [CharP E p] (v : WittVector p E) (x : E)
    {n : ℕ} {Y Z : WittVector p E} (h : ∀ k < n, Y.coeff k = Z.coeff k) :
    (rhs v x Y).coeff n = (rhs v x Z).coeff n := by
  have he := trunc_mul_p (trunc_eq h)
  refine trunc_coeff (n := n + 1) ?_ (Nat.lt_succ_self n)
  simp only [rhs, mul_comm (p : WittVector p E), map_add, map_mul]
  simp only [map_mul] at he
  rw [he]

private theorem rhs_step [CharP E p] (i : D →+* E) (v : WittVector p D) (x : D)
    (Y : WittVector p D) (n : ℕ) (u : E) (hY : ∀ k ≥ n, Y.coeff k = 0) :
    (rhs (WittVector.map i v) (i x) (wittInsert i Y n u)).coeff (n + 1) =
      i ((rhs v x Y).coeff (n + 1)) + u ^ p := by
  have he : WittVector.truncate n (wittInsert i Y n u) =
      WittVector.truncate n (WittVector.map i Y) := by
    apply trunc_eq
    intro k hk
    rw [wittInsert_apply, ite_eq_left hk, WittVector.map_coeff]
  let w := teichmuller p x - p + Y * p * p * v
  refine Eq.trans ?_ (wittStep i w Y n u hY).2
  refine trunc_coeff (n := n + 2) ?_ (Nat.lt_succ_self _)
  have he2 := trunc_mul_p (trunc_mul_p he)
  simp only [rhs, w, map_add, map_mul, map_sub, map_natCast, map_teichmuller]
  simp only [map_mul, map_natCast] at he2
  rw [he2]

end Coordinates

section Construction

private structure RootStage (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (n : ℕ) where
  R : Type
  [ring : CommRing R]
  a : A →+* R
  x : R
  y : WittVector p R
  tail : ∀ k ≥ n, y.coeff k = 0

attribute [local instance] RootStage.ring

variable (v : WittVector p A) (t : A) {n : ℕ}

private def relation (S : RootStage p A n) : Ideal S.R[X] :=
  span {C (S.a t) ^ (p ^ n) * X - C ((rhs (WittVector.map S.a v) S.x S.y).coeff n)}

private def advance (S : RootStage p A n) : RootStage p A (n + 1) :=
  let q := Ideal.Quotient.mk (relation v t S)
  { R := S.R[X] ⧸ relation v t S
    a := (q.comp C).comp S.a
    x := q (C S.x)
    y := wittInsert (q.comp C) S.y n (q X)
    tail := by
      intro k hk
      rw [wittInsert_apply, ite_eq_right (by omega), ite_eq_right (by omega)] }

private def stages : (n : ℕ) → RootStage p A n :=
  Nat.rec { R := A[X], a := C, x := X, y := 0, tail := fun k _ => zero_coeff p _ k }
    (fun _ S => advance v t S)

local notation "S" => stages v t
local notation "Rings" => (fun n => RootStage.R (S n))
local notation "q" => (fun n => Ideal.Quotient.mk (relation v t (S n)))
local notation "s" => (fun n => RingHom.comp (q n) C)
local notation "W" n:max =>
  rhs (WittVector.map (RootStage.a (S n)) v) (RootStage.x (S n)) (RootStage.y (S n))

private theorem next_rhs [CharP A p] (n : ℕ) :
    q n (X ^ p + C ((W n).coeff (n + 1))) = (W (n + 1)).coeff (n + 1) := by
  cases subsingleton_or_nontrivial (Rings (n + 1))
  · exact Subsingleton.elim (α := Rings (n + 1)) _ _
  have : CharP (Rings (n + 1)) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (S (n + 1)).a, CharP.cast_eq_zero A p, map_zero])
  have h : WittVector.map (S (n + 1)).a v = WittVector.map (s n) (WittVector.map (S n).a v) :=
    WittVector.ext fun _ => rfl
  rw [h, map_add, map_pow, add_comm (q n X ^ p)]
  exact (rhs_step (E := Rings (n + 1)) (s n) (WittVector.map (S n).a v) (S n).x (S n).y n
    (q n X) (S n).tail).symm

private theorem step_eq (n : ℕ) :
    s n ((S n).a t) ^ (p ^ n) * q n X = s n ((W n).coeff n) := by
  have h : C ((S n).a t) ^ (p ^ n) * X - C ((W n).coeff n) ∈ relation v t (S n) :=
    mem_span_singleton_self _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, map_pow] at h
  exact h

private theorem initial_rhs [CharP A p] : (W 0).coeff 0 = X := by
  have : CharP (Rings 0) p := inferInstanceAs (CharP A[X] p)
  rw [← WittVector.constantCoeff_apply, rhs, map_add, map_add, map_sub,
    map_mul, map_mul, map_mul, map_mul, map_natCast, CharP.cast_eq_zero (Rings 0) p,
    mul_zero, zero_mul, zero_mul, add_zero, add_zero,
    sub_zero, WittVector.constantCoeff_apply, teichmuller_coeff_zero]
  rfl

section Limit

variable {R : ℕ → Type} [∀ k, CommRing (R k)] {E : Type} [CommRing E] [CharP E p]

-- Compute coordinate n from the partial vector at stage n. Later choices do
-- not enter since the right side involves the vector only through p Y.
private theorem limit_solution (a : ∀ n, A →+* R n) (x : ∀ n, R n)
    (y : ∀ n, WittVector p (R n)) (j : ∀ n, R n →+* R (n + 1)) (u : ∀ n, R (n + 1))
    (ha : ∀ n, a (n + 1) = (j n).comp (a n)) (hx : ∀ n, x (n + 1) = j n (x n))
    (hy : ∀ n, y (n + 1) = wittInsert (j n) (y n) n (u n))
    (he : ∀ n, j n (a n t) ^ (p ^ n) * u n =
      j n ((rhs (WittVector.map (a n) v) (x n) (y n)).coeff n))
    (i : ∀ n, R n →+* E) (hi : ∀ n z, i (n + 1) (j n z) = i n z) :
    ∃ Y : WittVector p E, teichmuller p (i 0 (a 0 t)) * Y =
      rhs (WittVector.map ((i 0).comp (a 0)) v) (i 0 (x 0)) Y := by
  let Y := WittVector.mk p fun n => i (n + 1) (u n)
  have hY (k n : ℕ) (h : k < n) : Y.coeff k = i n ((y n).coeff k) := by
    induction n, h using Nat.le_induction with
    | base =>
      rw [hy, wittInsert_apply, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
    | succ n hn ih =>
      rw [hy, wittInsert_apply, ite_eq_left (show k < n from hn), hi, ih]
  have ha0 (n : ℕ) (z : A) : i n (a n z) = i 0 (a 0 z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ha, RingHom.comp_apply, hi, ih]
  have hx0 (n : ℕ) : i n (x n) = i 0 (x 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hx, hi, ih]
  refine ⟨Y, WittVector.ext fun n => ?_⟩
  have hv : WittVector.map (i n) (WittVector.map (a n) v) =
      WittVector.map ((i 0).comp (a 0)) v := WittVector.ext fun k => ha0 n (v.coeff k)
  have eq := congrArg (i (n + 1)) (he n)
  rw [map_mul, map_pow, hi, hi, ha0, ← WittVector.map_coeff (i n) (rhs _ _ _) n,
    rhs_map, hv, hx0] at eq
  rw [teichmuller_mul_coeff, rhs_coeff _ _ (Z := WittVector.map (i n) (y n))
    (fun k hk => hY k n hk)]
  exact eq

end Limit

private theorem char_of_flat [CharP A p] {E : Type} [CommRing E] {a : A} (hn : ¬IsUnit a)
    {f : A →+* E} (hf : (reduction f a).FaithfullyFlat) : CharP E p := by
  have : Nontrivial (A ⧸ span {a}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt span_singleton_eq_top.mp hn)
  have : Nontrivial (E ⧸ span {f a}) := hf.injective.nontrivial
  have : Nontrivial E := (Ideal.Quotient.mk (span {f a})).domain_nontrivial
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast f, CharP.cast_eq_zero A p, map_zero]

private theorem solve [CharP A p] (ht : IsRegular t) (hn : ¬IsUnit t) :
    ∃ (E : Type) (_ : CommRing E) (_ : CharP E p) (f : A →+* E),
      IsRegular (f t) ∧ (reduction f t).FaithfullyFlat ∧
      ∃ (x : E) (Y : WittVector p E), teichmuller p (f t) * Y = rhs (WittVector.map f v) x Y := by
  let rings : ∀ n, CommRing (Rings n) := fun n => (S n).ring
  obtain ⟨hr, w, hw, he⟩ := andreTower (D := Rings) p t X (fun n => (S n).a t)
    (fun n => (W n).coeff n) (fun n => (W n).coeff (n + 1)) (RingHom.id _) q ht monic_X
    (fun _ => by rw [natDegree_X]; exact Nat.one_pos) Function.bijective_id rfl
    (initial_rhs v t).symm (fun _ => Ideal.Quotient.mk_surjective)
    (fun _ => Ideal.mk_ker) (fun _ => rfl) (next_rhs v t)
  let i := DirectLimit.Ring.of Rings (along (D := Rings) s)
  let f := (i 0).comp (S 0).a
  have hf : (reduction f t).FaithfullyFlat := by
    have eq : reduction f t = w :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun z => (he z).symm)
    exact eq.symm ▸ hw
  have hc := char_of_flat (p := p) hn hf
  refine ⟨_, _, hc, f, hr, hf, i 0 (S 0).x, ?_⟩
  exact limit_solution (R := Rings) v t (fun n => (S n).a) (fun n => (S n).x) (fun n => (S n).y)
    s (fun n => q n X) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (step_eq v t)
    i (ofStep (D := Rings) s)

end Construction

section Normalization

private def generator (v : WittVector p A) (t : A) : WittVector p A :=
  teichmuller p t + p * (-(1 + p * v))

private theorem generator_zero [CharP A p] (v : WittVector p A) (t : A) :
    (generator v t).coeff 0 = t := by
  rw [generator, ← WittVector.constantCoeff_apply, map_add, map_mul, map_natCast,
    CharP.cast_eq_zero A p, zero_mul, add_zero, WittVector.constantCoeff_apply,
    teichmuller_coeff_zero]

private theorem generator_distinguished [CharP A p] [PerfectRing A p]
    (v : WittVector p A) (t : A) : (generator v t).IsDistinguished := by
  rw [generator, isDistinguished_teichmuller_add_p_mul_iff, ← WittVector.constantCoeff_apply,
    map_neg, map_add, map_one, map_mul, map_natCast, CharP.cast_eq_zero A p, zero_mul, add_zero]
  exact isUnit_one.neg

private theorem map_solution {D E : Type} [CommRing D] [CommRing E]
    {f : A →+* D} (j : D →+* E) {ξ : WittVector p A} {x : D}
    (h : WittVector.map f ξ ∣ teichmuller p x - p) :
    WittVector.map (j.comp f) ξ ∣ teichmuller p (j x) - p := by
  have hm : WittVector.map (j.comp f) ξ = WittVector.map j (WittVector.map f ξ) :=
    WittVector.ext fun _ => rfl
  rw [hm, ← map_teichmuller, ← map_natCast (WittVector.map (p := p) j), ← map_sub]
  exact map_dvd (WittVector.map j) h

private theorem solve_complete [CharP A p] [PerfectRing A p] (v : WittVector p A)
    (t : A) (ht : IsRegular t) (hn : ¬IsUnit t) :
    ∃ (P : Type) (_ : CommRing P) (_ : CharP P p) (_ : PerfectRing P p) (g : A →+* P),
      IsAdicComplete (span {g t}) P ∧ g t ∈ P⁰ ∧ (reduction g t).FaithfullyFlat ∧
      ∃ x : P, WittVector.map g (generator v t) ∣ teichmuller p x - p := by
  obtain ⟨D, _, _, f, hr, hf, x, Y, hY⟩ := solve v t ht hn
  have hd : WittVector.map f (generator v t) ∣ teichmuller p x - p := by
    refine ⟨Y, ?_⟩
    rw [generator, map_add, map_teichmuller, map_mul, map_natCast, map_neg, map_add, map_one,
      map_mul, map_natCast, add_mul, hY, rhs]
    ring
  let a := PerfectClosure.of D p (f t)
  let P := AdicCompletion (span {a}) (PerfectClosure D p)
  let j := (algebraMap (PerfectClosure D p) P).comp (PerfectClosure.of D p)
  obtain ⟨hperf, hu, hff⟩ := completed_perfection p hr hf
  refine ⟨P, _, char_of_flat (p := p) hn hff, hperf, j.comp f, ?_, hu.mem_nonZeroDivisors,
    hff, j x, ?_⟩
  · have hc := (IsAdicComplete.map_algebraMap_iff (S := P) (span {a}) P).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton a))
    rw [Ideal.map_span, Set.image_singleton] at hc
    exact hc
  · exact map_solution j hd

variable [IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]

private theorem normalized_kernel :
    ∃ (t : PreTilt A p) (v : WittVector p (PreTilt A p)),
      RingHom.ker (fontaineTheta A p) = span {generator v t} ∧ Associated t.untilt (p : A) := by
  obtain ⟨s, hs⟩ := IsIntegralPerfectoid.exists_associated_untilt_natCast (p := p) (A := A)
  obtain ⟨d, hd⟩ := hs.symm.dvd
  obtain ⟨e, he⟩ := hs.dvd
  obtain ⟨z, c, hc⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_untilt (p := p) e
  obtain ⟨v, hv⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (-(d * c))
  let t := s * z
  have ht : t.untilt = (p : A) * (1 + p * (-(d * c))) := by
    have hz : z.untilt = e - p * c := by rw [← hc, sub_sub_cancel]
    rw [show t = s * z from rfl, map_mul, hz, mul_sub, ← he, hd]
    ring
  have hker : RingHom.ker (fontaineTheta A p) = span {generator v t} := by
    refine (IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished ?_).mpr
      (generator_distinguished v t)
    rw [RingHom.mem_ker, generator, map_add, fontaineTheta_teichmuller,
      map_mul (fontaineTheta A p), map_natCast, map_neg, map_add, map_one,
      map_mul (fontaineTheta A p), map_natCast, hv, ht, ← mul_add, add_neg_cancel, mul_zero]
  refine ⟨t, v, hker, ?_⟩
  have ha := IsIntegralPerfectoid.associated_untilt_coeff_zero hker
  rwa [generator_zero] at ha

end Normalization

section Transport

variable [IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)] {P : Type} [CommRing P]
  [CharP P p] [PerfectRing P p] (g : PreTilt A p →+* P)

private theorem flat_untilt {t : PreTilt A p} (ht : Associated t.untilt (p : A))
    (hf : (reduction g t).FaithfullyFlat) (J : Ideal (WittVector p P))
    (hJ : J.map WittVector.constantCoeff = span {g t})
    (h : A →+* (WittVector p P ⧸ J))
    (hh : ∀ w, h (fontaineTheta A p w) = Ideal.Quotient.mk J (WittVector.map g w)) :
    (ModP.map p h).FaithfullyFlat := by
  have hs : span {t.untilt} = span {(p : A)} := by
    obtain ⟨u, hu⟩ := ht
    rw [← hu, span_singleton_mul_right_unit u.isUnit]
  let e := (PreTilt.quotientSpanEquiv ht.dvd).trans (quotEquivOfEq hs)
  let d := J.wittVectorQuotientPEquiv.trans (quotEquivOfEq hJ)
  have eq : ModP.map p h = d.symm.toRingHom.comp ((reduction g t).comp e.symm.toRingHom) := by
    refine RingHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := e.surjective a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    apply (RingEquiv.eq_symm_apply _).mpr
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [show e (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z.untilt by
          dsimp only [e]
          rw [RingEquiv.trans_apply, PreTilt.quotientSpanEquiv_mk, quotEquivOfEq_mk],
      ModP.map_mk, ← fontaineTheta_teichmuller, hh, map_teichmuller, reduction_mk]
    dsimp only [d]
    rw [RingEquiv.trans_apply, wittVectorQuotientPEquiv_mk_mk, quotEquivOfEq_mk,
      teichmuller_coeff_zero]
  rw [eq]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ _
    (RingHom.FaithfullyFlat.respectsIso.2 _ _ hf)

private theorem cover_of_equation {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (fontaineTheta A p) = span {ξ})
    (ht : Associated (ξ.coeff 0).untilt (p : A))
    (hc : IsAdicComplete (span {g (ξ.coeff 0)}) P) (hr : g (ξ.coeff 0) ∈ P⁰)
    (hf : (reduction g (ξ.coeff 0)).FaithfullyFlat)
    (x : P) (hx : WittVector.map g ξ ∣ teichmuller p x - p) :
    ∃ (T : Type) (_ : CommRing T) (h : A →+* T) (hh : Cover p h),
      let _ := hh.perfectoid
      let _ : Fact ¬IsUnit (p : T) := ⟨hh.not_isUnit⟩
      ∃ u : PreTilt T p, u.untilt = (p : T) := by
  let J := span {WittVector.map g ξ}
  let T := WittVector p P ⧸ J
  have hJ : J.map WittVector.constantCoeff = span {g (ξ.coeff 0)} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply, WittVector.map_coeff]
  have hle : RingHom.ker (fontaineTheta A p) ≤ J.comap (WittVector.map g) := by
    rw [hker, span_singleton_le_iff_mem, mem_comap]
    exact mem_span_singleton_self _
  let h : A →+* T := (quotientMap J (WittVector.map g) hle).comp
    (RingHom.quotientKerEquivOfSurjective
      IsIntegralPerfectoid.surjective_fontaineTheta).symm.toRingHom
  have hff := flat_untilt g ht hf J hJ h (fun w => by
    dsimp only [h]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingHom.quotientKerEquivOfSurjective_symm_apply, quotientMap_mk])
  have : IsAdicComplete (span {(WittVector.map g ξ).coeff 0}) P := by
    rw [WittVector.map_coeff]
    exact hc
  have hdist := IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hker
  have hperf : IsIntegralPerfectoid p T := (hdist.map g).isIntegralPerfectoid_quotient
  have hreg : (p : T) ∈ T⁰ := by
    have hu := mk_natCast_mem_nonZeroDivisors (WittVector.map g ξ) (by
      rw [WittVector.map_coeff]
      exact hr)
    rwa [map_natCast] at hu
  have cov : Cover p h := ⟨hperf, hreg, hff⟩
  have : Fact ¬IsUnit (p : T) := ⟨cov.not_isUnit⟩
  have : IsAdicComplete (J.map WittVector.constantCoeff) P := hJ.symm ▸ hc
  refine ⟨T, _, h, cov, J.equivPreTiltQuotient x, ?_⟩
  rw [Ideal.equivPreTiltQuotient_untilt, ← map_natCast (Ideal.Quotient.mk J)]
  exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hx)

end Transport

/-- Paper: Complete I.3.5.3.1, pp. 102–103. An auxiliary case of the André
construction. After a perfectoid cover faithfully flat modulo `p`, the prime
admits a compatible system of roots, with no scalar field on the base. -/
theorem exists_tilt_cover [IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hA : (p : A) ∈ A⁰) :
    ∃ (T : Type) (_ : CommRing T) (h : A →+* T) (hh : Cover p h),
      let _ := hh.perfectoid
      let _ : Fact ¬IsUnit (p : T) := ⟨hh.not_isUnit⟩
      ∃ u : PreTilt T p, u.untilt = (p : T) := by
  obtain ⟨t, v, hker, ht⟩ := normalized_kernel (A := A) (p := p)
  have hr : IsRegular t := by
    apply isRegular_iff_mem_nonZeroDivisors.mpr
    apply PreTilt.mem_nonZeroDivisors_of_untilt
    obtain ⟨u, hu⟩ := ht.symm
    rw [← hu]
    exact mul_mem hA u.isUnit.mem_nonZeroDivisors
  have hn : ¬ IsUnit t := fun h => (Fact.out : ¬ IsUnit (p : A))
    (isUnit_of_dvd_unit ht.symm.dvd (h.map PreTilt.untilt))
  obtain ⟨P, _, _, _, g, hc, hu, hf, x, hx⟩ := solve_complete v t hr hn
  refine cover_of_equation g hker ?_ ?_ ?_ ?_ x hx
  all_goals rwa [generator_zero]

end Masullo.Foundations.PrismaticSite.AOmega.Andre
