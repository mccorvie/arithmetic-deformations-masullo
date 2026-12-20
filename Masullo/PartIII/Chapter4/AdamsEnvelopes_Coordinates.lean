module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothLocalCoordinates
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # Cancellation for the special fibre of Adams fractions

For Complete III.4.2.1.1, pp. 310–311. Adapt the flat-coordinate argument from
Part II, GlobalPrismSupplements/PrimeReduction/Coordinates, to arbitrary residue
cardinality and a divisor whose Frobenius transform is an associate.
-/

public section
noncomputable section
namespace Masullo.ADIII.AdamsFibre

/-- Divided Frobenius identities on the fibre, before cancellation of the divisor. -/
structure Ops {T : Type} [CommRing T] (p : ℕ) (π : T) where
  φ : T →+* T
  δ : T → T
  u : Tˣ
  formula : ∀ x, φ x = x ^ p + π * δ x
  twisted : δ π = ↑u - π ^ (p - 1)
  mul : ∀ x y, δ (x * y) = x ^ p * δ y + δ x * φ y
  k : T
  add : ∀ S : Subring T, k ∈ S → ∀ x ∈ S, ∀ y ∈ S, δ x ∈ S → δ y ∈ S → δ (x + y) ∈ S
  two : 2 ≤ p

section
variable {T : Type} [CommRing T] {p : ℕ} {π : T} (D : Ops p π)

private theorem delta_pow_of_division {x b v : T}
    (hf : D.φ x = π * b) (hx : x ^ p = π * v) (hd : D.δ x = b - v) (n : ℕ) :
    D.δ (x ^ (n + 1)) = π ^ n * (b ^ (n + 1) - v ^ (n + 1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n + 1), D.mul, ih, ← pow_mul, Nat.mul_comm (n + 1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ π n, pow_succ b (n + 1), pow_succ v (n + 1)]
    ring

private theorem next_division {x b : T} (hx : D.φ x = π * b) :
    let v := b - D.δ x
    x ^ p = π * v ∧ D.φ v = π * (↑D.u⁻¹ * π ^ (p - 2) * b ^ p) := by
  let v := b - D.δ x
  have hv : x ^ p = π * v := by
    rw [D.formula] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have := D.two
  have hp1 : p - 1 + 1 = p := by omega
  have hp2 : p - 2 + 1 = p - 1 := by omega
  have hd := delta_pow_of_division D hx hv (show D.δ x = b - v by dsimp [v]; ring) (p - 1)
  rw [hp1, hv, D.mul, D.twisted, D.formula] at hd
  change D.φ v = _
  apply D.u.isUnit.mul_left_cancel
  rw [mul_left_comm, ← mul_assoc (↑D.u : T), ← mul_assoc (↑D.u : T), Units.mul_inv, one_mul, D.formula]
  have he : π ^ p = π ^ (p - 1) * π := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : π ^ (p - 1) = π * π ^ (p - 2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

/-- The two entries record a divided power and a chosen quotient of its Frobenius. -/
@[expose] def divisions (x b : T) : ℕ → T × T
  | 0 => (x, b)
  | n + 1 => let t := divisions x b n
           (t.2 - D.δ t.1, ↑D.u⁻¹ * π ^ (p - 2) * t.2 ^ p)

/-- The tower equations require no cancellation on the fibre. -/
theorem divisions_spec (x b : T) (h : D.φ x = π * b) (n : ℕ) :
    D.φ (divisions D x b n).1 = π * (divisions D x b n).2 ∧
    (divisions D x b n).1 ^ p = π * (divisions D x b (n + 1)).1 := by
  have hf : ∀ j, D.φ (divisions D x b j).1 = π * (divisions D x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (next_division D ih).2
  exact ⟨hf n, (next_division D (hf n)).1⟩

end
section
open MvPolynomial

section
variable {R σ : Type} [CommRing R]

private theorem variable_pow_cancel (s : Set σ) {i : σ} (hi : i ∉ s) (p : ℕ)
    (f : MvPolynomial σ R)
    (hf : MvPolynomial.X i ^ p * f ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s)) :
    f ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s) := by
  classical
  have hcrit (a : MvPolynomial σ R) :
      a ∈ Ideal.span ((fun k => MvPolynomial.X k ^ p) '' s) ↔
        ∀ m ∈ a.support, ∃ j ∈ s, p ≤ m j := by
    have h := @mem_ideal_span_monomial_image σ R _ a ((fun k => Finsupp.single k p) '' s)
    simpa only [Set.image_image, X_pow_eq_monomial, Set.mem_image, exists_exists_and_eq_and,
      Finsupp.single_le_iff] using h
  apply (hcrit _).mpr
  intro m hm
  have hh : Finsupp.single i p + m ∈ (MvPolynomial.X i ^ p * f).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul]
    simpa only [one_mul] using mem_support_iff.mp hm
  obtain ⟨j, hj, hle⟩ := (hcrit _).mp hf _ hh
  exact ⟨j, hj, by simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi),
    zero_add] using hle⟩

/-- Modulo π, each division relation becomes a power of its own variable. Adding a
finite set of these relations therefore preserves π-saturation. -/
private theorem division_relations_saturated (p : ℕ) (π : R) (hp : IsRegular π)
    (next : σ → σ) (f : MvPolynomial σ R)
    (rel : σ → MvPolynomial σ R)
    (hrel : ∀ j, rel j = MvPolynomial.X j ^ p - (C π : MvPolynomial σ R) * MvPolynomial.X (next j))
    (hf : (C π : MvPolynomial σ R) * f ∈ Ideal.span (Set.range rel)) :
    f ∈ Ideal.span (Set.range rel) := by
  classical
  let I := Ideal.span {π}
  let q := MvPolynomial.map (σ := σ) (Ideal.Quotient.mk I)
  have hq : Function.Surjective q := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q = Ideal.span {(C π : MvPolynomial σ R)} := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  have hpq : q (C π : MvPolynomial σ R) = 0 := RingHom.mem_ker.mp
    (hk.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hr (j : σ) : q (rel j) = MvPolynomial.X j ^ p := by
    rw [hrel, map_sub, map_mul, map_pow, hpq, zero_mul, sub_zero]
    exact congrArg (· ^ p) (MvPolynomial.map_X _ _)
  let J (s : Set σ) := Ideal.span (rel '' s)
  have hmap (s : Set σ) : (J s).map q = Ideal.span ((fun j => MvPolynomial.X j ^ p) '' s) := by
    simp only [J, Ideal.map_span, Set.image_image, hr]
  have hfin (s : Finset σ) : ∀ b : MvPolynomial σ R, C π * b ∈ J s → b ∈ J s := by
    induction s using Finset.induction_on with
    | empty =>
      intro b hb
      simp only [Finset.coe_empty, J, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hb ⊢
      have hpr : IsRegular (C π : MvPolynomial σ R) := by
        have h := Module.Flat.isSMulRegular_of_isRegular (M := MvPolynomial σ R) hp
        exact isLeftRegular_iff_isRegular.mp fun x y he =>
          h (by simpa only [Algebra.smul_def, algebraMap_eq] using he)
      exact hpr.left.mul_left_eq_zero_iff.mp hb
    | insert i s hi ih =>
      intro b hb
      have he : J (↑(insert i s : Finset σ)) = J s ⊔ Ideal.span {rel i} := by
        simp only [J, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]
      rw [he] at hb ⊢
      obtain ⟨u, hu, v, hv, hs⟩ := Submodule.mem_sup.mp hb
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hv
      have hzero := congrArg q hs
      simp only [map_add, map_mul, hr, hpq, zero_mul] at hzero
      have hmem : MvPolynomial.X i ^ p * q k ∈ (J s).map q := by
        rw [eq_neg_of_add_eq_zero_right hzero]
        exact ((J s).map q).neg_mem (Ideal.mem_map_of_mem _ hu)
      rw [hmap] at hmem
      have hkq := variable_pow_cancel (s : Set σ) hi p _ hmem
      rw [← hmap] at hkq
      obtain ⟨z, hz, hzq⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hkq
      have hsub : k - z ∈ RingHom.ker q := by rw [RingHom.mem_ker, map_sub, hzq, sub_self]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hk ▸ hsub)
      have hmul : C π * (b - rel i * w) = u + rel i * z := by
        linear_combination -hs + rel i * hw
      have hsmall := ih (b - rel i * w) (hmul ▸ (J s).add_mem hu ((J s).mul_mem_left _ hz))
      exact Submodule.mem_sup.mpr ⟨_, hsmall, _, Ideal.mem_span_singleton.mpr ⟨w, rfl⟩, sub_add_cancel _ _⟩
  obtain ⟨t, ht, htf⟩ := Submodule.mem_span_finite_of_mem_span hf
  choose j hj using fun z : t => ht z.property
  let s := Finset.univ.image j
  have hle : Ideal.span (t : Set (MvPolynomial σ R)) ≤ J s := by
    apply Ideal.span_mono
    intro z hz
    exact ⟨j ⟨z, hz⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hj _⟩
  exact Ideal.span_mono (Set.image_subset_range _ _) (hfin s f (hle htf))
end
section
open scoped TensorProduct
variable {R B T σ : Type} [CommRing R] [CommRing B] [CommRing T] [Algebra R B]

private def clearedSubring {V W : Type} [CommRing V] [CommRing W] (e : V →+* W) (π : V) :
    Subring W where
  carrier := {z | ∃ n : ℕ, (e π) ^ n * z ∈ e.range}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, h⟩
    exact ⟨n, by rw [mul_neg]; exact e.range.neg_mem h⟩
  mul_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨n + m, by convert e.range.mul_mem hx hy using 1; ring⟩
  add_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    refine ⟨n + m, ?_⟩
    convert e.range.add_mem (e.range.mul_mem (e.range.pow_mem (⟨π, rfl⟩ : (e π) ∈ e.range) m) hx)
      (e.range.mul_mem (e.range.pow_mem (⟨π, rfl⟩ : (e π) ∈ e.range) n) hy) using 1
    ring

/-- A tower of power divisions over flat coordinates embeds its generated algebra in the
localization at the divisor whenever the coefficient ring embeds there. -/
private theorem regular_of_coordinate_towers (p : ℕ) (π : R) (hp : IsRegular π)
    (t : σ → B) (ht : (aeval t : MvPolynomial σ R →ₐ[R] B).toRingHom.Flat)
    (c : B →+* T) (hc : Function.Injective c)
    (w : σ → ℕ → T) (hw : ∀ i, w i 0 = c (t i))
    (hpow : ∀ i n, w i n ^ p = (c (algebraMap R B π)) * w i (n + 1))
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ i n, w i n ∈ H) → H = ⊤) :
    IsRegular (c (algebraMap R B π)) := by
  classical
  -- Present all the towers over the polynomial coordinate ring before flat base change.
  let P' := MvPolynomial σ R
  let Y := MvPolynomial (σ × ℕ) R
  let rel (j : σ × ℕ) : Y := MvPolynomial.X j ^ p - (C π : Y) * MvPolynomial.X (j.1, j.2 + 1)
  let J := Ideal.span (Set.range rel)
  let U := Y ⧸ J
  let q := Ideal.Quotient.mk J
  let xs (i : σ) := q (MvPolynomial.X (i, 0))
  let f : P' →+* U := MvPolynomial.eval₂Hom (q.comp MvPolynomial.C) xs
  let g : P' →+* B := (aeval t : P' →ₐ[R] B).toRingHom
  let := f.toAlgebra
  let := g.toAlgebra
  let : Module.Flat P' B := ht
  let V := U ⊗[P'] B
  let j : U →+* V := Algebra.TensorProduct.includeLeftRingHom
  let k : B →+* V := Algebra.TensorProduct.includeRight.toRingHom
  have hpr : IsRegular (q (C π)) := by
    apply isLeftRegular_iff_isRegular.mp
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply division_relations_saturated p π hp (fun j : σ × ℕ => (j.1, j.2 + 1)) b rel (fun _ => rfl)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rwa [map_mul]
  have hflat : Module.Flat U V := inferInstance
  have hreg : IsRegular (j (q (C π))) := by
    have h := Module.Flat.isSMulRegular_of_isRegular (M := V) hpr
    exact isLeftRegular_iff_isRegular.mp fun x y he =>
      h (by simpa only [Algebra.smul_def, show j = algebraMap U V from rfl] using he)
  let ev : Y →+* T := MvPolynomial.eval₂Hom (c.comp (algebraMap R B)) (fun j => w j.1 j.2)
  let e : U →+* T := Ideal.Quotient.lift J ev (by
    change Ideal.span (Set.range rel) ≤ RingHom.ker ev
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp only [rel, map_sub, map_pow, map_mul, sub_eq_zero]
    have hev (k : σ × ℕ) : ev (MvPolynomial.X k) = w k.1 k.2 := eval₂Hom_X' _ _ _
    rw [hev, hev, hpow, show ev (C π) = c (algebraMap R B π) from eval₂Hom_C _ _ _])
  have hem (i : σ × ℕ) : e (q (MvPolynomial.X i)) = w i.1 i.2 := MvPolynomial.eval₂Hom_X' _ _ _
  let := (c.comp g).toAlgebra
  let ce : B →ₐ[P'] T := { toRingHom := c, commutes' := fun _ => rfl }
  have hec : e.comp f = c.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change e (f (MvPolynomial.C r)) = c (g (MvPolynomial.C r))
      rw [show f (MvPolynomial.C r) = q (MvPolynomial.C r) from MvPolynomial.eval₂Hom_C _ _ _]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (congrArg c (MvPolynomial.aeval_C t r).symm)
    · intro i
      change e (f (MvPolynomial.X i)) = c (g (MvPolynomial.X i))
      rw [show f (MvPolynomial.X i) = xs i from MvPolynomial.eval₂Hom_X' _ _ _, hem, hw]
      exact congrArg c (MvPolynomial.aeval_X t i).symm
  let ue : U →ₐ[P'] T := { toRingHom := e, commutes' := RingHom.congr_fun hec }
  let v := Algebra.TensorProduct.lift ue ce (fun _ _ => Commute.all _ _)
  have hj (x : U) : v (j x) = e x := by
    change v (x ⊗ₜ[P'] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hk (x : B) : v (k x) = c x := by simp [v, k, ce]
  have hsur : Function.Surjective v := by
    apply RingHom.range_eq_top.mp
    apply hgen
    · rintro _ ⟨b, rfl⟩
      exact ⟨k b, hk b⟩
    · intro i n
      exact ⟨j (q (MvPolynomial.X (i, n))), (hj _).trans (hem _)⟩
  -- A power of π clears each tower variable, hence every element of the tensor product.
  let H := clearedSubring k (algebraMap R B π)
  have hkH (b : B) : k b ∈ H := ⟨0, by rw [pow_zero, one_mul]; exact ⟨b, rfl⟩⟩
  have hcoeff (x : P') : j (f x) = k (g x) :=
    by
    change (algebraMap P' U x) ⊗ₜ[P'] 1 = 1 ⊗ₜ[P'] (algebraMap P' B x)
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  have hcπ : j (q (C π)) = k (algebraMap R B π) := by
    have h := hcoeff (C π)
    rw [show f (C π) = q (C π) from eval₂Hom_C _ _ _,
      show g (C π) = algebraMap R B π from aeval_C _ _] at h
    exact h
  have hX (i : σ) (n : ℕ) : j (q (MvPolynomial.X (i, n))) ∈ H := by
    induction n with
    | zero =>
      have hh := hcoeff (MvPolynomial.X i)
      rw [show f (MvPolynomial.X i) = q (MvPolynomial.X (i, 0)) from MvPolynomial.eval₂Hom_X' _ _ _] at hh
      exact hh.symm ▸ hkH _
    | succ n ih =>
      have hr : q (rel (i, n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, rfl⟩)
      have hh := congrArg j hr
      simp only [rel, map_sub, map_pow, map_mul, hcπ, map_zero, sub_eq_zero] at hh
      obtain ⟨d, hd⟩ := H.pow_mem ih p
      exact ⟨d + 1, by rwa [pow_succ, mul_assoc, ← hh]⟩
  have hjH (b : U) : j b ∈ H := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction z using MvPolynomial.induction_on with
    | C r =>
      have hh := hcoeff (MvPolynomial.C r)
      rw [show f (MvPolynomial.C r) = q (MvPolynomial.C r) from MvPolynomial.eval₂Hom_C _ _ _] at hh
      exact hh.symm ▸ hkH _
    | add x y hx hy => rw [map_add, map_add]; exact H.add_mem hx hy
    | mul_X x i hx => rw [map_mul, map_mul]; exact H.mul_mem hx (hX i.1 i.2)
  have hclear (z : V) : z ∈ H := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have h : (a ⊗ₜ[P'] (1:B)) * ((1:U) ⊗ₜ[P'] b) ∈ H := H.mul_mem (hjH a) (hkH b)
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
    | add x y hx hy => exact H.add_mem hx hy
  have hinj : Function.Injective v := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n, b, hb⟩ := hclear z
    have he := congrArg v hb
    rw [hk, map_mul, map_pow, hk, hz, mul_zero] at he
    have hb0 := hc (he.trans (map_zero c).symm)
    rw [hb0, map_zero] at hb
    rw [← hcπ] at hb
    exact (hreg.left.pow n).mul_left_eq_zero_iff.mp hb.symm
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨b, rfl⟩ := hsur y
  exact congrArg v (hreg.left (hinj (by simpa only [map_mul, hcπ, hk] using hxy)))
end
section
open IsLocalization

/-- Denominators that reduce to a power of the chart element modulo π. -/
private def coordinateDenoms {B : Type} [CommRing B] (π g : B) : Submonoid B :=
  let q := Ideal.Quotient.mk (Ideal.span {π})
  (Submonoid.powers (q g)).comap q

private theorem coordinateDenoms_self {B : Type} [CommRing B] (π g : B) :
    g ∈ coordinateDenoms π g := Submonoid.mem_powers _

/-- Enlarging the denominators by elements congruent to powers of g modulo π detects
π-torsion on the original principal open. -/
private theorem regular_away_of_coordinateDenoms {B T : Type} [CommRing B] [CommRing T]
    (π g : B) (c : B →+* T)
    (h : IsRegular (algebraMap T (Localization ((coordinateDenoms π g).map c)) (c π))) :
    IsRegular (algebraMap T (Localization.Away (c g)) (c π)) := by
  let M := coordinateDenoms π g
  let S := M.map c
  let V := Localization.Away (c g)
  let W := Localization S
  let l := algebraMap T V
  have hle : Submonoid.powers (c g) ≤ S :=
    Submonoid.powers_le.mpr ⟨g, coordinateDenoms_self _ _, rfl⟩
  let := localizationAlgebraOfSubmonoidLe V W _ _ hle
  have := localization_isScalarTower_of_submonoid_le V W _ _ hle
  have := isLocalization_of_submonoid_le V W _ _ hle
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  have he := congrArg (algebraMap V W) hz
  rw [map_mul, ← IsScalarTower.algebraMap_apply, map_zero] at he
  have hzero := h.left.mul_left_eq_zero_iff.mp he
  obtain ⟨⟨_, u, ⟨s, hs, rfl⟩, rfl⟩, hu⟩ :=
    (IsLocalization.map_eq_zero_iff (S.map l) W z).mp hzero
  let q := Ideal.Quotient.mk (Ideal.span {π})
  obtain ⟨n, hn⟩ := (show q s ∈ Submonoid.powers (q g) from hs)
  have hh : q (g ^ n) = q s := (map_pow _ _ _).trans hn
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
  have hh' := congrArg (l.comp c) hr
  simp only [map_sub, map_mul, map_pow, RingHom.comp_apply] at hh'
  have hgz : (l (c g)) ^ n * z = 0 := by
    change l (c s) * z = 0 at hu
    calc
      _ = (l (c s) + l (c π) * l (c r)) * z := by rw [← hh']; ring
      _ = 0 := by rw [add_mul, hu, mul_right_comm, hz, zero_mul, zero_add]
  exact ((IsLocalization.Away.algebraMap_isUnit (c g) (S := V)).pow n).mul_right_eq_zero.mp hgz

end
section
open IsLocalization

private def clearBy {T : Type} [CommRing T] (M : Submonoid T) (S : Subring T)
    (hM : ∀ r ∈ M, r ∈ S) : Subring T where
  carrier := {z | ∃ s : M, s.val * z ∈ S}
  one_mem' := ⟨1, by simp⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := by rintro z ⟨s, hs⟩; exact ⟨s, by rw [mul_neg]; exact S.neg_mem hs⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    change s.val * t.val * (x + y) ∈ S
    convert S.add_mem (S.mul_mem (hM _ t.property) hs) (S.mul_mem (hM _ s.property) ht) using 1
    ring
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    change s.val * t.val * (x * y) ∈ S
    convert S.mul_mem hs ht using 1
    ring

private theorem delta_clearBy {T : Type} [CommRing T] {p : ℕ} {a : T} (D : Ops p a)
    (M : Submonoid T) (S : Subring T) (hM : ∀ r ∈ M, r ∈ S)
    (hφ : ∀ r ∈ M, D.φ r ∈ M) (hS : ∀ z ∈ S, D.δ z ∈ S)
    (z : T) (hz : z ∈ clearBy M S hM) : D.δ z ∈ clearBy M S hM := by
  obtain ⟨s, hs⟩ := hz
  refine ⟨⟨s.val ^ p * D.φ s.val, M.mul_mem (M.pow_mem s.property _) (hφ _ s.property)⟩, ?_⟩
  have hd := D.mul z s.val
  have hr : s.val ^ p * D.φ s.val * D.δ z =
      s.val ^ p * D.δ (s.val * z) - (s.val * z) ^ p * D.δ s.val := by
    rw [mul_comm s.val z, hd, mul_pow]
    ring
  exact hr ▸ S.sub_mem (S.mul_mem (S.pow_mem (hM _ s.property) p) (hS _ hs))
    (S.mul_mem (S.pow_mem hs p) (hS _ (hM _ s.property)))

/-- On inverting a Frobenius-stable set of coefficients, the towers of the chosen
equations generate if their numerators generate the ideal after inverting g. -/
private theorem cleared_divisions_generate {B P' T σ : Type} [CommRing B] [CommRing P'] [CommRing T]
    {p : ℕ} {a : T} (D : Ops p a) (q : P' →+* B) (c : B →+* T)
    (ha : a ∈ c.range) (hu : (↑D.u⁻¹ : T) ∈ c.range) (hk : D.k ∈ c.range)
    (M : Submonoid T) (hM : ∀ s ∈ M, s ∈ c.range) (hφM : ∀ s ∈ M, D.φ s ∈ M)
    (K J : Ideal P') (b : K →+ T)
    (hmul : ∀ (r : P') (x : K), b (r • x) = D.φ (c (q r)) * b x)
    (hker : J ≤ K) (hJ : ∀ x : K, x.val ∈ J → b x ∈ c.range)
    (hδ : ∀ r : B, D.δ (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, D.δ z ∈ H) → H = ⊤)
    (g : P') (hg : c (q g) ∈ M) (x : σ → K)
    (hx : ∀ y ∈ K, ∃ n : ℕ, g ^ n * y ∈ J ⊔ Ideal.span (Set.range fun i => (x i).val)) :
    letI := c.toAlgebra
    let v (i : σ) := divisions D (c (q (x i).val)) (b (x i))
    let S := Algebra.adjoin B (Set.range fun j : σ × ℕ => (v j.1 j.2).1)
    ∀ z : T, ∃ s : M, s.val * z ∈ S := by
  let := c.toAlgebra
  let v (i : σ) := divisions D (c (q (x i).val)) (b (x i))
  let S := Algebra.adjoin B (Set.range fun z : σ × ℕ => (v z.1 z.2).1)
  have hv (i : σ) (n : ℕ) : (v i n).1 ∈ S := Algebra.subset_adjoin ⟨(i, n), rfl⟩
  have hcoeff : c.range ≤ S.toSubring := by rintro _ ⟨z, rfl⟩; exact S.algebraMap_mem z
  have hb0 (i : σ) : b (x i) ∈ S := by
    have hv1 : b (x i) - D.δ (c (q (x i).val)) ∈ S := hv i 1
    simpa only [sub_add_cancel] using S.add_mem hv1 (hcoeff (hδ (q (x i).val)))
  have hbv (i : σ) (n : ℕ) : (v i n).2 ∈ S := by
    induction n with
    | zero => exact hb0 i
    | succ n ih => exact S.mul_mem (S.mul_mem (hcoeff hu) (S.pow_mem (hcoeff ha) _)) (S.pow_mem ih _)
  have hst : ∀ z ∈ S, D.δ z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨⟨i, n⟩, rfl⟩ := hz
      have he : (v i (n + 1)).1 = (v i n).2 - D.δ (v i n).1 := rfl
      have h := S.sub_mem (hbv i n) (he ▸ hv i (n + 1))
      rwa [sub_sub_self] at h
    | algebraMap r => exact hcoeff (hδ r)
    | add z y hz hy hd he =>
      exact D.add S.toSubring (hcoeff hk) _ hz _ hy hd he
    | mul z y hz hy hd he =>
      rw [D.mul, D.formula]
      exact S.add_mem (S.mul_mem (S.pow_mem hz _) he)
        (S.mul_mem hd (S.add_mem (S.pow_mem hy _) (S.mul_mem (hcoeff ha) he)))
  let hMS := fun r hr => hcoeff (hM r hr)
  let D' := clearBy M S.toSubring hMS
  have hSD : S.toSubring ≤ D' := fun z hz => ⟨1, by simpa only [Submonoid.coe_one, one_mul] using hz⟩
  have hφmem (r : P') : D.φ (c (q r)) ∈ S := by
    rw [D.formula]
    exact S.add_mem (S.pow_mem (S.algebraMap_mem _) _) (S.mul_mem (hcoeff ha) (hcoeff (hδ _)))
  let good : Ideal P' :=
    { carrier := {r | ∃ hr : r ∈ K, b ⟨r, hr⟩ ∈ D'}
      zero_mem' := ⟨K.zero_mem, by
        simpa only [show (⟨0, K.zero_mem⟩ : K) = 0 from rfl, map_zero] using D'.zero_mem⟩
      add_mem' := by
        rintro r z ⟨hr, hr'⟩ ⟨hz, hz'⟩
        exact ⟨K.add_mem hr hz, (b.map_add ⟨r, hr⟩ ⟨z, hz⟩).symm ▸ D'.add_mem hr' hz'⟩
      smul_mem' := by
        rintro r z ⟨hz, hz'⟩
        exact ⟨K.mul_mem_left _ hz, (hmul r ⟨z, hz⟩).symm ▸ D'.mul_mem (hSD (hφmem _)) hz'⟩ }
  have hle : J ⊔ Ideal.span (Set.range fun i => (x i).val) ≤ good := by
    refine sup_le (fun r hr => ⟨hker hr, hSD (hcoeff (hJ _ hr))⟩) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨(x i).property, hSD (hb0 i)⟩
  have hball (z : K) : b z ∈ D' := by
    obtain ⟨n, hn⟩ := hx z z.property
    obtain ⟨_, hz⟩ := hle hn
    have he := hmul (g ^ n) z
    rw [map_pow, map_pow, map_pow] at he
    obtain ⟨s, hs⟩ := (show (D.φ (c (q g))) ^ n * b z ∈ D' from he ▸ hz)
    exact ⟨⟨s.val * (D.φ (c (q g))) ^ n, M.mul_mem s.property (M.pow_mem (hφM _ hg) n)⟩,
      by simpa only [mul_assoc] using hs⟩
  have htop := hgen D' (hcoeff.trans hSD) hball (delta_clearBy D M S.toSubring hMS hφM hst)
  exact fun z => (show z ∈ D' from htop ▸ trivial)
end
section
open IsLocalization

private theorem lift_coordinate_equations {P' B σ : Type} [CommRing P'] [CommRing B]
    (q : P' →+* B) (hq : Function.Surjective q) (K : Ideal P') (J : Ideal B)
    (hK : K = J.comap q) (g : P') (t : σ → Localization.Away (q g))
    (ht : J.map (algebraMap B _) = Ideal.span (Set.range t)) :
    ∃ (x : σ → K) (s : σ → Submonoid.powers (q g)),
      (∀ i, t i * algebraMap B _ (s i).val = algebraMap B _ (q (x i).val)) ∧
      ∀ y ∈ K, ∃ n : ℕ, g ^ n * y ∈ RingHom.ker q ⊔ Ideal.span (Set.range fun i => (x i).val) := by
  classical
  let V := Localization.Away (q g)
  let k := algebraMap B V
  have hm (i : σ) : t i ∈ J.map k := ht ▸ Ideal.subset_span ⟨i, rfl⟩
  choose v hv using fun i => (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (q g)) V).mp (hm i)
  choose r hr using fun i => hq (v i).1.val
  let x (i : σ) : K := ⟨r i, hK ▸ (show q (r i) ∈ J from hr i ▸ (v i).1.property)⟩
  let s (i : σ) := (v i).2
  have he (i : σ) : t i * k (s i).val = k (q (x i).val) := (hv i).trans (congrArg k (hr i).symm)
  refine ⟨x, s, he, ?_⟩
  let L := Ideal.span (Set.range fun i => (x i).val)
  have hle : J.map k ≤ (L.map q).map k := by
    rw [ht]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units V (s i))).mp
    rw [he]
    exact Ideal.mem_map_of_mem k (Ideal.mem_map_of_mem q (Ideal.subset_span ⟨i, rfl⟩))
  intro y hy
  have hy' : y ∈ J.comap q := hK ▸ hy
  have hm := hle (Ideal.mem_map_of_mem k hy')
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (q g)) V _ _).mp hm
  refine ⟨n, ?_⟩
  have hmem : g ^ n * y ∈ (L.map q).comap q := by simpa only [Ideal.mem_comap, map_mul, map_pow] using hn
  rwa [Ideal.comap_map_of_surjective _ hq, sup_comm] at hmem

end
section
open IsLocalization
/-- Lift the flat coordinates to numerators, construct their division towers, and descend
prime cancellation from the Frobenius-stable localization to the given principal open. -/
private theorem regular_from_local_coordinates {R P' B T σ : Type} [CommRing R] [CommRing P']
    [CommRing B] [Algebra R B] [CommRing T] {p : ℕ} {a : T} (D : Ops p a)
    (π : R) (hp : IsRegular π) (q : P' →+* B) (hq : Function.Surjective q)
    (K : Ideal P') (J : Ideal B) (hK : K = J.comap q)
    (c : B →+* T) (hc : Function.Injective c) (b : K →+ T)
    (ha : a = c (algebraMap R B π))
    (hu : (↑D.u⁻¹ : T) ∈ c.range) (hk : D.k ∈ c.range)
    (hb : ∀ x : K, D.φ (c (q x.val)) = a * b x)
    (hmul : ∀ (r : P') (x : K), b (r • x) = D.φ (c (q r)) * b x)
    (hJ : ∀ x : K, x.val ∈ RingHom.ker q → b x ∈ c.range)
    (hδ : ∀ r : B, D.δ (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, D.δ z ∈ H) → H = ⊤)
    (g : B) (t : σ → Localization.Away g)
    (ht : J.map (algebraMap B _) = Ideal.span (Set.range t))
    (hflat : (MvPolynomial.aeval t : MvPolynomial σ R →ₐ[R] Localization.Away g).toRingHom.Flat) :
    IsRegular (algebraMap T (Localization.Away (c g)) (c (algebraMap R B π))) := by
  obtain ⟨g, rfl⟩ := hq g
  let M := coordinateDenoms (algebraMap R B π) (q g)
  let V := Localization M
  let W := Localization (M.map c)
  let V₀ := Localization.Away (q g)
  let k := algebraMap B V
  let l := algebraMap T W
  let e : V →+* W := IsLocalization.map W c M.le_comap_map
  have he (r : B) : e (k r) = l (c r) := IsLocalization.map_eq M.le_comap_map r
  obtain ⟨x, s, hs, hspan⟩ := lift_coordinate_equations q hq K J hK g t ht
  have hle : Submonoid.powers (q g) ≤ M := Submonoid.powers_le.mpr (coordinateDenoms_self _ _)
  let := localizationAlgebraOfSubmonoidLe V₀ V _ _ hle
  have := localization_isScalarTower_of_submonoid_le V₀ V _ _ hle
  have := isLocalization_of_submonoid_le V₀ V _ _ hle
  let m := algebraMap V₀ V
  let a := k.comp q
  have hmk (z : B) : m (algebraMap B V₀ z) = k z := (IsScalarTower.algebraMap_apply B V₀ V z).symm
  let us (i : σ) := (IsLocalization.map_units V (⟨(s i).val, hle (s i).property⟩ : M)).unit
  have hrescale (i : σ) : m (t i) * (us i).val = a (x i).val := by
    change m (t i) * k (s i).val = k (q (x i).val)
    exact (congrArg (m (t i) * ·) (hmk _).symm).trans
      ((map_mul m _ _).symm.trans ((congrArg m (hs i)).trans (hmk _)))
  have hmflat : m.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat V (M.map (algebraMap B V₀)))
  let := ((algebraMap B V).comp (algebraMap R B)).toAlgebra
  have hfl : (MvPolynomial.aeval (fun i => m (t i)) : MvPolynomial σ R →ₐ[R] V).toRingHom.Flat := by
    have heq : (MvPolynomial.aeval (fun i => m (t i)) : MvPolynomial σ R →ₐ[R] V).toRingHom =
        m.comp (MvPolynomial.aeval t : MvPolynomial σ R →ₐ[R] V₀).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        change k (algebraMap R B r) = m (MvPolynomial.aeval t (MvPolynomial.C r))
        rw [MvPolynomial.aeval_C]
        exact (hmk (algebraMap R B r)).symm
      · intro i
        exact (MvPolynomial.aeval_X _ i).trans (congrArg m (MvPolynomial.aeval_X t i).symm)
    exact heq ▸ hflat.comp hmflat
  let v (i : σ) := divisions D (c (q (x i).val)) (b (x i))
  let u (i : σ) : Wˣ := Units.map e.toMonoidHom (us i)
  let w (i : σ) (n : ℕ) := (↑((u i)⁻¹) : W) ^ (p ^ n) * l (v i n).1
  have hw0 (i : σ) : w i 0 = e (m (t i)) := by
    change (↑((u i)⁻¹) : W) ^ (p ^ 0) * l (c (q (x i).val)) = _
    rw [pow_zero, pow_one, ← he]
    change _ * e (a (x i).val) = _
    rw [← hrescale, map_mul]
    change _ * (e (m (t i)) * (u i).val) = _
    rw [mul_left_comm, Units.inv_mul, mul_one]
  have hpow (i : σ) (n : ℕ) : w i n ^ p = e (k (algebraMap R B π)) * w i (n + 1) := by
    have h := congrArg l (divisions_spec D _ _ (hb (x i)) n).2
    simp only [map_pow, map_mul, ha, ← he] at h
    change (_ * l (v i n).1) ^ p = e (k (algebraMap R B π)) * (_ * l (v i (n + 1)).1)
    rw [mul_pow, ← pow_mul, show (l (v i n).1) ^ p = _ from h, mul_left_comm, pow_succ]
  apply regular_away_of_coordinateDenoms
  change IsRegular (l (c (algebraMap R B π)))
  rw [← he]
  apply regular_of_coordinate_towers p π hp (fun i => m (t i)) hfl e
    (IsLocalization.map_injective_of_injective M V W hc) w hw0 hpow
  intro H hcH hwH
  have hvl (i : σ) (n : ℕ) : l (v i n).1 ∈ H := by
    have hm := H.mul_mem (H.pow_mem (hcH ⟨(us i).val, rfl⟩) (p ^ n)) (hwH i n)
    change (u i).val ^ (p ^ n) * ((↑((u i)⁻¹) : W) ^ (p ^ n) * l (v i n).1) ∈ H at hm
    rwa [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at hm
  have hMc : ∀ s ∈ M.map c, s ∈ c.range := fun _ ⟨r, _, hr⟩ => ⟨r, hr⟩
  have hφM : ∀ s ∈ M.map c, D.φ s ∈ M.map c := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨d, hd⟩ := hδ r
    refine ⟨r ^ p + algebraMap R B π * d, ?_, ?_⟩
    · let ρ := Ideal.Quotient.mk (Ideal.span {algebraMap R B π})
      have hz : ρ (algebraMap R B π) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      change ρ (r ^ p + algebraMap R B π * d) ∈ Submonoid.powers (ρ (q g))
      rw [map_add, map_pow, map_mul, hz, zero_mul, add_zero]
      exact (Submonoid.powers _).pow_mem hr p
    · rw [map_add, map_pow, map_mul, hd, D.formula, ← ha]
  have hker : RingHom.ker q ≤ K := by
    intro r hr
    rw [hK]
    change q r ∈ J
    rw [RingHom.mem_ker.mp hr]
    exact J.zero_mem
  have hclear := cleared_divisions_generate D q c ⟨_, ha.symm⟩ hu hk (M.map c) hMc hφM K (RingHom.ker q) b
    hmul hker hJ hδ hgen g ⟨_, coordinateDenoms_self _ _, rfl⟩ x hspan
  let := c.toAlgebra
  let S := Algebra.adjoin B (Set.range fun j : σ × ℕ => (v j.1 j.2).1)
  have hS (z : T) (hz : z ∈ S) : l z ∈ H := by
    induction hz using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hvl i.1 i.2
    | algebraMap r => exact hcH ⟨k r, he r⟩
    | add _ _ _ _ h k => rw [map_add]; exact H.add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact H.mul_mem h k
  have hcancel (s : M) (z : W) (hz : l (c s.val) * z ∈ H) : z ∈ H := by
    let hu := IsLocalization.map_units V s
    have hm := H.mul_mem (hcH (show e (↑hu.unit⁻¹ : V) ∈ e.range from ⟨_, rfl⟩)) hz
    have hunit : e (↑hu.unit⁻¹ : V) * l (c s.val) = 1 := by
      exact (congrArg (e (↑hu.unit⁻¹ : V) * ·) ((congrArg e hu.unit_spec).trans (he s.val)).symm).trans
        ((map_mul e _ _).symm.trans ((congrArg e hu.unit.inv_mul).trans (map_one e)))
    rwa [← mul_assoc, hunit, one_mul] at hm
  have hlH (r : T) : l r ∈ H := by
    obtain ⟨⟨_, s, hs, rfl⟩, hr⟩ := hclear r
    apply hcancel ⟨s, hs⟩
    exact map_mul l _ _ ▸ hS _ hr
  apply top_unique
  intro z _
  obtain ⟨⟨r, ⟨_, s, hs, rfl⟩⟩, hr⟩ := IsLocalization.surj (M.map c) z
  apply hcancel ⟨s, hs⟩
  change z * l (c s) = l r at hr
  rw [mul_comm, hr]
  exact hlH r
end

end


section

variable {R P B T : Type} [CommRing R] [CommRing P] [CommRing B] [Algebra R B] [CommRing T]
  {p : ℕ} {a : T} (D : Ops p a) (q : P →+* B) (K : Ideal P) (c : B →+* T) (b : K →+ T)

/-- The division towers of all equations generate the fibre over the coefficients. -/
theorem generate
    (ha : a ∈ c.range) (hu : (↑D.u⁻¹ : T) ∈ c.range) (hk : D.k ∈ c.range)
    (hmul : ∀ (r : P) (x : K), b (r • x) = D.φ (c (q r)) * b x)
    (hδ : ∀ r : B, D.δ (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, D.δ z ∈ H) → H = ⊤)
    (H : Subring T) (hc : c.range ≤ H)
    (hw : ∀ (x : K) n, (divisions D (c (q x.val)) (b x) n).1 ∈ H) : H = ⊤ := by
  have hz (x : K) (hx : x.val ∈ (⊥ : Ideal P)) : b x ∈ c.range := by
    rw [show x = 0 from Subtype.ext (Ideal.mem_bot.mp hx), map_zero]
    exact c.range.zero_mem
  have h := cleared_divisions_generate D q c ha hu hk ⊥
    (fun _ hs ↦ (Submonoid.mem_bot.mp hs).symm ▸ c.range.one_mem)
    (fun _ hs ↦ by rw [Submonoid.mem_bot.mp hs, map_one]; exact Submonoid.one_mem _)
    K ⊥ b hmul bot_le hz hδ hgen 1
    (by rw [map_one, map_one]; exact Submonoid.one_mem _) id
    (fun y hy ↦ ⟨0, by rw [pow_zero, one_mul, bot_sup_eq]; exact Ideal.subset_span ⟨⟨y, hy⟩, rfl⟩⟩)
  let := c.toAlgebra
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨s, hs⟩ := h z
  rw [Submonoid.mem_bot.mp s.property, one_mul] at hs
  induction hs using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact hw j.1 j.2
  | algebraMap r => exact hc ⟨r, rfl⟩
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | mul _ _ _ _ hx hy => exact H.mul_mem hx hy

/-- On a smooth presentation, a regular scalar remains regular on the fibre generated
by the corresponding divided Frobenius fractions. -/
theorem regular_of_smooth [Algebra.Smooth R B]
    (π : R) (hp : IsRegular π) (hq : Function.Surjective q)
    {C : Type} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    (f : B →ₐ[R] C) (hf : Function.Surjective f) (hK : K = (RingHom.ker f.toRingHom).comap q)
    (hc : Function.Injective c) (ha : a = c (algebraMap R B π))
    (hu : (↑D.u⁻¹ : T) ∈ c.range) (hk : D.k ∈ c.range)
    (hb : ∀ x : K, D.φ (c (q x.val)) = a * b x)
    (hmul : ∀ (r : P) (x : K), b (r • x) = D.φ (c (q r)) * b x)
    (hJ : ∀ x : K, x.val ∈ RingHom.ker q → b x ∈ c.range)
    (hδ : ∀ r : B, D.δ (c r) ∈ c.range)
    (hgen : ∀ H : Subring T, c.range ≤ H → (∀ x, b x ∈ H) →
      (∀ z ∈ H, D.δ z ∈ H) → H = ⊤) : IsRegular a := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  by_contra hn
  let I := (⊥ : Ideal T).colon (Ideal.span {z})
  have hI : I ≠ ⊤ := by
    intro h
    have hh := Ideal.mem_colon_span_singleton.mp ((Ideal.eq_top_iff_one I).mp h)
    rw [one_mul] at hh
    exact hn hh
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top c hI)
  have hle' : RingHom.ker f.toRingHom ≤ m := by
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    let t : K := ⟨x, hK ▸ hy⟩
    apply hm.isPrime.mem_of_pow_mem p
    apply hle
    rw [Ideal.mem_comap, map_pow]
    apply Ideal.mem_colon_span_singleton.mpr
    have hpow : c (q x) ^ p = a * (divisions D (c (q x)) (b t) 1).1 :=
      (divisions_spec D _ _ (hb t) 0).2
    rw [hpow, mul_comm a, mul_assoc, hz, mul_zero]
    exact Ideal.zero_mem _
  let e := RingEquiv.quotientBot R
  let := ((algebraMap R C).comp e.toRingHom).toAlgebra
  let : IsScalarTower R (R ⧸ (⊥ : Ideal R)) C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Smooth (R ⧸ (⊥ : Ideal R)) C := (RingHom.Smooth.of_bijective e.bijective).comp
    (RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨g, hg, d, t, hflat, ht⟩ :=
    Crystalline.exists_localizationAway_flat_mvPolynomial_of_smooth ⊥ f hf m hle'
  rw [Ideal.map_bot, bot_sup_eq] at ht
  have hreg := regular_from_local_coordinates D π hp q hq K _ hK c hc b ha hu hk hb hmul hJ hδ hgen
    g t ht hflat
  let l := algebraMap T (Localization.Away (c g))
  have h := congrArg l hz
  rw [map_mul, ha, map_zero] at h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c g)) _ z).mp
    (hreg.left.mul_left_eq_zero_iff.mp h)
  exact hg (hm.isPrime.mem_of_pow_mem n (hle (by
    rw [Ideal.mem_comap, map_pow]
    exact Ideal.mem_colon_span_singleton.mpr hn)))

end
end Masullo.ADIII.AdamsFibre
