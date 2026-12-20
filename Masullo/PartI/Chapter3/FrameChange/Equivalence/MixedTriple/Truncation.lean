module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Jets
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Legs
import TauCeti.RingTheory.AdicCompletion.Algebra
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Ambient

/-! ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
Compatibility with both truncations and with the order zero overlap.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open TauCeti
open scoped TensorProduct

-- Use the tensor algebra's ℤ-module on the inner tensor product.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule
attribute [local instance 2100] Semiring.toModule

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

local notation "I(" p "," R ")" => RingHom.ker (multiply p R)
local notation "Js(" p "," R "," s ")" => P₃(p, R) ⧸ (I(p, R) ^ ((s : ℕ) + 1))
local notation "cut(" A "," m ")" =>
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (m : ℕ)}
local notation "Jm(" p "," R "," s "," m ")" => cut(Js(p, R, s), m)
local notation "Cjm(" p "," R "," s "," m ")" =>
  Localization.Away (p : Jm(p, R, s, m))
local notation "ιjm(" p "," R "," s "," m ")" =>
  algebraMap Jm(p, R, s, m) Cjm(p, R, s, m)

section Factor

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]

private theorem factor {A : Type} [CommRing A] {I : Ideal A} (m : ℕ) (a : A →+* L)
    (ha : I ≤ RingHom.ker a) (t : L) (ht : t ^ m = 0) :
    ∃ v : cut((A ⧸ I), m) →+* L,
      (v.comp (Ideal.Quotient.mk _)).comp (Polynomial.C.comp (Ideal.Quotient.mk I)) = a ∧
      v (Ideal.Quotient.mk _ Polynomial.X) = t := by
  let b := Ideal.Quotient.lift I a (fun x hx => RingHom.mem_ker.mp (ha hx))
  let f := Polynomial.eval₂RingHom b t
  have hf : Ideal.span {(Polynomial.X : Polynomial (A ⧸ I)) ^ m} ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    exact (congrArg (· ^ m) (Polynomial.eval₂_X b t)).trans ht
  let v := Ideal.Quotient.lift _ f (fun x hx => RingHom.mem_ker.mp (hf hx))
  refine ⟨v, RingHom.ext fun x => ?_, ?_⟩
  · exact Polynomial.eval₂_C (a := Ideal.Quotient.mk I x) b t
  · exact Polynomial.eval₂_X _ _

private theorem rational_factor {A : Type} [CommRing A] (hp : IsUnit (p : C)) (v : A →+* L) :
    ∃ u : Localization.Away (p : A) →+* C,
      u.comp (algebraMap A _) = (algebraMap L C).comp v := by
  let b := (algebraMap L C).comp v
  have hb : IsUnit (b (p : A)) := by rw [map_natCast]; exact hp
  let u : Localization.Away (p : A) →+* C := IsLocalization.Away.lift (p : A) hb
  exact ⟨u, RingHom.ext fun x => IsLocalization.Away.lift_eq («S» := Localization.Away (p : A))
    (p : A) hb x⟩

private theorem map_parameter {A B : Type} [CommRing A] [CommRing B] (u : A →+* B)
    {x : A} {y : B} (h : u x = y) : u (1 + x) = 1 + y := by
  rw [map_add, map_one, h]

private theorem map_bound {A B : Type} [CommRing A] [CommRing B] (u : A →+* B)
    {x y : A} {p n : ℕ} (h : (p : A) ^ n * x = y) : (p : B) ^ n * u x = u y := by
  rw [← h, map_mul, map_pow, map_natCast]

/-- Specialization of jets by any coefficient and parameter assignment
at the stated orders. The map after inverting p carries a uniform bound. -/
public theorem jet_specialize (E : MixedTriple F G H p) (s m : ℕ)
    (hp : IsUnit (p : C)) (a : P₃(p, R) →+* L) (ha : I(p, R) ^ (s + 1) ≤ RingHom.ker a)
    (t : L) (ht : t ^ m = 0) :
    let i := algebraMap L C
    ∃ (v : Jm(p, R, s, m) →+* L) (u : Cjm(p, R, s, m) →+* C),
      v.comp (jetCoeff p R s m) = a ∧ v (jetH p R s m) = t ∧
      u.comp ιjm(p, R, s, m) = i.comp v ∧
      let g := u.comp (E.jet s m)
      g E.test.q = 1 + i t ∧
      (∀ x, g (E.left (constIncl R x)) = i (a (first p R x))) ∧
      (∀ x, g (E.middle (constIncl R x)) = i (a (second p R x))) ∧
      (∀ x, g (E.right (constIncl R x)) = i (a (third p R x))) ∧
      ∀ z, ∃ y, (p : C) ^ (2 * (s + 1 + m)) * g z = i y := by
  intro i
  obtain ⟨v, hv, ht'⟩ := factor m a ha t ht
  obtain ⟨u, hu⟩ := rational_factor (L := L) hp v
  have he : v.comp (jetCoeff p R s m) = a := hv
  have hh : v (jetH p R s m) = t := ht'
  have hi (x) : u (ιjm(p, R, s, m) x) = i (v x) := RingHom.congr_fun hu x
  have hk (x) : u (ιjm(p, R, s, m) (jetCoeff p R s m x)) = i (a x) :=
    (hi _).trans (congrArg i (RingHom.congr_fun he _))
  obtain ⟨hq, hl, hb, hr, hn⟩ := E.jet_spec s m
  refine ⟨v, u, he, hh, hu, ?_⟩
  intro g
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · exact (congrArg u hq).trans (map_parameter u ((hi _).trans (congrArg i hh)))
  · rw [RingHom.comp_apply, hl, hk]
  · rw [RingHom.comp_apply, hb, hk]
  · rw [RingHom.comp_apply, hr, hk]
  · obtain ⟨y, hy⟩ := hn z
    exact ⟨v y, (map_bound u hy).trans (hi _)⟩

end Factor

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Simultaneous truncation in s and m
comes from the ordinary truncation of the lattices. -/
public theorem jet_truncate (E : MixedTriple F G H p) {s t m n : ℕ} (hs : s ≤ t) (hm : m ≤ n) :
    ∃ (v : Jm(p, R, t, n) →+* Jm(p, R, s, m)) (u : Cjm(p, R, t, n) →+* Cjm(p, R, s, m)),
      v.comp (jetCoeff p R t n) = jetCoeff p R s m ∧ v (jetH p R t n) = jetH p R s m ∧
      u.comp ιjm(p, R, t, n) = (ιjm(p, R, s, m)).comp v ∧ u.comp (E.jet t n) = E.jet s m := by
  have hp : IsUnit (p : Cjm(p, R, s, m)) := by
    rw [← map_natCast ιjm(p, R, s, m)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨hI, hh⟩ := jet_nil p R s m
  obtain ⟨v, u, ha, ht, hu, hq, hl, hb, hr, h⟩ :=
    E.jet_specialize t n hp (jetCoeff p R s m)
      ((Ideal.pow_le_pow_right (Nat.succ_le_succ hs)).trans hI) _ (pow_eq_zero_of_le hm hh)
  exact ⟨v, u, ha, ht, hu, E.jet_unique s m _ hq hl hb hr h⟩

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)


private theorem diag_coeff (p m : ℕ) (R : Type) [CommRing R] :
    ∃ a : P₃(p, R) →+* L(R, m, p), I(p, R) ≤ RingHom.ker a ∧
      ∀ x : R, a (first p R x) = π(R, m, p) (constIncl R x) ∧
        a (second p R x) = π(R, m, p) (constIncl R x) ∧
        a (third p R x) = π(R, m, p) (constIncl R x) := by
  have := MixedTest.complete_p p Am(R, m)
  let u := (π(R, m, p)).comp (constIncl R)
  have h : (pI(p, R)).map u ≤ pI(p, L(R, m, p)) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let b := AdicCompletion.liftOfComplete u h
  refine ⟨b.comp (multiply p R), fun x hx => ?_, fun x => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · obtain ⟨h₁, h₂, h₃⟩ := multiply_spec p x
    have he := AdicCompletion.liftOfComplete_algebraMap u h x
    exact ⟨(congrArg b h₁).trans he, (congrArg b h₂).trans he, (congrArg b h₃).trans he⟩

/-- Paper: Complete Lemma I.3.5.7.1, (I.3.5.7.3), p. 112. Every neighbourhood evaluation
specializes to the diagonal used for the arithmetic overlap, by ordinary
multiplication of coefficients and the canonical image of h. -/
public theorem jet_diagonal (E : MixedTriple F G H p) (s m : ℕ) :
    let π := π(R, m, p)
    ∃ (v : Jm(p, R, s, m) →+* L(R, m, p)) (u : Cjm(p, R, s, m) →+* C(R, m, p)),
      (I(p, R) ≤ RingHom.ker (v.comp (jetCoeff p R s m))) ∧
      (∀ x, v (jetCoeff p R s m (third p R x)) = π (constIncl R x)) ∧
      v (jetH p R s m) = π (algebraMap S Ah(R) h) ∧
      u.comp ιjm(p, R, s, m) = (ι(R, m, p)).comp v ∧ u.comp (E.jet s m) = E.diagonal m := by
  intro π
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast ι(R, m, p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨a, ha, he⟩ := diag_coeff p m R
  let t := algebraMap S Ah(R) h
  have hn : π t ^ m = 0 := MixedJets.lattice_nilpotent R p m
  obtain ⟨v, u, hv, ht, hu, hq, hl, hb, hr, hN⟩ :=
    E.jet_specialize s m hp a ((Ideal.pow_le_self (Nat.succ_ne_zero s)).trans ha) (π t) hn
  let g := u.comp (E.jet s m)
  have hq' : g E.test.q - 1 = r(R, m, p) t := by rw [hq, add_sub_cancel_left]; rfl
  have hh (b : Ah(R) →+* E.test.B) (h : b (algebraMap S Ah(R) Polynomial.X) = E.test.q)
      (hc : ∀ x, g (b (constIncl R x)) = r(R, m, p) (constIncl R x)) :
      g.comp b = r(R, m, p) := by
    refine MixedJets.endpoint_ext (m := m) ?_ ?_ hc
    · rw [RingHom.comp_apply, ← map_pow, hn, map_zero]
    · change g (b (algebraMap S Ah(R) (Polynomial.X - 1))) = r(R, m, p) t
      rw [map_sub, map_one, map_sub, map_one, h, map_sub, map_one, hq']
  refine ⟨v, u, hv.symm ▸ ha, fun x =>
    (RingHom.congr_fun hv _).trans (he x).2.2, ht, hu, E.diagonal_unique m g
    (hh _ E.ab.first ?_) (hh _ E.ab.second ?_) (hh _ E.bc.second ?_) hN⟩
  · intro x
    rw [hl, (he x).1]
    rfl
  · intro x
    rw [hb, (he x).2.1]
    rfl
  · intro x
    rw [hr, (he x).2.2]
    rfl

end Masullo.ADII.Scholze.MixedTriple
