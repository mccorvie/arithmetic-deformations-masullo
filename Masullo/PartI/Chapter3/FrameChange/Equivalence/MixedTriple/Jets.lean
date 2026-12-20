module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Nilpotent
import TauCeti.RingTheory.AdicCompletion.Finite
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FiniteStability
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope

/-! ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
The target lattice is the actual polynomial quotient Jₛ[h]/hᵐ,
where Jₛ is the quotient of the completed triple by I^(s+1).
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

private theorem complete_finite (p : ℕ) (A B : Type) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsAdicComplete (pI(p, A)) A] [Algebra A B] [Module.Finite A B] :
    IsAdicComplete (pI(p, B)) B := by
  have h : IsAdicComplete ((pI(p, A)).map (algebraMap A B)) B :=
    (IsAdicComplete.map_algebraMap_iff (pI(p, A)) B).mpr
    (IsAdicComplete.of_finite (pI(p, A)) B)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem triple_noetherian (F : ZFrame d R) (p : ℕ) :
    IsNoetherianRing P₃(p, R) := by
  have h : Algebra.FiniteType ℤ R := by
    let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
    exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ
      (MvPolynomial (Fin d) ℤ)) inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : IsNoetherianRing (R ⊗[ℤ] R) := Algebra.FiniteType.isNoetherianRing R _
  have : IsNoetherianRing ((R ⊗[ℤ] R) ⊗[ℤ] R) :=
    Algebra.FiniteType.isNoetherianRing (R ⊗[ℤ] R) _
  exact (completion_noetherian _ (pI(p, (R ⊗[ℤ] R) ⊗[ℤ] R)) inferInstance
    (Submodule.fg_span_singleton _)).1

/-- The lattice used for simultaneous ordinary and parameter jets
is Noetherian and p-adically complete. -/
public theorem jet_lattice (F : ZFrame d R) (p s m : ℕ) :
    IsNoetherianRing Jm(p, R, s, m) ∧
      IsAdicComplete (pI(p, Jm(p, R, s, m))) Jm(p, R, s, m) := by
  have := triple_noetherian F p
  have := MixedTest.complete_p p ((R ⊗[ℤ] R) ⊗[ℤ] R)
  have := complete_finite p P₃(p, R) Js(p, R, s)
  have := (Polynomial.monic_X_pow (R := Js(p, R, s)) m).finite_quotient
  exact ⟨inferInstance, complete_finite p Js(p, R, s) _⟩

/-- The constant coefficient substitution in the jet lattice. -/
@[expose] public def jetCoeff (p : ℕ) (R : Type) [CommRing R] (s m : ℕ) :
    P₃(p, R) →+* Jm(p, R, s, m) :=
  (Ideal.Quotient.mk _).comp (Polynomial.C.comp (Ideal.Quotient.mk _))

/-- The class of the polynomial indeterminate, representing h. -/
@[expose] public def jetH (p : ℕ) (R : Type) [CommRing R] (s m : ℕ) : Jm(p, R, s, m) :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Vanishing at both precisions in the ordinary jet lattice. -/
public theorem jet_nil (p : ℕ) (R : Type) [CommRing R] (s m : ℕ) :
    I(p, R) ^ (s + 1) ≤ RingHom.ker (jetCoeff p R s m) ∧ jetH p R s m ^ m = 0 := by
  constructor
  · intro x hx
    rw [RingHom.mem_ker, jetCoeff, RingHom.comp_apply, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, map_zero]
  · rw [jetH, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem nil_sum {A B : Type} [CommRing A] [CommRing B] (a : A →+* B)
    {I : Ideal A} {n m : ℕ} (ha : I ^ n ≤ RingHom.ker a) {t : B} (ht : t ^ m = 0) :
    (I.map a ⊔ Ideal.span {t}) ^ (n + m) = ⊥ := by
  apply eq_bot_mono Ideal.sup_pow_add_le_pow_sup_pow
  rw [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker a).mpr ha, Ideal.span_singleton_pow,
    ht, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]

/-- Paper: Complete Lemma I.3.5.7.1, (I.3.5.7.3), p. 112. Ordinary evaluation of the
completed mixed triple at all orders s and m, with uniform control of
denominators on the entire envelope. -/
public theorem jet_exists (E : MixedTriple F G H p) (s m : ℕ) :
    let i := ιjm(p, R, s, m)
    let a := jetCoeff p R s m
    ∃ g : E.test.B →+* Cjm(p, R, s, m), g E.test.q = 1 + i (jetH p R s m) ∧
      (∀ x, g (E.left (constIncl R x)) = i (a (first p R x))) ∧
      (∀ x, g (E.middle (constIncl R x)) = i (a (second p R x))) ∧
      (∀ x, g (E.right (constIncl R x)) = i (a (third p R x))) ∧
      ∀ z, ∃ y, (p : Cjm(p, R, s, m)) ^ (2 * (s + 1 + m)) * g z = i y := by
  intro i a
  obtain ⟨hN, hc⟩ := jet_lattice F p s m
  have hp : IsUnit (p : Cjm(p, R, s, m)) := by
    rw [← map_natCast i]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hn := jet_nil p R s m
  have hJ := nil_sum a hn.1 hn.2
  refine E.evaluate_thickening hp (a.comp (first p R)) (a.comp (second p R))
    (a.comp (third p R)) hJ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) ?_ ?_
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    apply Ideal.mem_sup_left
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker, map_sub, (multiply_spec p x).1, (multiply_spec p x).2.1, sub_self]
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    apply Ideal.mem_sup_left
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker, map_sub, (multiply_spec p x).2.1, (multiply_spec p x).2.2, sub_self]


/-- Paper: Complete Lemma I.3.5.7.1, p. 112. The ordinary evaluation at both
precisions, into the localization of Jₛ[h]/hᵐ at p. -/
public def jet (E : MixedTriple F G H p) (s m : ℕ) : E.test.B →+* Cjm(p, R, s, m) :=
  (E.jet_exists s m).choose

/-- The parameter, the three coefficient maps and a common denominator. -/
public theorem jet_spec (E : MixedTriple F G H p) (s m : ℕ) :
    let i := ιjm(p, R, s, m)
    let a := jetCoeff p R s m
    let g := E.jet s m
    g E.test.q = 1 + i (jetH p R s m) ∧
      (∀ x, g (E.left (constIncl R x)) = i (a (first p R x))) ∧
      (∀ x, g (E.middle (constIncl R x)) = i (a (second p R x))) ∧
      (∀ x, g (E.right (constIncl R x)) = i (a (third p R x))) ∧
      ∀ z, ∃ y, (p : Cjm(p, R, s, m)) ^ (2 * (s + 1 + m)) * g z = i y :=
  (E.jet_exists s m).choose_spec

private theorem nil_image {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {m : ℕ} {t : A} (ht : t ^ m = 0) : (1 + f t - 1) ^ m = 0 := by
  rw [add_sub_cancel_left, ← map_pow, ht, map_zero]

private theorem nil_sub {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (g : C →+* B) (f : A →+* B) {m : ℕ} {t : A} {q : C}
    (hq : g q = 1 + f t) (ht : t ^ m = 0) : g (q - 1) ^ m = 0 := by
  rw [map_sub, map_one, hq]
  exact nil_image f ht

/-- Paper: Complete Lemma I.3.5.7.1, (I.3.5.7.3), p. 112. The explicit continuity estimate at
both orders. -/
public theorem jet_continuous (E : MixedTriple F G H p) (s m n : ℕ) {x : E.test.B}
    (hx : x ∈ Ideal.span {(p : E.test.B), E.test.q - 1} ^ (n + 2 * (s + 1 + m) + m)) :
    ∃ y, E.jet s m x = ιjm(p, R, s, m) ((p : Jm(p, R, s, m)) ^ n * y) := by
  obtain ⟨_, hc⟩ := jet_lattice F p s m
  have hn := nil_sub (E.jet s m) _ (E.jet_spec s m).1 (jet_nil p R s m).2
  exact MixedJets.continuous_mixed_of_bound _ hn (E.jet_spec s m).2.2.2.2 n x hx

/-- Paper: Complete Lemma I.3.5.7.1, (I.3.5.7.3), p. 112. Uniqueness under any uniform
denominator bound. -/
public theorem jet_unique (E : MixedTriple F G H p) (s m : ℕ) (g : E.test.B →+* Cjm(p, R, s, m))
    (hq : g E.test.q = 1 + ιjm(p, R, s, m) (jetH p R s m))
    (ha : ∀ x, g (E.left (constIncl R x)) = ιjm(p, R, s, m) (jetCoeff p R s m (first p R x)))
    (hb : ∀ x, g (E.middle (constIncl R x)) = ιjm(p, R, s, m) (jetCoeff p R s m (second p R x)))
    (hc : ∀ x, g (E.right (constIncl R x)) = ιjm(p, R, s, m) (jetCoeff p R s m (third p R x)))
    {N : ℕ} (hn : ∀ z, ∃ y, (p : Cjm(p, R, s, m)) ^ N * g z = ιjm(p, R, s, m) y) :
    g = E.jet s m := by
  obtain ⟨hN, hC⟩ := jet_lattice F p s m
  have hp : IsUnit (p : Cjm(p, R, s, m)) := by
    rw [← map_natCast ιjm(p, R, s, m)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨hq', ha', hb', hc', hn'⟩ := E.jet_spec s m
  refine E.bounded_ext hp (hq.trans hq'.symm) ⟨m, ?_⟩ (fun x => (ha x).trans (ha' x).symm)
    (fun x => (hb x).trans (hb' x).symm) (fun x => (hc x).trans (hc' x).symm) hn hn'
  rw [hq]
  exact nil_image _ (jet_nil p R s m).2

end Masullo.ADII.Scholze.MixedTriple
