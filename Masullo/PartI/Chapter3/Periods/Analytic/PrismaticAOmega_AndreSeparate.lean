module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Simultaneous separation in a finite étale algebra

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for the integral
splitting construction of Direct §3. The splitting formula for the discriminant
is an input. The separation argument itself only needs a faithfully flat
splitting and a spanning family.
-/

public section

open TensorProduct

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Separate

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Pad a finite étale algebra by an
étale complement to positive constant rank. Taking a strict upper bound works
also on components where the original algebra vanishes. -/
theorem exists_positive_padding (R B : Type) [CommRing R] [CommRing B]
    [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (_ : Module.Finite R E)
      (_ : Algebra.Etale R E) (_ : Module.Finite R (B × E))
      (_ : Module.Projective R (B × E)) (_ : Algebra.Etale R (B × E))
      (r : ℕ), 0 < r ∧ Module.rankAtStalk (R := R) (B × E) = r := by
  have : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  obtain ⟨n, hn⟩ := (Module.isLocallyConstant_rankAtStalk (R := R) (M := B)).range_finite.bddAbove
  obtain ⟨e, he, hr⟩ := Module.exists_rankAtStalk_prod_pi_quotient_eq (R := R) B
    (n := n + 1) fun p => Nat.le_succ_of_le (hn ⟨p, rfl⟩)
  let E := Π j, R ⧸ Ideal.span {1 - e j}
  have (j : Fin (n + 1)) : Algebra.Etale R (R ⧸ Ideal.span {1 - e j}) :=
    TauCeti.Algebra.Etale.quotient_span_singleton (he j).one_sub
  have : Module.FinitePresentation R (B × E) := .of_finite_of_finitePresentation R (B × E)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Flat.projective_of_finitePresentation, inferInstance, n + 1, Nat.succ_pos n, hr⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. To find integral power roots
modulo a scalar, it suffices to treat positive constant rank. Extend the
input by zero and project both the root and its integral error term. -/
theorem integral_pow_mod_of_positive_rank {A : Type} (R : Type) {B : Type}
    [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra R B]
    [Algebra A B] [IsScalarTower A R B] [Module.Finite R B] [Algebra.Etale R B]
    (n : ℕ) (a : A)
    (h : ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower A R S]
      [Module.Finite R S] [Module.Projective R S] [Algebra.Etale R S] (r : ℕ),
      0 < r → Module.rankAtStalk (R := R) S = r → ∀ t : S, IsIntegral A t →
      ∃ u v : S, IsIntegral A u ∧ IsIntegral A v ∧ u ^ n - t = a • v)
    {x : B} (hx : IsIntegral A x) :
    ∃ u v : B, IsIntegral A u ∧ IsIntegral A v ∧ u ^ n - x = a • v := by
  obtain ⟨E, _, _, _, _, _, _, _, r, hr, hrank⟩ := exists_positive_padding R B
  let : Algebra A E := ((algebraMap R E).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨u, v, hu, hv, he⟩ :=
    h (B × E) r hr hrank (x, 0) (IsIntegral.pair hx isIntegral_zero)
  exact ⟨u.1, v.1, (IsIntegral.pair_iff.mp hu).1, (IsIntegral.pair_iff.mp hv).1,
    by simpa only [map_sub, map_pow, map_smul, AlgHom.fst_apply] using
      congrArg (AlgHom.fst A B E) he⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Over the localization away from
`p`, clear powers of `p` in monic equations for module generators, then include
zero and the specified integral element. -/
theorem exists_integral_spanning_family {A : Type} (R : Type) {B : Type}
    [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra R B]
    [Algebra A B] [IsScalarTower A R B] [Module.Finite R B]
    (p : A) [IsLocalization.Away p R] {x : B} (hx : IsIntegral A x) :
    ∃ (m : ℕ) (b : Fin m → B), (∀ k, IsIntegral A (b k)) ∧
      Submodule.span R (Set.range b) = ⊤ ∧ (∃ k, b k = 0) ∧ ∃ k, b k = x := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := B)
  choose d hd using fun i => IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers p) (v i) (Algebra.IsIntegral.isIntegral (R := R) (v i))
  let w : Fin n → B := fun i => d i • v i
  let b : Fin (n + 2) → B := Fin.cons 0 (Fin.cons x w)
  have hb : Set.range b = insert 0 (insert x (Set.range w)) := by
    simp only [b, Fin.range_cons]
  refine ⟨_, b, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk : b k ∈ Set.range b := Set.mem_range_self k
    rw [hb] at hk
    rcases hk with h | h | ⟨i, h⟩
    · rw [h]
      exact isIntegral_zero
    · rw [h]
      exact hx
    · rw [← h]
      exact hd i
  · rw [eq_top_iff, ← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units R (d i))).mp
    rw [algebraMap_smul, hb]
    exact Submodule.subset_span (Or.inr (Or.inr ⟨i, rfl⟩))
  · exact (show (0 : B) ∈ Set.range b by rw [hb]; exact Or.inl rfl)
  · exact (show x ∈ Set.range b by rw [hb]; exact Or.inr (Or.inl rfl))

section Combination

variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}

/-- The positive exponents leave the constant coefficient free for translation. -/
@[expose] def y (b : Fin m → B) (c : ℕ) : B :=
  ∑ k, (c : B) ^ (k.val + 1) * b k

/-- The separating combinations stay integral over the original base. -/
theorem isIntegral_y [Algebra A B] {b : Fin m → B} (hb : ∀ k, IsIntegral A (b k))
    (c : ℕ) : IsIntegral A (y b c) := by
  exact IsIntegral.sum _ fun k _ =>
    ((isIntegral_natCast (R := A) c).pow (k.val + 1)).mul (hb k)

end Combination

section Avoidance

open Polynomial

variable {K B : Type} [CommRing K] [IsDomain K] [CommRing B] {m r : ℕ}

private noncomputable def line (b : Fin m → B) (f : B →+* K) (k : Fin m) : K[X] :=
  (∑ l, C (f (b l)) * X ^ (l.val + 1)) + C (f (b k))

private theorem line_coeff (b : Fin m → B) (f : B →+* K) (k l : Fin m) :
    (line b f k).coeff (l.val + 1) = f (b l) := by
  rw [line, coeff_add, finsetSum_coeff, coeff_C, ite_eq_right (Nat.succ_ne_zero _), add_zero]
  rw [Finset.sum_eq_single l]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro t _ ht
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => ht (Fin.ext (Nat.succ.inj h.symm)))]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem eval_line (b : Fin m → B) (f : B →+* K) (k : Fin m) (c : ℕ) :
    (line b f k).eval (c : K) = f (y b c + b k) := by
  simp only [line, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, y,
    map_add, map_sum, map_mul, map_pow, map_natCast, mul_comm]

private theorem exists_eval_nat_ne_zero [CharZero K] {P : K[X]} (hP : P ≠ 0) :
    ∃ c : ℕ, P.eval (c : K) ≠ 0 := by
  by_contra! h
  apply hP
  apply P.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨c, rfl⟩
  exact (h c).trans eval_zero.symm

/-- A single product encodes the excluded values for all pairs and all translates. -/
private theorem simultaneous_avoidance [CharZero K] (b : Fin m → B) (f : Fin r → B →+* K)
    (hsep : ∀ i j, i ≠ j → ∃ l, f i (b l) ≠ f j (b l)) :
    ∃ c : ℕ, (∏ k, ∏ i, ∏ j ∈ Finset.univ.erase i,
      (f i (y b c + b k) - f j (y b c + b k))) ≠ 0 := by
  let P : K[X] := ∏ k, ∏ i, ∏ j ∈ Finset.univ.erase i, (line b (f i) k - line b (f j) k)
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    obtain ⟨l, hl⟩ := hsep i j (Finset.mem_erase.mp hj).1.symm
    apply sub_ne_zero.mpr
    intro h
    apply hl
    rw [← line_coeff b (f i) k l, ← line_coeff b (f j) k l, h]
  obtain ⟨c, hc⟩ := exists_eval_nat_ne_zero hP
  exact ⟨c, by simpa only [P, eval_prod, eval_sub, eval_line] using hc⟩

end Avoidance

section Fibres

variable {R W B K : Type} [CommRing R] [CommRing W] [CommRing B] [CommRing K]
  [Algebra R W] [Algebra R B] {r m : ℕ}

/-- Agreement on the generators extends by linearity to the entire split
algebra, contradicting the value on a coordinate vector. -/
private theorem separate_coordinates [Nontrivial K]
    (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (q : W →+* K)
    {b : Fin m → B} (hb : Submodule.span R (Set.range b) = ⊤)
    (i j : Fin r) (hij : i ≠ j) :
    ∃ l, q (e (1 ⊗ₜ[R] b l) i) ≠ q (e (1 ⊗ₜ[R] b l) j) := by
  by_contra! h
  have hs := congrArg (Submodule.baseChange W) hb
  rw [Submodule.baseChange_span, Submodule.baseChange_top] at hs
  have hall (t : W ⊗[R] B) : q (e t i) = q (e t j) := by
    have ht := hs.symm ▸ (Submodule.mem_top (R := W) (x := t))
    induction ht using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hx
      exact h l
    | zero => rw [map_zero, Pi.zero_apply, Pi.zero_apply]
    | add _ _ _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | smul _ _ _ hx => simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hx]
  have hv := hall (e.symm (fun l => if i = l then 1 else 0))
  rw [e.apply_symm_apply, ite_eq_left rfl, ite_eq_right hij, map_one, map_zero] at hv
  exact one_ne_zero hv

private theorem avoid_in_fibre [IsDomain K] (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (q : W →+* K)
    {b : Fin m → B} (hb : Submodule.span R (Set.range b) = ⊤)
    (δ : B → R) (hδ : ∀ z, algebraMap R W (δ z) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] z) i - e (1 ⊗ₜ[R] z) j)) :
    ∃ c : ℕ, q (algebraMap R W (∏ k, δ (y b c + b k))) ≠ 0 := by
  have : CharZero K := charZero_of_inj_zero fun n hn => by
    by_contra h
    have hu := (hunit n (Nat.pos_of_ne_zero h)).map (q.comp (algebraMap R W))
    rw [map_natCast, hn] at hu
    exact hu.ne_zero rfl
  let f (i : Fin r) : B →+* K :=
    ((q.comp (Pi.evalRingHom (fun _ : Fin r => W) i)).comp e.toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[R] W ⊗[R] B).toRingHom
  obtain ⟨c, hc⟩ := simultaneous_avoidance b f (separate_coordinates e q hb)
  refine ⟨c, ?_⟩
  simp only [map_prod, hδ, map_sub]
  exact hc

end Fibres

section Descent

variable {R W : Type} [CommRing R] [CommRing W] [Algebra R W] [Module.FaithfullyFlat R W]

private theorem finite_span_top (f : ℕ → R) (h : Ideal.span (Set.range f) = ⊤) :
    ∃ s : Finset ℕ, Ideal.span (f '' (s : Set ℕ)) = ⊤ := by
  classical
  obtain ⟨t, ht, htspan⟩ := (Ideal.span_eq_top_iff_finite _).mp h
  rw [← Set.image_univ] at ht
  obtain ⟨s, _, hs, hst⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  exact ⟨hs.toFinset, by rw [hs.coe_toFinset, hst, htspan]⟩

private theorem span_top_of_fibres (f : ℕ → R)
    (h : ∀ M : Ideal W, M.IsMaximal →
      ∃ c, Ideal.Quotient.mk M (algebraMap R W (f c)) ≠ 0) :
    Ideal.span (Set.range f) = ⊤ := by
  have hmap : (Ideal.span (Set.range f)).map (algebraMap R W) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨c, hc⟩ := h M hM
    apply hc
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self c))))
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := W) (Ideal.span (Set.range f)),
    hmap, Ideal.comap_top]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For a faithfully flat splitting
with the indicated discriminant formula, finitely many natural parameters
suffice to separate all translates simultaneously on a principal open cover.
If the family contains zero, these translates include `y b c` itself. -/
theorem exists_finset_span_discriminants {B : Type} [CommRing B] [Algebra R B]
    {m r : ℕ} (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    {b : Fin m → B} (hb : Submodule.span R (Set.range b) = ⊤)
    (δ : B → R) (hδ : ∀ z, algebraMap R W (δ z) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (e (1 ⊗ₜ[R] z) i - e (1 ⊗ₜ[R] z) j)) :
    ∃ s : Finset ℕ, Ideal.span ((fun c => ∏ k, δ (y b c + b k)) '' (s : Set ℕ)) = ⊤ := by
  refine finite_span_top _ (span_top_of_fibres (W := W) _ ?_)
  intro M hM
  exact avoid_in_fibre hunit e (Ideal.Quotient.mk M) hb δ hδ

end Descent

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Separate
