module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_General
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.RingHom.Etale

/-!
# The Artin–Schreier untilt of an integral element

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `(S, S⁺)` be a perfectoid
Tate pair and let `a` lie in the integral tilt `S♭⁺`. Then no denominators occur. The integral
closure of `S♭⁺` in `S♭[X]/(X ^ p - X - a)` is free on the powers of the root, and the ring of
integral elements `T⁺` of the untilt is finite étale over `S⁺`, with basis the powers of the sharp
of the root. This is an honest finite étale extension and not only an almost one.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid WittVector
open scoped nonZeroDivisors

section Lift

open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {d : A} {Z : B}

/-- Paper: Sch1 Theorem 9.3. If the powers of `Z` are a basis modulo `d`, and `Z` solves an
Artin–Schreier equation modulo `d`, then `B` is finite étale over `A` on the powers of `Z`. -/
theorem exists_basis_etale_integral {p : ℕ} [hp : Fact p.Prime] [Nontrivial A]
    [IsAdicComplete (Ideal.span {d}) A] [IsAdicComplete (Ideal.span {algebraMap A B d}) B]
    (hd : algebraMap A B d ∈ B⁰) (hdp : d ∣ (p : A))
    (hs : ∀ b : B, ∃ (m : Fin p → A) (b' : B), b = combination Z m + algebraMap A B d * b')
    (hi : ∀ m : Fin p → A, algebraMap A B d ∣ combination Z m → ∀ i, d ∣ m i)
    (β : A) (hZ : algebraMap A B d ∣ Z ^ p - Z - algebraMap A B β) :
    (∃ e : Module.Basis (Fin p) A B, ∀ i, e i = Z ^ (i : ℕ)) ∧ Algebra.Etale A B := by
  have hs' (b : B) : ∃ m : Fin p → A, b = combination Z m := by
    simpa only [map_one, one_mul] using exists_combination (d := d) (c := 1) (Z := Z) (n := p)
      (by simpa only [map_one, one_mul] using hs) b
  have hi' (m : Fin p → A) (hm : combination Z m = 0) : m = 0 :=
    combination_eq_zero (c := 1) hd (by simpa only [one_mul] using hi) hm
  have hcomb (m : Fin p → A) : ∑ i, m i • Z ^ (i : ℕ) = combination Z m :=
    Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  let e : Module.Basis (Fin p) A B := .mk (v := fun i : Fin p => Z ^ (i : ℕ))
    (Fintype.linearIndependent_iff.mpr fun g hg => congrFun (hi' g ((hcomb g).symm.trans hg)))
    fun b _ => by
      obtain ⟨m, rfl⟩ := hs' b
      rw [← hcomb]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have he (i : Fin p) : e i = Z ^ (i : ℕ) := Module.Basis.mk_apply ..
  refine ⟨⟨e, he⟩, ?_⟩
  obtain ⟨w, hw⟩ := hZ
  obtain ⟨m, rfl⟩ := hs' w
  obtain ⟨v, hv⟩ := hdp
  let Q : A[X] := ∑ i : Fin p, C (m i) * X ^ (i : ℕ)
  let R : A[X] := X + C β + C d * Q
  have hQd : Q.degree < p := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr
      fun i _ => (degree_C_mul_X_pow_le _ _).trans_lt ?_)
    exact Nat.cast_lt.mpr i.isLt
  have hRd : R.degree < p := by
    refine (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · exact degree_X_le.trans_lt (by exact_mod_cast hp.out.one_lt)
    · exact degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    · exact (degree_mul_le _ _).trans_lt (by
        refine (add_le_add_left degree_C_le _).trans_lt ?_
        rwa [zero_add])
  have hQZ : aeval Z Q = combination Z m := by
    simp only [Q, map_sum, map_mul, aeval_C, map_pow, aeval_X, combination]
  have hdeg : (X ^ p - R).natDegree = p := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  refine etale_of_basis e he (X ^ p - R) (monic_X_pow_sub hRd) hdeg ?_ ?_
  · simp only [R, map_sub, map_add, map_mul, aeval_C, aeval_X, hQZ, aeval_X_pow]
    linear_combination hw
  · let r : B := algebraMap A B v * Z ^ (p - 1) - aeval Z (derivative Q)
    have hder : aeval Z (derivative (X ^ p - R)) = -(algebraMap A B d * (-r) + 1) := by
      have h1 : derivative (X ^ p - R) =
          C (p : A) * X ^ (p - 1) - (1 + C d * derivative Q) := by
        change derivative (X ^ p - (X + C β + C d * Q)) = _
        rw [derivative_sub, derivative_add, derivative_add, derivative_X_pow, derivative_C_mul,
          derivative_X, derivative_C, add_zero]
      rw [h1, map_sub, map_add, map_mul, map_mul, aeval_X_pow, aeval_C, aeval_C, map_one, hv,
        map_mul]
      ring
    rw [hder]
    exact (Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson (Ideal.span {algebraMap A B d})
      (Ideal.mem_span_singleton_self _)) (-r)).neg

end Lift

section Plus

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] (P : Pair R) (a : R)

/-- An element of `R` which becomes integral in a nonzero free algebra lies in `R⁺`. -/
theorem mem_plus_of_algebraMap_mem [Nontrivial R] {x : R}
    (hx : algebraMap R (Cover p a) x ∈ (P.finiteAlgebra (Cover p a)).plus) : x ∈ P.plus := by
  let f := algebraMap R (Cover p a)
  let s : P.plus →+* P.plus.map f := f.restrict P.plus _ fun y hy => Subring.mem_map.mpr ⟨y, hy, rfl⟩
  have hs : Function.Surjective s := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let _ : Algebra P.plus (P.plus.map f) := s.toAlgebra
  have _ : IsScalarTower P.plus (P.plus.map f) (Cover p a) := .of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsIntegral P.plus (P.plus.map f) := .of_surjective
    (IsScalarTower.toAlgHom P.plus P.plus (P.plus.map f)) hs
  have h1 : IsIntegral P.plus (algebraMap R (Cover p a) x) :=
    isIntegral_trans _ ((Pair.mem_finiteAlgebra_plus ..).mp hx)
  have h2 : IsIntegral P.plus x :=
    isIntegral_algebraMap_iff.mp h1
  have := P.isRingOfIntegralElements.isIntegrallyClosedIn
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h2
  exact hy ▸ y.property

/-- Every `R`-algebra endomorphism of the cover preserves the integral elements. -/
theorem algHom_mem_plus (f : Cover p a →ₐ[R] Cover p a) {t : Cover p a}
    (ht : t ∈ (P.finiteAlgebra (Cover p a)).plus) :
    f t ∈ (P.finiteAlgebra (Cover p a)).plus := by
  have h := (Pair.finiteAlgebra.lift (Pair.finiteAlgebra.algebraHom P (Cover p a))
    (Pair.finiteAlgebra.algebraHom_toRingHom ..) f).map_mem_plus t ht
  rwa [Pair.finiteAlgebra.lift_toRingHom] at h

variable [CharP R p]

/-- The root of an integral Artin–Schreier equation is integral. -/
theorem root_mem_plus (ha : a ∈ P.plus) :
    Cover.root p a ∈ (P.finiteAlgebra (Cover p a)).plus := by
  have h := scaled_mem_plus (P := P) (δ := 1) (Cover.root_equation p a)
    (by rwa [OneMemClass.coe_one, one_mul])
  rwa [OneMemClass.coe_one, map_one, one_mul] at h

variable [Nontrivial R]

/-- The top coefficient of an integral element of the cover is integral: apply the `n`-th finite
difference for the translations of the root, and divide by `n!`. -/
private theorem top_mem (n : ℕ) (hn : n < p) (r : Fin p → R) (hr : ∀ i : Fin p, n < i → r i = 0)
    (ht : ∑ i, algebraMap R (Cover p a) (r i) * Cover.root p a ^ (i : ℕ) ∈
      (P.finiteAlgebra (Cover p a)).plus) (i : Fin p) (hi : (i : ℕ) = n) : r i ∈ P.plus := by
  let D := Cover p a
  let Q := P.finiteAlgebra D
  let y : D := Cover.root p a
  let g : D → D := fun x => ∑ i, algebraMap R D (r i) * x ^ (i : ℕ)
  have hval (k : ℕ) : g (y + k • 1) ∈ Q.plus := by
    have hk : (y + (k : D)) ^ p - (y + (k : D)) = algebraMap R D a := by
      have h1 : (k : D) ^ p = k := by
        have h := congrArg (ZMod.castHom (dvd_refl p) D) (ZMod.pow_card (k : ZMod p))
        rwa [map_pow, map_natCast] at h
      rw [add_pow_char, h1, add_sub_add_right_eq_sub, Cover.root_equation]
    have h := algHom_mem_plus P a (Cover.lift p a (y + (k : D)) hk) ht
    rw [map_sum] at h
    refine (congrArg (· ∈ Q.plus) (Finset.sum_congr rfl fun i _ => ?_)).mp h
    rw [map_mul, map_pow, AlgHom.commutes, Cover.lift_root, nsmul_one]
  have h1 : (fwdDiff (1 : D))^[n] g y ∈ Q.plus := by
    rw [fwdDiff_iter_eq_sum_shift]
    exact Subring.sum_mem _ fun k _ => Subring.zsmul_mem _ (hval k) _
  have h2 : (fwdDiff (1 : D))^[n] g y = algebraMap R D (r i * (n.factorial : R)) := by
    have hg : g = ∑ j, algebraMap R D (r j) • fun x : D => x ^ (j : ℕ) := by
      funext x
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg, fwdDiff_iter_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [fwdDiff_iter_const_smul, Pi.smul_apply, hi, fwdDiff_iter_eq_factorial, smul_eq_mul,
        map_mul, map_natCast]
      rfl
    · intro j _ hj
      rw [fwdDiff_iter_const_smul, Pi.smul_apply]
      rcases lt_trichotomy (j : ℕ) n with h | h | h
      · rw [fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply, smul_zero]
      · exact absurd (Fin.ext (h.trans hi.symm)) hj
      · rw [hr j h, map_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h3 := mem_plus_of_algebraMap_mem P a (h2 ▸ h1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (n.factorial : R) * m = 1 := by
    have hf : ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hp.out]
      exact hn.not_ge
    refine ⟨((n.factorial : ZMod p)⁻¹).val, ?_⟩
    have h := congrArg (ZMod.castHom (dvd_refl p) R) (mul_inv_cancel₀ hf)
    rwa [← ZMod.natCast_zmod_val ((n.factorial : ZMod p)⁻¹), map_mul, map_natCast, map_natCast,
      map_one] at h
  have h4 := P.plus.mul_mem h3 (natCast_mem P.plus m)
  rwa [mul_assoc, hm, mul_one] at h4

/-- Paper: Sch1 Theorem 9.3. For integral `a` the coefficients of an integral element of
`R[X]/(X ^ p - X - a)` with respect to the powers of the root are integral. -/
theorem coefficients_mem_plus (ha : a ∈ P.plus) (r : Fin p → R)
    (ht : ∑ i, algebraMap R (Cover p a) (r i) * Cover.root p a ^ (i : ℕ) ∈
      (P.finiteAlgebra (Cover p a)).plus) (i : Fin p) : r i ∈ P.plus := by
  have key (n : ℕ) : ∀ r : Fin p → R, (∀ i : Fin p, n ≤ i → r i = 0) →
      ∑ i, algebraMap R (Cover p a) (r i) * Cover.root p a ^ (i : ℕ) ∈
        (P.finiteAlgebra (Cover p a)).plus → ∀ i, r i ∈ P.plus := by
    induction n with
    | zero => exact fun r hr _ i => (hr i (Nat.zero_le _)) ▸ P.plus.zero_mem
    | succ n ih =>
      intro r hr ht i
      by_cases hn : n < p
      · let j : Fin p := ⟨n, hn⟩
        have hj : r j ∈ P.plus := top_mem P a n hn r (fun i hi => hr i hi) ht j rfl
        let r' : Fin p → R := r - Pi.single j (r j)
        have h := ih r' (fun i hi => ?_) ?_ i
        · by_cases hij : i = j
          · exact hij ▸ hj
          · rwa [show r' = r - Pi.single j (r j) from rfl, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero] at h
        · by_cases hij : i = j
          · rw [hij, show r' = r - Pi.single j (r j) from rfl, Pi.sub_apply, Pi.single_eq_same, sub_self]
          · rw [show r' = r - Pi.single j (r j) from rfl, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]
            exact hr i (Nat.lt_of_le_of_ne hi fun h => hij (Fin.ext h.symm))
        · have h1 : ∑ i, algebraMap R (Cover p a) (r' i) * Cover.root p a ^ (i : ℕ) =
              ∑ i, algebraMap R (Cover p a) (r i) * Cover.root p a ^ (i : ℕ) -
                algebraMap R (Cover p a) (r j) * Cover.root p a ^ n := by
            simp only [r', Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single j]
            · rw [Pi.single_eq_same]
            · intro b _ hb
              rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
            · exact fun h => absurd (Finset.mem_univ j) h
          rw [h1]
          exact Subring.sub_mem _ ht (Subring.mul_mem _ (algebraMap_mem_plus P _ _ hj)
            (Subring.pow_mem _ (root_mem_plus P a ha) _))
      · exact ih r (fun i hi => absurd i.isLt (not_lt.mpr ((not_lt.mp hn).trans hi))) ht i
  exact key p r (fun i hi => absurd i.isLt (not_lt.mpr hi)) ht i

/-- Paper: Sch1 Theorem 9.3. For integral `a` every integral element of `R[X]/(X ^ p - X - a)` is
a combination of the powers of the root with integral coefficients. -/
theorem exists_coefficients_integral (ha : a ∈ P.plus) (t : (P.finiteAlgebra (Cover p a)).plus) :
    ∃ r : Fin p → P.plus, (t : Cover p a) =
      ∑ i, algebraMap R (Cover p a) (r i) * Cover.root p a ^ (i : ℕ) := by
  let e := Cover.basis p a
  have h : (t : Cover p a) =
      ∑ i, algebraMap R (Cover p a) (e.repr t i) * Cover.root p a ^ (i : ℕ) := by
    conv_lhs => rw [← e.sum_repr t]
    exact Finset.sum_congr rfl fun i _ => by rw [Cover.basis_apply, Algebra.smul_def]
  exact ⟨fun i => ⟨_, coefficients_mem_plus P a ha _ (h ▸ t.property) i⟩, h⟩

end Plus

section Untilt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [CharP R p] [PerfectRing R p] [Nontrivial R] {P : Pair R}

/-- Paper: Sch1 Theorem 9.3. For integral `a` the quotient of the Witt vectors of the integral
closure of `R⁺` in `R[X]/(X ^ p - X - a)` is finite étale over the quotient of `𝕎 R⁺`, with basis
the powers of the Teichmüller class of the root. -/
theorem quotient_basis_etale {ξ : WittVector p P.plus} (hξ : ξ.IsPrimitive) {a : R}
    (ha : a ∈ P.plus) :
    letI := (Ideal.quotientMap (Ideal.span {WittVector.map (plusMap P (Cover p a)) ξ})
      (WittVector.map (plusMap P (Cover p a))) (span_le_comap P (Cover p a) ξ)).toAlgebra
    (∃ E : Module.Basis (Fin p) (WittVector p P.plus ⧸ Ideal.span {ξ})
        (WittVector p (P.finiteAlgebra (Cover p a)).plus ⧸
          Ideal.span {WittVector.map (plusMap P (Cover p a)) ξ}),
      ∀ i, E i = Ideal.Quotient.mk _
        (teichmuller p ⟨Cover.root p a, root_mem_plus P a ha⟩) ^ (i : ℕ)) ∧
      Algebra.Etale (WittVector p P.plus ⧸ Ideal.span {ξ})
        (WittVector p (P.finiteAlgebra (Cover p a)).plus ⧸
          Ideal.span {WittVector.map (plusMap P (Cover p a)) ξ}) := by
  let D := Cover p a
  let Q := P.finiteAlgebra D
  let f : P.plus →+* Q.plus := plusMap P D
  let ξ' : WittVector p Q.plus := WittVector.map f ξ
  have hξ' : ξ'.IsPrimitive := primitive_map hξ
  let A := WittVector p P.plus ⧸ Ideal.span {ξ}
  let B := WittVector p Q.plus ⧸ Ideal.span {ξ'}
  let algAB : Algebra A B :=
    (Ideal.quotientMap (Ideal.span {ξ'}) (WittVector.map f) (span_le_comap P D ξ)).toAlgebra
  have hAB (w : WittVector p P.plus) :
      algebraMap A B (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ (WittVector.map f w) :=
    Ideal.quotientMap_mk
  obtain ⟨δ, hδ, hdvd⟩ := hξ.exists_isPseudoUniformizer_pow_dvd_coeff_zero
  have hδξ : δ ∣ ξ.coeff 0 := (dvd_pow_self δ hp.out.ne_zero).trans hdvd
  let δ' : Q.plus := f δ
  have hδ' : IsPseudoUniformizer (δ' : D) := hδ.map (continuous_algebraMap R D)
  have hδξ' : δ' ∣ ξ'.coeff 0 := by
    rw [WittVector.map_coeff]
    exact _root_.map_dvd f hδξ
  let z : Q.plus := ⟨Cover.root p a, root_mem_plus P a ha⟩
  let d : A := Ideal.Quotient.mk _ (teichmuller p δ)
  let Z : B := Ideal.Quotient.mk _ (teichmuller p z)
  have hd' : algebraMap A B d = Ideal.Quotient.mk _ (teichmuller p δ') := by
    rw [hAB, WittVector.map_teichmuller]
  have hdvdA (w : WittVector p P.plus) : d ∣ (Ideal.Quotient.mk _ w : A) ↔ δ ∣ constantCoeff w :=
    mk_dvd_iff hξ.isDistinguished hδξ w
  have hdvdB (w : WittVector p Q.plus) :
      algebraMap A B d ∣ (Ideal.Quotient.mk _ w : B) ↔ δ' ∣ constantCoeff w := by
    rw [hd']
    exact mk_dvd_iff hξ'.isDistinguished hδξ' w
  have hcoef (w : WittVector p P.plus) :
      constantCoeff (WittVector.map f w) = f (constantCoeff w) := by
    rw [constantCoeff_apply, constantCoeff_apply, WittVector.map_coeff]
  have hteich (x : P.plus) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x
  have hteich' (x : Q.plus) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x
  have hsum (g : Fin p → Q.plus) : ((∑ i, g i : Q.plus) : D) = ∑ i, (g i : D) :=
    map_sum Q.plus.subtype _ _
  have hbound (t : Q.plus) : ∃ r : Fin p → P.plus, t = ∑ i, f (r i) * z ^ (i : ℕ) := by
    obtain ⟨r, hr⟩ := exists_coefficients_integral P a ha t
    refine ⟨r, Subtype.ext (hr.trans ?_)⟩
    rw [hsum]
    rfl
  have _ : IsAdicComplete (Ideal.span {d}) A := untilt.isAdicComplete_quotient hξ hδ
  have _ : IsAdicComplete (Ideal.span {algebraMap A B d}) B := by
    rw [hd']; exact untilt.isAdicComplete_quotient hξ' hδ'
  have hreg : algebraMap A B d ∈ B⁰ := by
    rw [hd']; exact untilt.mk_teichmuller_mem_nonZeroDivisors hξ' hδ'
  have hcomb (w : Fin p → WittVector p P.plus) :
      combination Z (fun i => (Ideal.Quotient.mk _ (w i) : A)) =
        Ideal.Quotient.mk _ (∑ i, WittVector.map f (w i) * teichmuller p z ^ (i : ℕ)) := by
    rw [combination, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAB, map_mul, map_pow]
  have _ : Nontrivial A := quotient_nontrivial hξ
  refine exists_basis_etale_integral (A := A) (B := B) (d := d) (Z := Z) (p := p) hreg ?_ ?_ ?_
    (Ideal.Quotient.mk _ (teichmuller p ⟨a, ha⟩)) ?_
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ξ})), hdvdA, map_natCast, CharP.cast_eq_zero]
    exact dvd_zero _
  · intro x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, hr⟩ := hbound (constantCoeff w)
    have h0 : algebraMap A B d ∣ (Ideal.Quotient.mk _ (w -
        ∑ i, WittVector.map f (teichmuller p (r i)) * teichmuller p z ^ (i : ℕ)) : B) := by
      rw [hdvdB, map_sub, map_sum]
      simp only [map_mul, map_pow, hcoef, hteich, hteich']
      rw [← hr, sub_self]
      exact dvd_zero _
    obtain ⟨x', hx'⟩ := h0
    refine ⟨fun i => Ideal.Quotient.mk _ (teichmuller p (r i)), x', ?_⟩
    rw [map_sub, sub_eq_iff_eq_add] at hx'
    rw [hcomb, hx', add_comm]
  · intro m hm i
    choose w hw using fun i => Ideal.Quotient.mk_surjective (m i)
    obtain rfl : (fun i => (Ideal.Quotient.mk _ (w i) : A)) = m := funext hw
    rw [hcomb, hdvdB, map_sum] at hm
    simp only [map_mul, map_pow, hcoef, hteich'] at hm
    obtain ⟨t, ht⟩ := hm
    obtain ⟨r, hr⟩ := hbound t
    have h1 : ∑ i, f (constantCoeff (w i) - δ * r i) * z ^ (i : ℕ) = 0 := by
      simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [ht, ← Finset.mul_sum, ← hr, sub_self]
    have h2 : ∑ i, ((constantCoeff (w i) - δ * r i : P.plus) : R) • Cover.basis p a i = 0 := by
      have h3 := congrArg (Subtype.val : Q.plus → D) h1
      rw [hsum] at h3
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h3
      rw [Cover.basis_apply, Algebra.smul_def]
      rfl
    have h4 := Fintype.linearIndependent_iff.mp (Cover.basis p a).linearIndependent _ h2 i
    exact (hdvdA (w i)).mpr ⟨r i, sub_eq_zero.mp (Subtype.ext h4)⟩
  · have hE : Z ^ p - Z - algebraMap A B (Ideal.Quotient.mk _ (teichmuller p ⟨a, ha⟩)) =
        Ideal.Quotient.mk _ (teichmuller p z ^ p - teichmuller p z -
          WittVector.map f (teichmuller p ⟨a, ha⟩)) := by
      rw [hAB, map_sub, map_sub, map_pow (Ideal.Quotient.mk (Ideal.span {ξ'}))]
    rw [hE, hdvdB]
    simp only [map_sub, map_pow, hcoef, hteich, hteich']
    convert dvd_zero _
    apply Subtype.ext
    change Cover.root p a ^ p - Cover.root p a - algebraMap R D a = 0
    rw [Cover.root_equation, sub_self]

end Untilt

section Transport

/-- Transport of a basis and of étaleness along isomorphisms of the source and of the target. -/
theorem basis_etale_transport {U S T T' : Type u} {ι : Type*} [CommRing U] [CommRing S]
    [CommRing T] [CommRing T'] (e : U ≃+* S) (e' : T ≃+* T') (φ : U →+* T) (ψ : S →+* T')
    (hψ : ∀ x, ψ (e x) = e' (φ x)) (v : ι → T)
    (h : letI := φ.toAlgebra
      (∃ E : Module.Basis ι U T, ∀ i, E i = v i) ∧ Algebra.Etale U T) :
    letI := ψ.toAlgebra
    (∃ E : Module.Basis ι S T', ∀ i, E i = e' (v i)) ∧ Algebra.Etale S T' := by
  let algUT := φ.toAlgebra
  have h1 := basis_etale_comp e (e'.toRingHom.comp φ) (fun i => e' (v i)) (by
    let algUT' := (e'.toRingHom.comp φ).toAlgebra
    let L : T ≃ₐ[U] T' := .ofCommutes e' fun _ => rfl
    obtain ⟨⟨E, hE⟩, het⟩ := h
    exact ⟨⟨E.map L.toLinearEquiv, fun i => (E.map_apply _ i).trans (congrArg e' (hE i))⟩,
      Algebra.Etale.of_equiv L⟩)
  have h2 : (e'.toRingHom.comp φ).comp e.symm.toRingHom = ψ := by
    ext x
    have h := hψ (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm
  rwa [h2] at h1

end Transport

section Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [UniformSpace S]
  [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [IsUniform S] [Fact (IsTopologicallyNilpotent (p : S))] [IsTateRing (uniformTilt p S)]
  [Nontrivial S] [IsPerfectoidTateRing p S] (P : Pair S) (a : uniformTilt p S)

namespace Untilt

/-- Paper: Sch1 Theorem 9.3. The Huber pair `(T, T⁺)` of the Artin–Schreier untilt. -/
def pair : Pair (Untilt P a) :=
  untilt.pair (P := (P.tilt (p := p)).finiteAlgebra (Cover p a)) (ξ := coverGenerator P a) Fact.out

theorem pair_plus : (pair P a).plus = untiltPlus p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
    (Ideal.span {coverGenerator P a}) :=
  untilt.pair_plus _

/-- The structure map carries `S⁺` into `T⁺`. -/
theorem algebraMap_mem_pair (x : S) (hx : x ∈ P.plus) :
    algebraMap S (Untilt P a) x ∈ (pair P a).plus := by
  obtain ⟨w, hw⟩ := P.surjective_tiltTheta (p := p) (frobenius_plus P) ⟨x, hx⟩
  have h := algebraMap_tiltTheta P a w
  rw [hw] at h
  rw [pair_plus]
  exact (mem_untiltPlus (p := p) (P := (P.tilt (p := p)).finiteAlgebra (Cover p a))
    (J := Ideal.span {coverGenerator P a})).mpr ⟨_, h.symm⟩

/-- The structure map `S⁺ → T⁺`. -/
@[expose] def plusStructureMap : P.plus →+* (pair P a).plus :=
  (algebraMap S (Untilt P a)).restrict P.plus (pair P a).plus (algebraMap_mem_pair P a)

/-- Paper: Sch1 Theorem 9.3. An element of the tilt of `T` lies in the integral tilt if and only if
it corresponds to an integral element of the Artin–Schreier algebra. -/
theorem mem_tilt_pair_iff (y : uniformTilt p (Untilt P a)) :
    y ∈ ((pair P a).tilt (p := p)).plus ↔
      tiltRingEquiv P a y ∈ ((P.tilt (p := p)).finiteAlgebra (Cover p a)).plus := by
  rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, coeff_zero_eq_sharp, pair_plus]
  exact untilt.sharp_mem_untiltPlus_iff (ξ := coverGenerator P a) Fact.out

variable {a}

/-- Paper: Sch1 Theorem 9.3. For integral `a` the root of `X ^ p - X = a` lies in the integral
tilt of `T`. -/
theorem root_mem_tilt_plus (ha : a ∈ (P.tilt (p := p)).plus) :
    root P a ∈ ((pair P a).tilt (p := p)).plus := by
  rw [mem_tilt_pair_iff, tiltRingEquiv_root]
  exact root_mem_plus (P.tilt (p := p)) a ha

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The integral case.** If
`a ∈ S♭⁺`, then `T⁺` is finite étale over `S⁺`, and the powers of the sharp of the root of
`X ^ p - X = a` are a basis. There is no almost-zero error. -/
theorem plus_basis_etale (ha : a ∈ (P.tilt (p := p)).plus) :
    letI := (plusStructureMap P a).toAlgebra
    (∃ E : Module.Basis (Fin p) P.plus (pair P a).plus, ∀ i, (E i : Untilt P a) =
      uniformTilt.coeff p (Untilt P a) 0 (root P a) ^ (i : ℕ)) ∧
      Algebra.Etale P.plus (pair P a).plus := by
  let e : (WittVector p (P.tilt (p := p)).plus ⧸ Ideal.span {generator (p := p) P}) ≃+* P.plus :=
    (Ideal.quotEquivOfEq (ker_tiltTheta_eq P).symm).trans
      (RingHom.quotientKerEquivOfSurjective (P.surjective_tiltTheta (p := p) (frobenius_plus P)))
  have he (w : WittVector p (P.tilt (p := p)).plus) :
      e (Ideal.Quotient.mk _ w) = P.tiltTheta p w := rfl
  let e' : (WittVector p ((P.tilt (p := p)).finiteAlgebra (Cover p a)).plus ⧸
      Ideal.span {coverGenerator P a}) ≃+* (pair P a).plus :=
    (untilt.quotientEquivUntiltPlus (ξ := coverGenerator P a) Fact.out).trans
      (RingEquiv.subringCongr (pair_plus P a).symm)
  have he' (x) : ((e' x : (pair P a).plus) : Untilt P a) = algebraMap _
      (untilt p ((P.tilt (p := p)).finiteAlgebra (Cover p a))
        (Ideal.span {coverGenerator P a})) x :=
    untilt.coe_quotientEquivUntiltPlus_apply _ x
  have h := basis_etale_transport e e' _ (plusStructureMap P a) (fun x => ?_) _
    (quotient_basis_etale (generator_isPrimitive (p := p) P) ha)
  · obtain ⟨⟨E, hE⟩, het⟩ := h
    refine ⟨⟨E, fun i => ?_⟩, het⟩
    have hpow (x) (n : ℕ) : ((e' (x ^ n) : (pair P a).plus) : Untilt P a) =
        ((e' x : (pair P a).plus) : Untilt P a) ^ n := by
      rw [map_pow, Subring.coe_pow]
    refine (congrArg Subtype.val (hE i)).trans ((hpow _ _).trans (congrArg (· ^ (i : ℕ)) ?_))
    refine (he' _).trans ?_
    rw [coeff_zero_eq_sharp, tiltRingEquiv_root]
    exact (untilt.sharp_apply (J := Ideal.span {coverGenerator P a})
      ⟨Cover.root p a, root_mem_plus (P.tilt (p := p)) a ha⟩).symm
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Subtype.ext ?_
    rw [he, he']
    exact algebraMap_tiltTheta P a w

end Untilt

end Perfectoid

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
