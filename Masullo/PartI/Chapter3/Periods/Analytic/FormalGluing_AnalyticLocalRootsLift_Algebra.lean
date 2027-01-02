module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The polynomial `X ^ q - c X - b` and the avoidance of its bad coefficients

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. Algebra for the local solution of
`x ^ p - c x = a` and for the extraction of `p`-power roots.

* `RootAlgebra`: the algebra `B[X]/(X ^ q - c X - b)`. It is finite and faithfully flat over `B`. It is
  étale if `q ^ q b ^ (q - 1) - ((1 - q) c) ^ (q - 1) c` is a unit of `B`. For `c = 0` this says that `q` and
  `b` are units.
* `exists_shift`: let `B` be finite over `A` and let `P` be a prime of `A`. After replacing `b` by
  `b + m p` for a natural number `m`, the element `α b ^ k - γ` divides an element of `A` outside `P`. So it
  is a unit after inverting one element of `A` outside `P`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open Polynomial

section RootAlgebra
variable {B : Type} [CommRing B]

/-- The polynomial `X ^ q - c X - b`. -/
@[expose] def rootPoly (q : ℕ) (c b : B) : B[X] := X ^ q - C c * X - C b

/-- The algebra `B[X]/(X ^ q - c X - b)`. -/
@[expose] def RootAlgebra (q : ℕ) (c b : B) : Type := AdjoinRoot (rootPoly q c b)

instance rootAlgebra_commRing (q : ℕ) (c b : B) : CommRing (RootAlgebra q c b) :=
  inferInstanceAs (CommRing (AdjoinRoot (rootPoly q c b)))

/-- The structure map of `B[X]/(X ^ q - c X - b)`. -/
@[expose] def rootBase (q : ℕ) (c b : B) : B →+* RootAlgebra q c b := AdjoinRoot.of (rootPoly q c b)

/-- The root of `X ^ q - c X - b`. -/
@[expose] def theRoot (q : ℕ) (c b : B) : RootAlgebra q c b := AdjoinRoot.root (rootPoly q c b)

theorem theRoot_pow (q : ℕ) (c b : B) :
    theRoot q c b ^ q - rootBase q c b c * theRoot q c b = rootBase q c b b := by
  have h := AdjoinRoot.eval₂_root (rootPoly q c b)
  rw [rootPoly, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at h
  exact sub_eq_zero.mp h

/-- The coefficient condition under which `X ^ q - c X - b` is separable. -/
@[expose] def separant (q : ℕ) (c b : B) : B := (q : B) ^ q * b ^ (q - 1) - ((1 - q) * c) ^ (q - 1) * c

variable {q : ℕ}

theorem rootPoly_monic (hq : 2 ≤ q) (c b : B) : (rootPoly q c b).Monic := by
  nontriviality B
  have h : (C c * X + C b).degree < (q : WithBot ℕ) :=
    (degree_linear_le).trans_lt (by exact_mod_cast (show 1 < q from hq))
  rw [rootPoly, sub_sub]
  exact monic_X_pow_sub h

theorem rootBase_finite (hq : 2 ≤ q) (c b : B) : (rootBase q c b).Finite :=
  RingHom.finite_algebraMap.mpr (rootPoly_monic hq c b).finite_adjoinRoot

theorem rootPoly_natDegree (hq : 2 ≤ q) (c b : B) [Nontrivial B] : (rootPoly q c b).natDegree = q := by
  have h : (C c * X + C b).degree < (q : WithBot ℕ) :=
    (degree_linear_le).trans_lt (by exact_mod_cast (show 1 < q from hq))
  have h' : (C c * X + C b).degree < (X ^ q : B[X]).degree := by rwa [degree_X_pow]
  rw [rootPoly, sub_sub]
  exact (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt h')).trans (natDegree_X_pow q)

theorem rootBase_faithfullyFlat (hq : 2 ≤ q) (c b : B) : (rootBase q c b).FaithfullyFlat := by
  cases subsingleton_or_nontrivial B with
  | inl h =>
    have : Subsingleton (RootAlgebra q c b) := (rootBase q c b).codomain_trivial
    refine .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr h =>
    let m := rootPoly_monic hq c b
    have : Module.Free B (AdjoinRoot (rootPoly q c b)) := m.free_adjoinRoot
    have : Nontrivial (AdjoinRoot (rootPoly q c b)) :=
      Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
        have h' := congrArg natDegree (m.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp h))
        rw [rootPoly_natDegree hq, natDegree_one] at h'
        omega
    have : Module.FaithfullyFlat B (AdjoinRoot (rootPoly q c b)) := inferInstance
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr this

/-- The separant is a multiple of the derivative at the root. -/
theorem derivative_isUnit (hq : 2 ≤ q) (c b : B) (h : IsUnit (separant q c b)) :
    IsUnit ((q : RootAlgebra q c b) * theRoot q c b ^ (q - 1) - rootBase q c b c) := by
  let φ := rootBase q c b
  let x := theRoot q c b
  have hx : x ^ (q - 1) * x - φ c * x = φ b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact theRoot_pow q c b
  have e₁ : (q : RootAlgebra q c b) * φ b - (1 - q) * φ c * x =
      (q * x ^ (q - 1) - φ c) * x := by
    linear_combination (-(q : RootAlgebra q c b)) * hx
  obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow ((q : RootAlgebra q c b) * φ b) ((1 - q) * φ c * x) (q - 1)
  refine isUnit_of_dvd_unit ⟨((1 - q) * φ c) ^ (q - 1) + q * (x * z), ?_⟩ (h.map φ)
  have e₂ : φ (separant q c b) =
      q * (q * φ b) ^ (q - 1) - ((1 - q) * φ c) ^ (q - 1) * φ c := by
    simp only [separant, map_sub, map_mul, map_pow, map_natCast, map_one]
    conv_lhs => rw [show (q : RootAlgebra q c b) ^ q = q ^ (q - 1) * q from by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]]
    rw [mul_pow (q : RootAlgebra q c b) (φ b)]
    ring
  rw [e₂]
  rw [e₁, mul_pow ((1 - q) * φ c) x] at hz
  linear_combination (q : RootAlgebra q c b) * hz

/-- Paper: Sch1 §3 and Theorem 9.3. If the separant is a unit, `B[X]/(X ^ q - c X - b)` is étale over `B`. -/
theorem rootBase_etale (hq : 2 ≤ q) (c b : B) (h : IsUnit (separant q c b)) : (rootBase q c b).Etale := by
  have hd := derivative_isUnit hq c b h
  refine RingHom.etale_algebraMap.mpr ((rootPoly_monic hq c b).etale_adjoinRoot_iff.mpr
    (separable_iff_isUnit_mk_derivative.mpr ?_))
  have e : derivative (rootPoly q c b) = (q : B[X]) * X ^ (q - 1) - C c := by
    rw [rootPoly, derivative_sub, derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X,
      derivative_C, sub_zero, mul_one, map_natCast]
  rw [e, map_sub, map_mul, map_pow, map_natCast]
  exact hd

end RootAlgebra

section Shift
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

/-- In a domain the numbers `m` for which `α (β + n m) ^ k = γ` are finite in number. -/
private theorem bad_finite {K : Type} [CommRing K] [IsDomain K] {α β n γ : K} (hα : α ≠ 0)
    (hn : ∀ m : ℕ, m ≠ 0 → (m : K) * n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    {m : ℕ | α * (β + m * n) ^ k = γ}.Finite := by
  classical
  let P : K[X] := C α * X ^ k - C γ
  have hP : P ≠ 0 := fun h ↦ hα (by
    have h' := congrArg (fun R ↦ R.coeff k) h
    simpa [P, coeff_C, hk] using h')
  refine Set.Finite.subset (Set.Finite.preimage (f := fun m : ℕ ↦ β + m * n) ?_
    (P.roots.toFinset.finite_toSet)) fun m hm ↦ ?_
  · intro i hi j hj h₀
    have h : (i : K) * n = j * n := add_left_cancel h₀
    by_contra hij
    wlog hlt : i < j generalizing i j
    · exact this hj hi h₀.symm h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
    refine hn (j - i) (Nat.sub_ne_zero_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le, sub_mul, h, sub_self]
  · have hm : α * (β + m * n) ^ k = γ := hm
    simp [P, hP, hm]

/-- Paper: Sch1 Theorem 9.3. Let `B` be finite over `A`, let `P` be a prime of `A`, and let `t` be outside `P`.
For a suitable natural number `m` the element `α (β + m p t) ^ k - γ t ^ k` of `B` divides an element of `A`
outside `P`. -/
theorem exists_shift (P : Ideal A) [P.IsPrime] (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : A)) {p : ℕ}
    (hp : p ≠ 0) {t : A} (ht : t ∉ P) {α : B} (hα : IsUnit α) (β γ : B) {k : ℕ} (hk : k ≠ 0) :
    ∃ (m : ℕ) (s : A), s ∉ P ∧
      α * (β + m * (p * algebraMap A B t)) ^ k - γ * algebraMap A B t ^ k ∣ algebraMap A B s := by
  let bad : Set ℕ := ⋃ Q ∈ P.primesOver B,
    {m | α * (β + m * (p * algebraMap A B t)) ^ k - γ * algebraMap A B t ^ k ∈ Q}
  have hb : bad.Finite := by
    refine (Algebra.QuasiFinite.finite_primesOver P).biUnion fun Q hQ ↦ ?_
    have := hQ.1
    have hQP : ∀ x : A, x ∉ P → Ideal.Quotient.mk Q (algebraMap A B x) ≠ 0 := fun x hx h ↦ hx (by
      have h := Ideal.Quotient.eq_zero_iff_mem.mp h
      rwa [hQ.2.over])
    have h := bad_finite (K := B ⧸ Q) (α := Ideal.Quotient.mk Q α) (β := Ideal.Quotient.mk Q β)
      (n := Ideal.Quotient.mk Q (p * algebraMap A B t))
      (γ := Ideal.Quotient.mk Q (γ * algebraMap A B t ^ k)) (hα.map _).ne_zero (fun m hm h ↦ by
        refine hQP (m * (p * t)) ?_ (by simpa using h)
        rw [← mul_assoc, ← Nat.cast_mul]
        exact fun h' ↦ ht ((Ideal.unit_mul_mem_iff_mem P (hu _ (mul_ne_zero hm hp))).mp h')) hk
    refine h.subset fun m hm ↦ ?_
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, sub_eq_zero] at hm
    simpa using hm
  obtain ⟨m, hm⟩ := hb.exists_notMem
  refine ⟨m, ?_⟩
  by_contra! H
  have hi : Algebra.IsIntegral A B := inferInstance
  obtain ⟨Q, hQ, hQ', e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (Ideal.span {α * (β + m * (p * algebraMap A B t)) ^ k - γ * algebraMap A B t ^ k})
    (fun s hs ↦ by_contra fun h ↦ H s h (Ideal.mem_span_singleton.mp hs))
  exact hm (Set.mem_biUnion (show Q ∈ P.primesOver B from ⟨hQ', ⟨e.symm⟩⟩)
    (hQ (Ideal.mem_span_singleton_self _)))

/-- Let `B` be integral over `A`, let `Q` be a prime of `B` over `P`, and let `s` be outside `Q`. Then a multiple
of `s` is congruent modulo `Q` to an element of `A` outside `P`. -/
theorem exists_multiple (P : Ideal A) (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap (algebraMap A B) = P) {s : B}
    (hs : s ∉ Q) : ∃ (t : A) (β : B), t ∉ P ∧ algebraMap A B t - β * s ∈ Q := by
  by_contra! H
  have hi : Algebra.IsIntegral A B := inferInstance
  have hP : P.IsPrime := hQ ▸ inferInstance
  have hle : (Q ⊔ Ideal.span {s}).comap (algebraMap A B) ≤ Q.comap (algebraMap A B) := fun t ht ↦ by
    rw [hQ]
    by_contra h
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp ht)
    obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact H t β h (by rwa [← e, add_sub_cancel_right])
  refine absurd (Ideal.under_lt_under_of_integral_mem_sdiff (R := A) (I := Q) (J := Q ⊔ Ideal.span {s})
    le_sup_left ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton_self s), hs⟩
    (Algebra.IsIntegral.isIntegral s)) (not_lt_of_ge hle)

end Shift

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
