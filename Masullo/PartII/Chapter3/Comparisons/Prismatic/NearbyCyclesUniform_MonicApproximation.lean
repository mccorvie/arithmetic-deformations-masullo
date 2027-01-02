module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Lifting monic polynomials from a dense coefficient ring
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]

/-- Surjectivity on one scalar quotient lifts the whole monic polynomial
modulo that scalar, without changing its degree. -/
theorem monic_approximation (c : V) (hd : ∀ x : V, ∃ a : A, c ∣ x - algebraMap A V a)
    {P : V[X]} (hP : P.Monic) :
    ∃ Q : A[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      (Q.map (algebraMap A V)).natDegree = P.natDegree ∧
      C c ∣ Q.map (algebraMap A V) - P := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl ht =>
    have ha : P = 0 := Subsingleton.elim _ _
    refine ⟨1, monic_one, ?_, ?_, ?_⟩
    · rw [ha, natDegree_one, natDegree_zero]
    · rw [ha, Polynomial.map_one, natDegree_one, natDegree_zero]
    · rw [Subsingleton.elim (_ - P) (0 : V[X])]
      exact dvd_zero _
  | inr hn =>
    have : Nontrivial A := RingHom.domain_nontrivial (algebraMap A V)
    choose b hb using fun i : Fin P.natDegree => hd (P.coeff i)
    let Q : A[X] := X ^ P.natDegree + ofFn P.natDegree b
    have hQ : Q.Monic := monic_X_pow_add (ofFn_degree_lt b)
    have he : Q.natDegree = P.natDegree := by
      unfold Q
      rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
      rw [degree_X_pow]
      exact ofFn_degree_lt b
    refine ⟨Q, hQ, he, (hQ.natDegree_map _).trans he, ?_⟩
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_map, dvd_sub_comm]
    rcases lt_trichotomy i P.natDegree with hi | rfl | hi
    · unfold Q
      rw [coeff_add, coeff_X_pow, ite_eq_right hi.ne,
        zero_add, ofFn_coeff_eq_val_of_lt b hi]
      exact hb ⟨i, hi⟩
    · rw [hP.coeff_natDegree, ← he, hQ.coeff_natDegree, map_one, sub_self]
      exact dvd_zero _
    · rw [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (he.trans_lt hi),
        map_zero, sub_self]
      exact dvd_zero _

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
