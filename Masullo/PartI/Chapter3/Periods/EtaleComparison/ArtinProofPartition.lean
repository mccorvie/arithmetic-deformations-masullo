module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBranches

/-!
# Polynomial factorization from a partition of the complex roots
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Polynomial Filter Topology Set

variable (P : ℂ[X][X]) {s : Set ℂ}
local notation "F(" z ")" => P.map (evalRingHom z)

section
private theorem selected_polynomial (hp : P.Monic) (hs : s.Finite)
    (hsep : ∀ z ∉ s, (F(z)).Separable)
    (R : ℂ → ℂ → Prop) [∀ z, DecidablePred (R z)]
    (h : ∀ z ∉ s, StableRoots P R z) :
    ∃ Q : ℂ[X][X], ∀ z ∉ s, Q.map (evalRingHom z) =
      (((F(z)).roots.filter (R z)).map fun w => X - C w).prod := by
  let u := fun z => (F(z)).roots.filter (R z)
  have hu (z : ℂ) : u z ≤ (F(z)).roots := Multiset.filter_le _ _
  choose q hq using fun i => polynomial_factor_coeff P hp u hu i hs
    (fun z hz => (selected_analytic P hp R z (hsep z hz) (h z hz) i).differentiableAt)
  refine ⟨∑ i ∈ Finset.range (P.natDegree+1), monomial i (q i), ?_⟩
  intro z hz
  ext i
  rw [coeff_map, finsetSum_coeff]
  by_cases hi : i < P.natDegree+1
  · simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range, ite_eq_left hi]
    exact hq i z hz
  · have hl : (u z).card ≤ P.natDegree :=
      (Multiset.card_le_card (hu z)).trans ((card_roots' _).trans_eq (hp.natDegree_map _))
    rw [coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact lt_of_le_of_lt hl (Nat.not_lt.mp hi))]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range,
      ite_eq_right hi, map_zero]

private theorem selected_zero (u : Multiset ℂ) (R : ℂ → Prop) [DecidablePred R] (w : ℂ) :
    eval w ((u.filter R).map fun v => X - C v).prod = 0 ↔ w ∈ u ∧ R w := by
  rw [← IsRoot, ← mem_roots (monic_multisetProd_X_sub_C _).ne_zero,
    roots_multiset_prod_X_sub_C, Multiset.mem_filter]
end

/-- A choice locally constant along continuous branches off finitely
many parameters cuts out a polynomial factor. Its complementary choice
cuts out the other factor. -/
theorem partition_factors (hp : P.Monic) (hs : s.Finite)
    (hsep : ∀ z ∉ s, (F(z)).Separable)
    (R : ℂ → ℂ → Prop) (h : ∀ z ∉ s, StableRoots P R z) :
    ∃ Q D : ℂ[X][X], P = Q * D ∧
      ∀ z ∉ s, ∀ w, (eval w (Q.map (evalRingHom z)) = 0 ↔ w ∈ (F(z)).roots ∧ R z w) ∧
        (eval w (D.map (evalRingHom z)) = 0 ↔ w ∈ (F(z)).roots ∧ ¬R z w) := by
  classical
  obtain ⟨Q, hQ⟩ := selected_polynomial P hp hs hsep R h
  obtain ⟨D, hD⟩ := selected_polynomial P hp hs hsep (fun z w => ¬R z w) (by
    intro z hz f hf he
    exact (h z hz f hf he).mono fun _ e => not_congr e)
  refine ⟨Q, D, ?_, ?_⟩
  · have eq (z : ℂ) (hz : z ∉ s) : F(z) = (Q * D).map (evalRingHom z) := by
      rw [Polynomial.map_mul, hQ z hz, hD z hz, ← Multiset.prod_add, ← Multiset.map_add,
        Multiset.filter_add_not]
      exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _)
    ext i : 2
    apply eq_of_infinite_eval_eq
    apply hs.infinite_compl.mono
    intro z hz
    have he := congrArg (fun p : ℂ[X] => p.coeff i) (eq z hz)
    simp only [coeff_map] at he
    exact he
  · intro z hz w
    rw [hQ z hz, hD z hz]
    exact ⟨selected_zero _ _ _, selected_zero _ _ _⟩

/-- On an integral algebraic model a single factor vanishes identically,
so all complex points above the allowed parameters make the same choice. -/
theorem partition_constant (hp : P.Monic) (hs : s.Finite)
    (hsep : ∀ z ∉ s, (F(z)).Separable)
    (R : ℂ → ℂ → Prop) (h : ∀ z ∉ s, StableRoots P R z)
    {A : Type*} [CommRing A] [IsDomain A] (t : ℂ[X] →+* A) (y : A)
    (hy : P.eval₂ t y = 0) :
    ∃ b : Prop, ∀ (x : A →+* ℂ) (z : ℂ), z ∉ s → x.comp t = evalRingHom z →
      (R z (x y) ↔ b) := by
  obtain ⟨Q, D, he, hQD⟩ := partition_factors P hp hs hsep R h
  rw [he, eval₂_mul, mul_eq_zero] at hy
  have key (q : ℂ[X][X]) (hq : q.eval₂ t y = 0) (x : A →+* ℂ) (z : ℂ)
      (hx : x.comp t = evalRingHom z) : eval (x y) (q.map (evalRingHom z)) = 0 := by
    rw [← eval₂_eq_eval_map, ← hx, ← hom_eval₂, hq, map_zero]
  rcases hy with hq | hd
  · exact ⟨True, fun x z hz hx => iff_true_intro
      (((hQD z hz (x y)).1.mp (key Q hq x z hx)).2)⟩
  · exact ⟨False, fun x z hz hx => iff_false_intro
      (((hQD z hz (x y)).2.mp (key D hd x z hx)).2)⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
