module

public import Masullo.AppendixA.Envelopes.ComparisonSections
import Masullo.AppendixA.CoordinateChange.AffineChartFunctor

public section

namespace Masullo.ADI

open MvPolynomial TauCeti

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section

private theorem sw330_78_map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [CharZero B] {L : PreLambdaStructure A} {M : PreLambdaStructure B}
    (f : A →+* B) (h : ∀ n, n ≠ 0 → ∀ x, f (L.adams n x) = M.adams n (f x))
    (n : ℕ) (x : A) : f (L.lambda n x) = M.lambda n (f x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · rw [L.lambda_zero, M.lambda_zero, map_one]
    have he := h n hn x
    rw [L.adams_eq_sum, M.adams_eq_sum, map_add, map_sum, map_mul, map_mul, map_pow,
      map_neg, map_one, map_natCast] at he
    have hs :
        ∑ i ∈ Finset.Ico 1 n, f ((-1) ^ (i + 1) * L.lambda i x * L.adams (n - i) x) =
          ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * M.lambda i (f x) * M.adams (n - i) (f x) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := (Finset.mem_Ico.mp hi).2
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih i hin, h _ (Nat.sub_ne_zero_of_lt hin)]
    rw [hs, add_right_inj] at he
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr hn)) he

private theorem sw330_78_rename_lambda {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (T : PolynomialPresentation R₁)
    (W : PolynomialPresentation R₂) (v : Fin T.vars → Fin W.vars) (n : ℕ) (x : P[T.vars]) :
    rename v (T.data.lambda.lambda n x) = W.data.lambda.lambda n (rename v x) := by
  apply sw330_78_map_lambda_of_adams (rename v).toRingHom _ n x
  intro k hk x
  let φ := (rename v (R := S)).toRingHom
  let ψ₁ := T.data.special.adamsRingHom hk
  let ψ₂ := W.data.special.adamsRingHom hk
  have hcomp : φ.comp ψ₁ = ψ₂.comp φ := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro z
        change φ (ψ₁ (z : P[T.vars])) = ψ₂ (φ (z : P[T.vars]))
        simp only [map_intCast]
      · simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
          W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          ← MvPolynomial.algebraMap_eq, T.data.adams_q k hk, W.data.adams_q k hk, map_pow,
          AlgHom.commutes]
    · intro i
      simp only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
        W.data.special.coe_adamsRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        (T.toric i).adams_eq_pow hk, rename_X, map_pow, (W.toric (v i)).adams_eq_pow hk]
  simpa only [φ, ψ₁, ψ₂, RingHom.comp_apply, T.data.special.coe_adamsRingHom,
    W.data.special.coe_adamsRingHom] using RingHom.congr_fun hcomp x

private theorem sw330_78_equation_zero {A R : Type*} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (W : Presentation A R) {z : A}
    (hz : z ∈ List.ofFn W.equation) : W.ε z = 0 := by
  have hm : z ∈ Ideal.span (Set.range W.equation) :=
    Ideal.subset_span (List.mem_ofFn.mp hz)
  rw [W.generates] at hm
  exact hm

end

namespace FramedPresentation

/-- The polynomial algebra with consecutive blocks of old and fresh variables is the
polynomial extension of the old algebra. The fresh block includes the final variable. -/
theorem adjoined_polynomial_equiv (k n : ℕ) :
    ∃ E : P[k + (n + 1)] ≃ₐ[S] MvPolynomial (Fin (n + 1)) P[k],
      (∀ p, E (Graph.left k (n + 1) p) = C p) ∧
      ∀ i : Fin (n + 1), E (X (Fin.natAdd k i)) = X i := by
  let split : Fin (k + (n + 1)) ≃ Fin (n + 1) ⊕ Fin k :=
    finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  let E := (renameEquiv S split).trans (sumAlgEquiv S (Fin (n + 1)) (Fin k))
  have hleft : E.toAlgHom.comp (Graph.left k (n + 1)) =
      IsScalarTower.toAlgHom S P[k] (MvPolynomial (Fin (n + 1)) P[k]) := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (rename (Fin.castAdd (n + 1)) (X i)) = C (X i)
    simp only [E, split, rename_X, AlgEquiv.trans_apply, renameEquiv_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd]
    exact sumAlgEquiv_X_inr S (Fin (n + 1)) (Fin k) i
  refine ⟨E, AlgHom.congr_fun hleft, fun i ↦ ?_⟩
  simp only [E, split, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd]
  exact sumAlgEquiv_X_inl S (Fin (n + 1)) (Fin k) i

/-- Paper: Complete Lemma A.3.4.5, p. 487. The inclusion `Φ` carrying each `X_j` to the
fresh variable `T_j` in the enlarged presentation (A.3.4.10) is a toric Λ-map. The old
variables, the `T_j`, and the final variable `U` are indexed by successive blocks. -/
theorem adjoin_lift_toric {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] {d e : ℕ} {g₁ : Chart S R₁ d} {g₂ : Chart S R₂ e}
    (T : FramedPresentation g₁) (Q : FramedPresentation g₂) (φ : R₁ →ₐ[S] R₂)
    (a : Fin T.vars → P[Q.vars]) (ha : ∀ j, Q.data.ε (a j) = φ (T.data.ε (X j))) :
    let m := Q.vars + (T.vars + 1)
    let old := Graph.left Q.vars (T.vars + 1)
    let fresh := fun j : Fin T.vars ↦ Fin.natAdd Q.vars (Fin.castAdd 1 j)
    let last := Fin.natAdd Q.vars (Fin.natAdd T.vars (0 : Fin 1))
    let Φ : P[T.vars] →ₐ[S] P[m] := rename fresh
    ∃ (W : Presentation P[m] R₂) (hW : ∀ i : Fin m, W.lambda.IsLine (X i))
      (V : FramedPresentation g₂) (F : PreLambdaHom T.data.lambda W.lambda),
      V.toPolynomialPresentation = ⟨m, W, hW⟩ ∧
      (∀ i, (V.coord i).val = (Q.coord i).val) ∧
      List.ofFn W.equation =
        (List.ofFn Q.data.equation).map old ++
          List.ofFn (fun j ↦ X (fresh j) - old (a j)) ++ [X last - 1] ∧
      W.ε.comp old = Q.data.ε ∧
      (∀ j, W.ε (X (fresh j)) = Q.data.ε (a j)) ∧ W.ε (X last) = 1 ∧
      W.ε.comp Φ = φ.comp T.data.ε ∧ F.toRingHom = Φ.toRingHom := by
  intro m old fresh last Φ
  obtain ⟨W, hW, V, _, _, hold, heq, hV, _, _, hcoord⟩ := T.adjoin_lift Q φ a ha true
  have hlist : List.ofFn W.equation =
      (List.ofFn Q.data.equation).map old ++
        List.ofFn (fun j ↦ X (fresh j) - old (a j)) ++ [X last - 1] := by
    simp only [List.ofFn_succ, List.ofFn_zero] at heq
    exact heq
  let F : PreLambdaHom T.data.lambda W.lambda :=
    ⟨Φ.toRingHom, sw330_78_rename_lambda T.toPolynomialPresentation ⟨m, W, hW⟩ fresh⟩
  have hT (j : Fin T.vars) : W.ε (X (fresh j)) = Q.data.ε (a j) := by
    have hz := sw330_78_equation_zero W (z := X (fresh j) - old (a j)) (by
      rw [hlist]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    rw [map_sub, sub_eq_zero] at hz
    exact hz.trans (AlgHom.congr_fun hold (a j))
  have hU : W.ε (X last) = 1 := by
    have hz := sw330_78_equation_zero W (z := X last - 1) (by
      rw [hlist]
      exact List.mem_append_right _ (List.mem_singleton_self _))
    rwa [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨W, hW, V, F, hV, hcoord, hlist, hold, hT, hU, MvPolynomial.algHom_ext ?_, rfl⟩
  intro j
  change W.ε (rename fresh (X j)) = φ (T.data.ε (X j))
  rw [rename_X, hT, ha]

/-- On the polynomial line the quotient map can send the chart coordinate to zero while
the toric lift sends its ambient variable to a nonzero fresh variable. -/
theorem adjoin_lift_toric_witness :
    ∃ (T : FramedPresentation (Graph.identityChart 1))
      (a : Fin T.vars → P[T.vars])
      (W : Presentation P[T.vars + (T.vars + 1)] P[1])
      (F : PreLambdaHom T.data.lambda W.lambda),
      let φ : P[1] →ₐ[S] P[1] := aeval (fun _ : Fin 1 ↦ 0)
      let j := T.coord 0
      let last := Fin.natAdd T.vars (Fin.natAdd T.vars (0 : Fin 1))
      (∀ i, T.data.ε (a i) = φ (T.data.ε (X i))) ∧
      F (X j) = X (Fin.natAdd T.vars (Fin.castAdd 1 j)) ∧
      F (X j) ≠ 0 ∧ W.ε (F (X j)) = 0 ∧ W.ε (X last) = 1 := by
  classical
  obtain ⟨T, _⟩ := FramedPresentation.line_witness
  let φ : P[1] →ₐ[S] P[1] := aeval (fun _ : Fin 1 ↦ 0)
  choose a ha using fun i : Fin T.vars ↦ T.data.onto (φ (T.data.ε (X i)))
  obtain ⟨W, _, _, F, _, _, _, _, hT, hU, _, hF⟩ := T.adjoin_lift_toric T φ a ha
  have hf (j : Fin T.vars) : F (X j) = X (Fin.natAdd T.vars (Fin.castAdd 1 j)) :=
    (RingHom.congr_fun hF (X j)).trans (rename_X _ _)
  refine ⟨T, a, W, F, ha, hf _, (hf _).symm ▸ X_ne_zero _, ?_, hU⟩
  have hcoord : T.data.ε (X (T.coord 0)) = X (0 : Fin 1) := by
    simpa only [AlgHom.comp_apply, rename_X, AlgHom.id_apply, Graph.identityChart_map] using
      AlgHom.congr_fun T.extendsChart (X (0 : Fin 1))
  rw [hf, hT, ha, hcoord, aeval_X]

end FramedPresentation

end Masullo.ADI
