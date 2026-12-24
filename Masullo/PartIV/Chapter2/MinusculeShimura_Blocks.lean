module

public import Masullo.PartIV.Chapter2.LocalSpaces
import Masullo.PartIV.Chapter2.MinusculeShimura_Blocks_Imports

/-! Complete IV.2.9.1, p. 438. In a basis diagonalizing a Frobenius iterate,
the one-step matrix preserves the blocks of equal exponents. The determinant
of each block computes its degree. Conversely a scalar order estimate on
the Frobenius cover bounds the exponents of a framed modification. -/

noncomputable section
namespace Masullo.PartIV.Shtukas
open Matrix CategoryTheory Opposite IsDedekindDomain.HeightOneSpectrum
open Matrix.GeneralLinearGroup (map)
open scoped Matrix

variable {p n : ℕ} [Fact p.Prime]
local notation "κ" => AlgebraicClosure (ZMod p)
local notation "W₀" => WittVector p κ
local notation "Q₀" => FractionRing W₀
local notation "σ" => WittVector.FractionRing.frobenius p κ
local notation "v₀" => valuation Q₀ (IsDiscreteValuationRing.maximalIdeal W₀)

section Val

private theorem frobVal (x : Q₀) : v₀ (σ x) = v₀ x :=
  valuation_ringEquivOfRingEquiv (WittVector.frobeniusEquiv p κ)
    (by rw [TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal,
      IsLocalRing.map_ringEquiv_maximalIdeal]) x

private theorem valPower : Function.Injective (fun a : ℤ => v₀ (p : Q₀) ^ a) := by
  have h : v₀ (p : Q₀) < 1 := by
    rw [← map_natCast (algebraMap W₀ Q₀), valuation_of_algebraMap, intValuation_lt_one_iff_mem,
      TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact (WittVector.irreducible p (k := κ)).not_isUnit
  exact zpow_right_injective₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr
    (WittVector.FractionRing.p_ne_zero p κ))) h.ne

private theorem ordWitness (x : Q₀) (hx : x ≠ 0) :
    ∃ (a : ℤ) (u : W₀ˣ), x = (p : Q₀) ^ a * algebraMap W₀ Q₀ u.val ∧
      v₀ x = v₀ (p : Q₀) ^ a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W₀) x
  have ha : a ≠ 0 := fun h => hx (by rw [h, map_zero, zero_div])
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  obtain ⟨l, w, rfl⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  let z := u / w
  refine ⟨(m : ℤ) - l, z, ?_⟩
  have hz : algebraMap W₀ Q₀ z.val =
      algebraMap W₀ Q₀ u.val / algebraMap W₀ Q₀ w.val := by
    rw [eq_div_iff (w.isUnit.map _).ne_zero, ← map_mul, ← Units.val_mul, div_mul_cancel]
  constructor
  · rw [hz, zpow_sub₀ (WittVector.FractionRing.p_ne_zero p κ), zpow_natCast, zpow_natCast,
      map_mul, map_mul, map_pow, map_pow, map_natCast, mul_div_mul_comm]
  · have hunit : v₀ (algebraMap W₀ Q₀ z.val) = 1 := by
      rw [valuation_of_algebraMap, intValuation_eq_one_iff,
        TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal, IsLocalRing.mem_maximalIdeal]
      exact not_not.mpr z.isUnit
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, mul_div_mul_comm, ← hz, map_mul,
      hunit, mul_one, Valuation.map_div, map_pow, map_pow,
      zpow_sub₀ ((map_ne_zero _).mpr (WittVector.FractionRing.p_ne_zero p κ)),
      zpow_natCast, zpow_natCast]

end Val

section Iterate

variable {K : Type} [Field K] (φ : K ≃+* K) {ι : Type} [DecidableEq ι] [Fintype ι]

-- The columns of the k-th iterate are the images under the k-th
-- semilinear iterate, including when the initial matrix is a basis.
private def move (B X : Matrix ι ι K) : Matrix ι ι K :=
  B * φ.mapMatrix X

private theorem move_right (B X C : Matrix ι ι K) (k : ℕ) :
    (move φ B)^[k] (X * C) = (move φ B)^[k] X * (φ ^ k).mapMatrix C := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, move, map_mul,
      ← Matrix.mul_assoc, ← move, pow_succ']
    rfl

private theorem move_cols (B X : Matrix ι ι K) (k : ℕ) (i : ι) :
    ((move φ B)^[k] X).col i = (fun v : ι → K => B *ᵥ (φ ∘ v))^[k] (X.col i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, move,
      Matrix.col_mul_eq_mulVec_col]
    rfl

private theorem move_conj (b B P : Matrix ι ι K) (h : move φ b P = P * B) (k : ℕ) :
    (move φ b)^[k] P = P * (move φ B)^[k] 1 := by
  induction k with
  | zero => exact (Matrix.mul_one P).symm
  | succ k ih =>
    rw [move] at h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, move, map_mul,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc, move]

end Iterate

section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

-- Commuting the first step with the diagonal iterate forces a zero entry
-- between distinct exponents since Frobenius preserves the valuation.
private theorem move_off (B : Matrix ι ι Q₀) {k : ℕ} {a : ι → ℤ}
    (he : (move σ B)^[k] 1 = diagonal (fun i => (p : Q₀) ^ a i))
    {i j : ι} (hne : a i ≠ a j) : B i j = 0 := by
  have h := move_right σ B 1 B k
  have hb : move σ B 1 = B := by rw [move, map_one, Matrix.mul_one]
  rw [Matrix.one_mul] at h
  have h' : move σ B ((move σ B)^[k] 1) = (move σ B)^[k] 1 * (σ ^ k).mapMatrix B := by
    rw [← Function.iterate_succ_apply' (move σ B) k 1, Function.iterate_succ_apply, hb]
    exact h
  rw [he, move] at h'
  have ed : (σ).mapMatrix (diagonal (fun i => (p : Q₀) ^ a i)) =
      diagonal (fun i => (p : Q₀) ^ a i) := by
    ext i j
    change σ ((diagonal _) i j) = _
    rw [Matrix.diagonal_apply]
    split <;> simp only [map_zpow₀, map_natCast, map_zero]
  rw [ed] at h'
  have eq := congrArg (fun A : Matrix ι ι Q₀ => A i j) h'
  change (B * diagonal (fun i => (p : Q₀) ^ a i)) i j =
    (diagonal (fun i => (p : Q₀) ^ a i) * (σ ^ k).mapMatrix B) i j at eq
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at eq
  change B i j * _ = _ * (σ ^ k) (B i j) at eq
  have hv (m : ℕ) : v₀ ((σ ^ m) (B i j)) = v₀ (B i j) := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ', RingAut.mul_apply, frobVal, ih]
  have heq := congrArg v₀ eq
  rw [map_mul, map_mul, hv, map_zpow₀, map_zpow₀, mul_comm] at heq
  by_contra hne'
  exact hne (valPower (p := p) (mul_right_cancel₀ ((map_ne_zero _).mpr hne') heq.symm))

private theorem move_val (B : Matrix ι ι Q₀) (m : ℕ) :
    v₀ ((move σ B)^[m] 1).det = v₀ B.det ^ m := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, Matrix.det_one, map_one, pow_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', move, Matrix.det_mul, map_mul, pow_succ']
    rw [← RingEquiv.map_det, frobVal, ih]

end

section Decompose

private theorem diagBasis (b : GL (Fin n) Q₀) (m : ℕ) (a : Fin n → ℤ)
    (e : Module.Basis (Fin n) Q₀ (Fin n → Q₀))
    (he : ∀ i, (fun x : Fin n → Q₀ => b.val *ᵥ (σ ∘ x))^[m] (e i) =
      (p : Q₀) ^ a i • e i) :
    ∃ P B : GL (Fin n) Q₀, b * map (σ).toRingHom P = P * B ∧
      (move σ B.val)^[m] 1 = diagonal (fun i => (p : Q₀) ^ a i) := by
  let s := Pi.basisFun Q₀ (Fin n)
  let P : GL (Fin n) Q₀ :=
    ⟨s.toMatrix e, e.toMatrix s, (s.toMatrix_mul_toMatrix e s).trans s.toMatrix_self,
      (e.toMatrix_mul_toMatrix s e).trans e.toMatrix_self⟩
  let B := P⁻¹ * (b * map (σ).toRingHom P)
  have hB : b * map (σ).toRingHom P = P * B := (mul_inv_cancel_left P _).symm
  refine ⟨P, B, hB, ?_⟩
  have hP (i j) : P.val j i = e i j := Pi.basisFun_repr _ _ _ _
  have hc (i) : P.val.col i = e i := funext (fun j => hP i j)
  apply P.isUnit.mul_right_inj.mp
  rw [← move_conj σ _ _ _ (congrArg Units.val hB : move σ b.val P.val = P.val * B.val)]
  ext i j
  rw [Matrix.mul_diagonal, hP, mul_comm]
  exact congrFun ((move_cols σ b.val P.val m j).trans (by rw [hc, he])) i

-- If a rank n block has exponent c after m iterations, the determinant
-- has order n*c/m. Choose exactly its negative as the number of ones.
private theorem blockDegree (B : Matrix (Fin n) (Fin n) Q₀) {m : ℕ} (hm : 0 < m)
    {c : ℤ} (hc : -(m : ℤ) ≤ c ∧ c ≤ 0)
    (hB : (move σ B)^[m] 1 = diagonal (fun _ => (p : Q₀) ^ c)) :
    ∃ D : ShtukaDatum p n, D.b.val = B ∧ D.IsBasic ∧ D.HasDegree (∑ i, D.μ i) ∧
      (∀ i, D.μ i = 0 ∨ D.μ i = 1) ∧ -(∑ i, D.μ i) * m = (n : ℤ) * c := by
  have hd := move_val B m
  rw [hB, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow, map_zpow₀] at hd
  have hp := (map_ne_zero v₀).mpr (WittVector.FractionRing.p_ne_zero p κ)
  have hdet : B.det ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow hm.ne'] at hd
    exact pow_ne_zero _ (zpow_ne_zero _ hp) hd
  obtain ⟨a, u, hu, ha⟩ := ordWitness B.det hdet
  have he : a * m = (n : ℤ) * c := by
    apply valPower (p := p)
    dsimp only
    rw [mul_comm (n : ℤ), _root_.zpow_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast, ← ha, hd]
  have ha₁ : a ≤ 0 := nonpos_of_mul_nonpos_left
    (he.trans_le (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hc.2))
    (by exact_mod_cast hm)
  have ha₂ : -(n : ℤ) ≤ a := by
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < m by exact_mod_cast hm)
    rw [he, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hc.1 (Int.natCast_nonneg n)
  let d := (-a).toNat
  have hd' : (d : ℤ) = -a := Int.toNat_of_nonneg (by omega)
  have hdle : d ≤ n := by omega
  let μ := fun i : Fin n => if i.val < d then (1 : ℤ) else 0
  have hμ : Antitone μ := by
    intro i j hij
    simp only [μ]
    split_ifs <;> omega
  have hsum : ∑ i, μ i = -a := by
    simp only [μ, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hdle, hd']
  let D : ShtukaDatum p n := ⟨GeneralLinearGroup.mkOfDetNeZero B hdet, μ, hμ⟩
  refine ⟨D, rfl, ⟨m, hm, c, Pi.basisFun _ _, ?_⟩, ⟨u, ?_⟩, ?_, ?_⟩
  · intro i
    have h := move_cols σ B 1 m i
    rw [hB, Matrix.col_diagonal] at h
    change (fun x : Fin n → Q₀ => B *ᵥ (σ ∘ x))^[m] _ = _
    rw [Pi.basisFun_apply, ← Matrix.col_diagonal (fun _ => (1 : Q₀)), Matrix.diagonal_one,
      ← h]
    ext j
    simp only [Pi.smul_apply, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst j; simp only [↓reduceIte, mul_one]
    · simp only [hji, ↓reduceIte, mul_zero]
  · change B.det = (p : Q₀) ^ (-(∑ i, μ i)) * _
    rw [hsum, neg_neg, hu]
  · intro i
    dsimp only [D, μ]
    split <;> simp only [or_true, true_or]
  · change -(∑ i, μ i) * m = _
    rw [hsum, neg_neg, he]

end Decompose

section Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {r : I → ℕ}
    {R S : Type} [CommRing R] [CommRing S]
    (e : (Σ i, Fin (r i)) ≃ Fin n)

-- Reindex a block diagonal matrix back to the original coordinates.
private def assemble (R : Type) [CommRing R] :
    (∀ i, Matrix (Fin (r i)) (Fin (r i)) R) →+* Matrix (Fin n) (Fin n) R :=
  (reindexRingEquiv R e).toRingHom.comp (blockDiagonal'RingHom (fun i => Fin (r i)) R)

private theorem assemble_map (f : R → S) (hf : f 0 = 0) (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (assemble e R A).map f = assemble e S (fun i => (A i).map f) := by
  change (reindex e e (blockDiagonal' A)).map f = reindex e e
    (blockDiagonal' (fun i => (A i).map f))
  rw [← Matrix.blockDiagonal'_map _ _ hf]
  rfl

private theorem assemble_diag (a : ∀ i, Fin (r i) → R) :
    assemble e R (fun i => diagonal (a i)) =
      diagonal (fun j => a (e.symm j).1 (e.symm j).2) := by
  change reindex e e (blockDiagonal' (fun i => diagonal (a i))) = _
  rw [blockDiagonal'_diagonal, reindex_apply, submatrix_diagonal _ _ e.symm.injective]
  rfl

private theorem assemble_injective : Function.Injective (assemble e R) :=
  (reindexRingEquiv R e).injective.comp Matrix.blockDiagonal'_injective

private theorem blocks_of_iterate (B : Matrix (Fin n) (Fin n) Q₀) {m : ℕ} {a : Fin n → ℤ}
    (hB : (move σ B)^[m] 1 = diagonal (fun j => (p : Q₀) ^ a j))
    (c : I → ℤ) (hc : Function.Injective c)
    (he : ∀ i j, a (e ⟨i,j⟩) = c i) :
    ∃ A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) Q₀, B = assemble e Q₀ A ∧
      ∀ i, (move σ (A i))^[m] 1 = diagonal (fun _ => (p : Q₀) ^ c i) := by
  let A := fun i => B.submatrix (fun j => e ⟨i, j⟩) (fun j => e ⟨i, j⟩)
  have heq : B = assemble e Q₀ A := by
    apply (reindexRingEquiv Q₀ e).symm.injective
    change B.submatrix e e = (reindexRingEquiv Q₀ e).symm (reindexRingEquiv Q₀ e (blockDiagonal' A))
    rw [RingEquiv.symm_apply_apply]
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [submatrix_apply]
    by_cases hik : i = k
    · subst k
      rw [blockDiagonal'_apply_eq]
      rfl
    rw [blockDiagonal'_apply_ne _ _ _ hik]
    exact move_off B hB (by rw [he, he]; exact hc.ne hik)
  have hiter (b : ℕ) :
      (move σ B)^[b] 1 = assemble e Q₀ (fun i => (move σ (A i))^[b] 1) := by
    induction b with
    | zero => exact (map_one (assemble e Q₀)).symm
    | succ b ih =>
      simp only [Function.iterate_succ_apply', move, ih]
      rw [heq, RingEquiv.mapMatrix_apply, assemble_map e σ (map_zero _), ← map_mul]
      rfl
  refine ⟨A, heq, ?_⟩
  suffices hh : (fun i => (move σ (A i))^[m] 1) =
      (fun i => diagonal (fun _ : Fin (r i) => (p : Q₀) ^ c i)) from congrFun hh
  apply assemble_injective e
  rw [← hiter, hB, assemble_diag]
  congr 1
  funext j
  have hj := he (e.symm j).1 (e.symm j).2
  rw [Sigma.eta, Equiv.apply_symm_apply] at hj
  rw [hj]

end Blocks

section Sorting

private theorem count_positive (μ : Fin n → ℤ) (h : ∀ i, μ i = 0 ∨ μ i = 1) :
    ∑ i, μ i = (Finset.univ.filter fun i => 0 < μ i).card := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with e | e <;> rw [e] <;> norm_num

private theorem sort_bound (μ a : Fin n → ℤ) (hμ : Antitone μ)
    (hu : ∀ i, μ i = 0 ∨ μ i = 1) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hs : ∑ i, a i = ∑ i, μ i) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, a (τ i) = μ i := by
  let τ := Tuple.sortDesc a
  let b := a ∘ τ
  have hb : ∀ i, b i = 0 ∨ b i = 1 := fun i => ha _
  have h : ∑ i, b i = ∑ i, μ i := (Equiv.sum_comp τ a).trans hs
  rw [count_positive _ hb, count_positive _ hu, Nat.cast_inj] at h
  refine ⟨τ, fun i => ?_⟩
  have hpos : 0 < b i ↔ 0 < μ i := by
    rw [← Tuple.lt_card_gt_iff_apply_gt_of_antitone (show Antitone b from Tuple.antitone_sortDesc a),
      ← Tuple.lt_card_gt_iff_apply_gt_of_antitone hμ, h]
  change b i = μ i
  specialize hu i
  specialize hb i
  omega

private theorem perm_bound {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (z : Sˣ) (μ a : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) (hτ : ∀ i, a (τ i) = μ i) :
    ∃ U : GL (Fin n) R, legDiagonal z a = map f U * legDiagonal z μ * map f U⁻¹ := by
  let U : GL (Fin n) R := ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix id τ,
    (1 : Matrix (Fin n) (Fin n) R).submatrix τ id,
    by rw [submatrix_mul_equiv, one_mul, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ id _ Function.bijective_id, one_mul, submatrix_one_equiv]⟩
  refine ⟨U, ?_⟩
  rw [map_inv, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  ext i j
  change (diagonal (fun k => (z ^ a k).val) * (map f U).val) i j =
    ((map f U).val * diagonal (fun k => (z ^ μ k).val)) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change _ * f ((1 : Matrix (Fin n) (Fin n) R) i (τ j)) =
    f ((1 : Matrix (Fin n) (Fin n) R) i (τ j)) * _
  rw [Matrix.one_apply]
  split
  · subst i
    rw [hτ, map_one, mul_one, one_mul]
  · rw [map_zero, mul_zero, zero_mul]

end Sorting

section Combine

variable {I : Type} [Fintype I] [DecidableEq I] {r : I → ℕ}
    {R S : Type} [CommRing R] [CommRing S]
    (e : (Σ i, Fin (r i)) ≃ Fin n)

private def joinGL (A : ∀ i, GL (Fin (r i)) R) : GL (Fin n) R where
  val := assemble e R fun i => (A i).val
  inv := assemble e R fun i => (A i)⁻¹.val
  val_inv := by
    rw [← map_mul, ← map_one (assemble e R)]
    exact congrArg _ (funext fun i => (A i).val_inv)
  inv_val := by
    rw [← map_mul, ← map_one (assemble e R)]
    exact congrArg _ (funext fun i => (A i).inv_val)

private theorem join_mul (A B : ∀ i, GL (Fin (r i)) R) :
    joinGL e A * joinGL e B = joinGL e (fun i => A i * B i) := by
  apply Units.ext
  exact (map_mul (assemble e R) (fun i => (A i).val) (fun i => (B i).val)).symm

private theorem join_map (f : R →+* S) (A : ∀ i, GL (Fin (r i)) R) :
    map f (joinGL e A) = joinGL e (fun i => map f (A i)) := by
  apply Units.ext
  exact assemble_map e f (map_zero f) (fun i => (A i).val)

private theorem join_diag (z : Rˣ) (μ : ∀ i, Fin (r i) → ℤ) :
    joinGL e (fun i => legDiagonal z (μ i)) =
      legDiagonal z (fun j => μ (e.symm j).1 (e.symm j).2) := by
  apply Units.ext
  exact assemble_diag e (fun i j => (z ^ μ i j).val)

private theorem join_bound (W : LegTest p) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ∀ i, Fin (r i) → ℤ) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ j, a (e.symm (τ j)).1 (e.symm (τ j)).2 = μ j)
    (A : ∀ i, GL (Fin (r i)) W.K) (U V : ∀ i, GL (Fin (r i)) W.R)
    (h : ∀ i, A i = map (algebraMap W.R W.K) (U i) * legDiagonal W.uniformizer (a i) *
      map (algebraMap W.R W.K) (V i)) :
    ∃ (b : Fin n → ℤ) (P Q : GL (Fin n) W.R), LegBound b μ ∧
      joinGL e A = map (algebraMap W.R W.K) P * legDiagonal W.uniformizer b *
        map (algebraMap W.R W.K) Q := by
  obtain ⟨T, ht⟩ := perm_bound (algebraMap W.R W.K) W.uniformizer μ
    (fun j => a (e.symm j).1 (e.symm j).2) τ hτ
  refine ⟨μ, joinGL e U * T, T⁻¹ * joinGL e V, LegBound.refl hμ, ?_⟩
  rw [funext h, ← join_mul, ← join_mul, join_diag, ht, ← join_map, ← join_map, map_mul, map_mul]
  simp only [mul_assoc]

end Combine

section Geometric

variable {I : Type} [Fintype I] [Nonempty I] {r : I → ℕ} {Y : LegCurve p}

-- All basic points may be evaluated at a single geometric test. The
-- surjectivity clause gives new frames after pulling back the sections.
private theorem simultaneousCharts (E : ∀ i, ShtukaDatum p (r i))
    (K : ∀ i, TateLevel p (r i)) (S : ∀ i, LocalShtukaSpace Y (E i) (K i))
    (h : ∀ i, ∃ Z : LegTest p, Z.Geometric ∧ Nonempty ((S i).sht.obj.obj (op Z))) :
    ∃ W : LegTest p, W.Geometric ∧ ∀ i, Nonempty (LocalShtukaChart Y (E i) W) := by
  classical
  have aux (s : Finset I) : ∃ W : LegTest p, W.Geometric ∧
      ∀ i ∈ s, Nonempty ((S i).sht.obj.obj (op W)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Z, hZ, _⟩ := h (Classical.arbitrary I)
      exact ⟨Z, hZ, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨X, _, hx⟩ := ih
      obtain ⟨Z, hZ, ⟨z⟩⟩ := h i
      obtain ⟨W, hW, ⟨f⟩, ⟨g⟩⟩ := commonGeometricLegTest X Z hZ
      refine ⟨W, hW, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨(S j).sht.obj.map g.arrow.op z⟩
      exact (hx j hj).map ((S j).sht.obj.map f.arrow.op)
  obtain ⟨W, hW, hw⟩ := aux Finset.univ
  refine ⟨W, hW, fun i => ?_⟩
  obtain ⟨z⟩ := hw i (Finset.mem_univ _)
  obtain ⟨x, _⟩ := (S i).geometric hW z
  exact ⟨x⟩

private theorem frobCoeff (Y : LegCurve p) (W : LegTest p) :
    (Y.φ W).toRingHom.comp (Y.coeff W) = (Y.coeff W).comp (σ).toRingHom := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors W₀)
  apply RingHom.ext
  intro x
  have hx : σ (algebraMap W₀ Q₀ x) = algebraMap W₀ Q₀ (WittVector.frobenius x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p κ) x
  change Y.φ W (Y.coeff W (algebraMap W₀ Q₀ x)) = Y.coeff W (σ (algebraMap W₀ Q₀ x))
  rw [hx, Y.frob]

private theorem changeChart (D : ShtukaDatum p n) (P B : GL (Fin n) Q₀)
    (h : D.b * map (σ).toRingHom P = P * B) {W : LegTest p}
    (β : GL (Fin n) (Y.M W)) (hf : map (Y.coeff W) B * map (Y.φ W).toRingHom β = β)
    (hb : BoundedModification (Z := W) (map (Y.expand W) β) D.μ) :
    Nonempty (LocalShtukaChart Y D W) := by
  refine ⟨⟨map (Y.coeff W) P * β, ?_, ?_⟩⟩
  · have hc : map (Y.φ W).toRingHom (map (Y.coeff W) P) =
        map (Y.coeff W) (map (σ).toRingHom P) := congrArg (fun f => GeneralLinearGroup.map f P) (frobCoeff Y W)
    rw [map_mul, hc, ← mul_assoc, ← map_mul, h, map_mul, mul_assoc, hf]
  · intro Z hZ f
    obtain ⟨a, U, V, ha, he⟩ := hb Z hZ f
    refine ⟨a, map (f.dR.comp W.unram) P * U, V, ha, ?_⟩
    have hs : f.punct.comp ((Y.expand W).comp (Y.coeff W)) =
        (algebraMap Z.R Z.K).comp (f.dR.comp W.unram) := by
      rw [Y.constants, ← RingHom.comp_assoc, f.square, RingHom.comp_assoc]
    have hm : map f.punct (map (Y.expand W) (map (Y.coeff W) P)) =
        map (algebraMap Z.R Z.K) (map (f.dR.comp W.unram) P) :=
      congrArg (fun k => GeneralLinearGroup.map k P) hs
    rw [map_mul, map_mul, hm, he, map_mul]
    simp only [mul_assoc]

variable [DecidableEq I] (e : (Σ i, Fin (r i)) ≃ Fin n)

private theorem joinCharts (D : ShtukaDatum p n) (E : ∀ i, ShtukaDatum p (r i))
    (hs : ∑ i, ∑ j, (E i).μ j = ∑ j, D.μ j)
    (hu : ∀ j, D.μ j = 0 ∨ D.μ j = 1)
    (ha : ∀ i j, (E i).μ j = 0 ∨ (E i).μ j = 1)
    (P : GL (Fin n) Q₀)
    (h : D.b * map (σ).toRingHom P = P * joinGL e (fun i => (E i).b))
    {W : LegTest p} (x : ∀ i, LocalShtukaChart Y (E i) W) :
    Nonempty (LocalShtukaChart Y D W) := by
  let g := fun x : (Σ i, Fin (r i)) => (E x.1).μ x.2
  let a : Fin n → ℤ := g ∘ e.symm
  have hsum : ∑ j, a j = ∑ j, D.μ j := by
    exact (Equiv.sum_comp e.symm g).trans ((Fintype.sum_sigma g).trans hs)
  obtain ⟨τ, hτ⟩ := sort_bound D.μ a D.dominant hu (fun j => ha _ _) hsum
  apply changeChart D _ _ h (joinGL e fun i => (x i).β)
  · rw [join_map, join_map, join_mul]
    exact congrArg (joinGL e) (funext fun i => (x i).descent)
  intro Z hZ f
  have hex (i) : ∃ U V : GL (Fin (r i)) Z.R,
      map f.punct (map (Y.expand W) (x i).β) =
        map (algebraMap Z.R Z.K) U * legDiagonal Z.uniformizer (E i).μ *
          map (algebraMap Z.R Z.K) V := by
    obtain ⟨b, U, V, hb, he⟩ := (x i).bound Z hZ f
    have hm : LegMinuscule (E i).μ :=
      ⟨(E i).dominant, 0, by simpa only [zero_add] using ha i⟩
    rw [hb.eq_minuscule hm] at he
    exact ⟨U, V, he⟩
  choose U V hUV using hex
  rw [join_map, join_map]
  exact join_bound e Z D.μ D.dominant (fun i => (E i).μ) τ hτ _ U V hUV

end Geometric

section Basic

private theorem assembleBasicPoints {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {r : I → ℕ} (e : (Σ i, Fin (r i)) ≃ Fin n) (Y : LegCurve p)
    (basic : ∀ (k : ℕ) (E : ShtukaDatum p k), (∀ j, E.μ j = 0 ∨ E.μ j = 1) →
      E.IsBasic → E.HasDegree (∑ j, E.μ j) →
      ∃ (K : TateLevel p k) (S : LocalShtukaSpace Y E K) (W : LegTest p),
        W.Geometric ∧ Nonempty (S.sht.obj.obj (op W)))
    (D : ShtukaDatum p n) (hu : ∀ i, D.μ i = 0 ∨ D.μ i = 1)
    (m : ℕ) (hm : 0 < m) (c : I → ℤ) (hc : ∀ i, -(m : ℤ) ≤ c i ∧ c i ≤ 0)
    (hsum : ∑ i, (r i : ℤ) * c i = -(∑ i, D.μ i) * m)
    (P B : GL (Fin n) Q₀) (hP : D.b * map (σ).toRingHom P = P * B)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) Q₀) (hB : B.val = assemble e Q₀ A)
    (hA : ∀ i, (move σ (A i))^[m] 1 = diagonal (fun _ => (p : Q₀) ^ c i)) :
    ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W) := by
  choose E hE hb hd ha hs using fun i => blockDegree (A i) hm (hc i) (hA i)
  choose K S Z hZ hz using fun i => basic _ (E i) (ha i) (hb i) (hd i)
  obtain ⟨W, hW, H⟩ := simultaneousCharts E K S (fun i => ⟨Z i, hZ i, hz i⟩)
  have he : B = joinGL e (fun i => (E i).b) :=
    Units.ext (hB.trans (congrArg (assemble e Q₀) (funext hE).symm))
  rw [he] at hP
  refine ⟨W, hW, joinCharts e D E ?_ hu ha P hP (fun i => (H i).some)⟩
  have h := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs i)).trans hsum
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h
  exact neg_injective (mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) h)

/-- Paper: Complete IV.2.9.1, p. 438. For a zero-one bound and a nonbasic
isocrystal with slopes in [−1,0] of the required total, basic points suffice.
Group the basis vectors by their exponents, take the direct sum on a common
geometric test, then permute the elementary divisors into dominant order. -/
public theorem minusculeChartOfBasicPoints (Y : LegCurve p)
    (basic : ∀ (k : ℕ) (E : ShtukaDatum p k), (∀ j, E.μ j = 0 ∨ E.μ j = 1) →
      E.IsBasic → E.HasDegree (∑ j, E.μ j) →
      ∃ (K : TateLevel p k) (S : LocalShtukaSpace Y E K) (W : LegTest p),
        W.Geometric ∧ Nonempty (S.sht.obj.obj (op W)))
    (D : ShtukaDatum p n) (hD : ¬ D.IsBasic) (hu : ∀ i, D.μ i = 0 ∨ D.μ i = 1)
    (m : ℕ) (hm : 0 < m) (a : Fin n → ℤ) (ha : ∀ i, -(m : ℤ) ≤ a i ∧ a i ≤ 0)
    (hs : ∑ i, a i = -(∑ i, D.μ i) * m)
    (b : Module.Basis (Fin n) Q₀ (Fin n → Q₀))
    (hb : ∀ i, (fun x : Fin n → Q₀ =>
      (GeneralLinearGroup.toLin D.b).toLinearEquiv (σ ∘ x))^[m] (b i) =
        (p : Q₀) ^ a i • b i) :
    ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W) := by
  classical
  have hn : Nonempty (Fin n) := by
    by_contra! he
    exact hD ⟨m, hm, 0, b, fun i => isEmptyElim i⟩
  let I := Set.range a
  let u : Fin n → I := Set.rangeFactorization a
  let r (i : I) := Fintype.card {j // u j = i}
  let e : (Σ i, Fin (r i)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {j // u j = i}).symm).trans
      (Equiv.sigmaFiberEquiv u)
  have he (i : I) (j : Fin (r i)) : a (e ⟨i,j⟩) = i.val :=
    congrArg Subtype.val (((Fintype.equivFin {j // u j = i}).symm j).property)
  obtain ⟨P, B, hP, hB⟩ := diagBasis D.b m a b hb
  obtain ⟨A, hA, hs'⟩ := blocks_of_iterate e B.val hB Subtype.val Subtype.val_injective he
  refine assembleBasicPoints e Y basic D hu m hm Subtype.val ?_ ?_ P B hP A hA hs'
  · rintro ⟨_, j, rfl⟩
    exact ha j
  · rw [← hs, ← Equiv.sum_comp e, Fintype.sum_sigma]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Basic

section Necessity

private theorem prodPower {G : Type} [CommGroupWithZero G] {x : G} (hx : x ≠ 0)
    (a : Fin n → ℤ) : ∏ i, x ^ a i = x ^ ∑ i, a i := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add₀ hx]

private theorem degreeOfSum (D : ShtukaDatum p n) (P B : GL (Fin n) Q₀)
    (hP : D.b * map (σ).toRingHom P = P * B) {m : ℕ} (hm : 0 < m) {a : Fin n → ℤ}
    (hB : (move σ B.val)^[m] 1 = diagonal (fun j => (p : Q₀) ^ a j))
    (hs : ∑ i, a i = -(∑ i, D.μ i) * m) : D.HasDegree (∑ i, D.μ i) := by
  have h := congrArg (fun A : GL (Fin n) Q₀ => v₀ A.val.det) hP
  change v₀ (D.b.val * (σ).mapMatrix P.val).det = v₀ (P.val * B.val).det at h
  rw [Matrix.det_mul, Matrix.det_mul, ← RingEquiv.map_det, map_mul, map_mul,
    frobVal, mul_comm] at h
  have hv := mul_left_cancel₀ ((map_ne_zero v₀).mpr (GeneralLinearGroup.det_ne_zero P)) h
  obtain ⟨d, u, hu, hd⟩ := ordWitness D.b.val.det (GeneralLinearGroup.det_ne_zero D.b)
  have ht := move_val B.val m
  rw [hB, Matrix.det_diagonal, prodPower (WittVector.FractionRing.p_ne_zero p κ), hs,
    map_zpow₀, ← hv, hd] at ht
  have hdm : -(∑ i, D.μ i) * m = d * m := by
    apply valPower (p := p)
    dsimp only
    rw [_root_.zpow_mul _ d, zpow_natCast, ht]
  refine ⟨u, ?_⟩
  rw [mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) hdm]
  exact hu

variable {Y : LegCurve p} {W : LegTest p}

private theorem normFrame (B : GL (Fin n) Q₀) (C : GL (Fin n) (Y.M W))
    (h : map (Y.coeff W) B * map (Y.φ W).toRingHom C = C) (k : ℕ) :
    ∃ N : GL (Fin n) Q₀, N.val = (move σ B.val)^[k] 1 ∧
      map (Y.coeff W) N * map (Y.φ W ^ k).toRingHom C = C := by
  induction k with
  | zero =>
    refine ⟨1, rfl, ?_⟩
    rw [map_one, one_mul, pow_zero]
    rfl
  | succ k ih =>
    obtain ⟨N, hN, hn⟩ := ih
    refine ⟨B * map (σ).toRingHom N, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', ← hN]
      rfl
    have hcoeff : map (Y.coeff W) (map (σ).toRingHom N) =
        map (Y.φ W).toRingHom (map (Y.coeff W) N) :=
      congrArg (fun f => GeneralLinearGroup.map f N) (frobCoeff Y W).symm
    have hf : map (Y.φ W ^ (k + 1)).toRingHom C =
        map (Y.φ W).toRingHom (map (Y.φ W ^ k).toRingHom C) := by
      rw [pow_succ']
      rfl
    rw [map_mul, hcoeff, hf, mul_assoc, ← map_mul, hn, h]

private theorem chartInBasis (D : ShtukaDatum p n) (x : LocalShtukaChart Y D W)
    (P B : GL (Fin n) Q₀) (hP : D.b * map (σ).toRingHom P = P * B) :
    ∃ C : GL (Fin n) (Y.M W), map (Y.coeff W) B * map (Y.φ W).toRingHom C = C ∧
      map (Y.expand W) C = map (algebraMap W.R W.K) (map W.unram P⁻¹) * map (Y.expand W) x.β := by
  refine ⟨map (Y.coeff W) P⁻¹ * x.β, ?_, ?_⟩
  · have hcoeff : map (Y.φ W).toRingHom (map (Y.coeff W) P⁻¹) =
        map (Y.coeff W) (map (σ).toRingHom P⁻¹) :=
      congrArg (fun f => GeneralLinearGroup.map f P⁻¹) (frobCoeff Y W)
    have he : B * map (σ).toRingHom P⁻¹ = P⁻¹ * D.b := by
      rw [map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hP, mul_inv_cancel_right]
    rw [map_mul, hcoeff, ← mul_assoc, ← map_mul, he, map_mul, mul_assoc, x.descent]
  · rw [map_mul]
    exact congrArg (fun f => GeneralLinearGroup.map f P⁻¹ * GeneralLinearGroup.map (Y.expand W) x.β) (Y.constants W)


private theorem det_leg {R : Type} [CommRing R] (z : Rˣ) (a : Fin n → ℤ) :
    (legDiagonal z a).det = z ^ ∑ i, a i := by
  have h : ∏ i, z ^ a i = z ^ ∑ i, a i := by
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add]
  apply Units.ext
  change (diagonal fun i => (z ^ a i).val).det = _
  rw [Matrix.det_diagonal, ← h, Units.coe_prod]

private theorem leg_inv {R : Type} [CommRing R] (z : Rˣ) (a : Fin n → ℤ) :
    (legDiagonal z a)⁻¹ = legDiagonal z (fun i => -(a i)) := by
  apply Units.ext
  change diagonal (fun i => (z ^ a i)⁻¹.val) = diagonal _
  simp only [_root_.zpow_neg]

-- A lower bound on the Laurent order of every entry is preserved by
-- multiplication on either side by integral matrices.
private theorem entry_order {R K : Type} [CommRing R] [CommRing K] (q : R →+* K)
    (t : R) (z : Kˣ) (hz : z.val = q t) (U V : GL (Fin n) R)
    (a : Fin n → ℤ) (l : ℤ) (h : ∀ i, a i = l ∨ a i = l + 1) (i j : Fin n) :
    ∃ y : R, (map q U * legDiagonal z a * map q V).val i j = (z ^ l).val * q y := by
  have hh (k) : ∃ b : R, (z ^ a k).val = (z ^ l).val * q b := by
    rcases h k with hk | hk
    · exact ⟨1, by rw [hk, map_one, mul_one]⟩
    · exact ⟨t, by rw [hk, _root_.zpow_add, zpow_one, Units.val_mul, hz]⟩
  choose b hb using hh
  refine ⟨∑ k, U.val i k * b k * V.val k j, ?_⟩
  change (U.val.map q * diagonal (fun k => (z ^ a k).val) * V.val.map q) i j = _
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, hb, map_mul, map_mul]
  ac_rfl

private theorem det_order {R K : Type} [CommRing R] [CommRing K] (q : R →+* K)
    (z : Kˣ) (U V : GL (Fin n) R) (a : Fin n → ℤ) :
    ∃ y : R, (map q U * legDiagonal z a * map q V).det.val =
      (z ^ ∑ i, a i).val * q y := by
  refine ⟨U.det.val * V.det.val, ?_⟩
  rw [map_mul, map_mul, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, det_leg, map_mul,
    Units.val_mul, Units.val_mul]
  change q U.det.val * _ * q V.det.val = _
  ac_rfl

private theorem orbitPosition (D : ShtukaDatum p n) (x : LocalShtukaChart Y D W)
    (hW : W.Geometric) (hu : ∀ i, D.μ i = 0 ∨ D.μ i = 1)
    (B : GL (Fin n) Q₀) (C : GL (Fin n) (Y.M W))
    (h : map (Y.coeff W) B * map (Y.φ W).toRingHom C = C)
    (U : GL (Fin n) W.R)
    (hC : map (Y.expand W) C = map (algebraMap W.R W.K) U * map (Y.expand W) x.β) (k : ℕ) :
    ∃ L R : GL (Fin n) W.R, map (Y.expand W) (map (Y.φ W ^ k).toRingHom C) =
      map (algebraMap W.R W.K) L * legDiagonal W.uniformizer D.μ * map (algebraMap W.R W.K) R := by
  obtain ⟨N, _, hn⟩ := normFrame B C h k
  obtain ⟨a, L, R, ha, he⟩ := x.bound W hW (𝟙 W)
  change map (Y.expand W) x.β = _ at he
  rw [ha.eq_minuscule ⟨D.dominant, 0, by simpa only [zero_add] using hu⟩] at he
  refine ⟨map W.unram N⁻¹ * U * L, R, ?_⟩
  have hc : map (Y.expand W) (map (Y.coeff W) N⁻¹) =
      map (algebraMap W.R W.K) (map W.unram N⁻¹) :=
    congrArg (fun f => GeneralLinearGroup.map f N⁻¹) (Y.constants W)
  rw [eq_inv_mul_iff_mul_eq.mpr hn, ← map_inv, map_mul, hc, hC, he, map_mul, map_mul]
  simp only [mul_assoc]


private def positioned (C : GL (Fin n) (Y.M W)) (μ : Fin n → ℤ) : Prop :=
  ∀ k : ℕ, ∃ L R : GL (Fin n) W.R, map (Y.expand W) (map (Y.φ W ^ k).toRingHom C) =
    map (algebraMap W.R W.K) L * legDiagonal W.uniformizer μ * map (algebraMap W.R W.K) R

private theorem inv_positioned {C : GL (Fin n) (Y.M W)} {μ : Fin n → ℤ}
    (h : positioned (Y := Y) (W := W) C μ) : positioned (Y := Y) (W := W) C⁻¹ (fun i => -μ i) := by
  intro k
  obtain ⟨L, R, he⟩ := h k
  refine ⟨R⁻¹, L⁻¹, ?_⟩
  rw [map_inv, map_inv, he, _root_.mul_inv_rev, _root_.mul_inv_rev, leg_inv, map_inv, map_inv, mul_assoc]

private theorem orderTests {C : GL (Fin n) (Y.M W)} {μ : Fin n → ℤ} {l : ℤ}
    (h : positioned (Y := Y) (W := W) C μ)
    (hu : ∀ i, μ i = l ∨ μ i = l + 1) :
    (∀ i j (k : ℕ), ∃ y : W.R, Y.expand W ((Y.φ W ^ k) (C.val i j)) =
      (W.uniformizer ^ l).val * algebraMap W.R W.K y) ∧
    (∀ k : ℕ, ∃ y : W.R, Y.expand W ((Y.φ W ^ k) C.det.val) =
      (W.uniformizer ^ ∑ i, μ i).val * algebraMap W.R W.K y) := by
  constructor
  · intro i j k
    obtain ⟨L, R, he⟩ := h k
    have hd := entry_order (algebraMap W.R W.K) (W.inc W.ξ) W.uniformizer rfl L R μ l hu i j
    rw [← he] at hd
    exact hd
  · intro k
    obtain ⟨L, R, he⟩ := h k
    have hd := det_order (algebraMap W.R W.K) W.uniformizer L R μ
    rw [← he, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det] at hd
    exact hd

private theorem nonzeroPair {R : Type} [CommRing R] [Nontrivial R]
    (C : GL (Fin n) R) (i : Fin n) :
    ∃ j, C.val i j ≠ 0 ∧ C⁻¹.val j i ≠ 0 := by
  by_contra! h
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) R => A i i) C.val_inv
  change (C.val * C⁻¹.val) i i = (1 : Matrix (Fin n) (Fin n) R) i i at he
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
  refine one_ne_zero (he.symm.trans (Finset.sum_eq_zero fun j _ => ?_))
  by_cases hz : C.val i j = 0
  · rw [hz, zero_mul]
  rw [h j hz, mul_zero]

-- The two weights at a fixed slope have opposite signs. The same
-- computation on the determinant gives the sum over all exponents.
private theorem frameWeights (C : GL (Fin n) (Y.M W)) (m : ℕ) (a : Fin n → ℤ)
    (N : GL (Fin n) Q₀) (hN : N.val = diagonal (fun i => (p : Q₀) ^ a i))
    (h : map (Y.coeff W) N * map (Y.φ W ^ m).toRingHom C = C) :
    (∀ i j, (Y.φ W ^ m) (C.val i j) = Y.coeff W ((p : Q₀) ^ (-a i)) * C.val i j) ∧
    (∀ i j, (Y.φ W ^ m) (C⁻¹.val j i) = Y.coeff W ((p : Q₀) ^ a i) * C⁻¹.val j i) ∧
    (Y.φ W ^ m) C.det.val = Y.coeff W ((p : Q₀) ^ (-(∑ i, a i))) * C.det.val ∧
    (Y.φ W ^ m) C⁻¹.det.val = Y.coeff W ((p : Q₀) ^ (∑ i, a i)) * C⁻¹.det.val := by
  let t : Q₀ˣ := Units.mk0 _ (WittVector.FractionRing.p_ne_zero p κ)
  have hn : N = legDiagonal t a := by
    apply Units.ext
    rw [hN]
    change _ = diagonal (fun i => (t ^ a i).val)
    simp only [Units.val_zpow_eq_zpow_val, t, Units.val_mk0]
  have hf := eq_inv_mul_iff_mul_eq.mpr h
  rw [← map_inv] at hf
  have hg : map (Y.φ W ^ m).toRingHom C⁻¹ = C⁻¹ * map (Y.coeff W) N := by
    rw [map_inv, hf, _root_.mul_inv_rev, ← map_inv, inv_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have e := congrArg (fun A : GL (Fin n) (Y.M W) => A.val i j) hf
    change (Y.φ W ^ m) (C.val i j) = (N⁻¹.val.map (Y.coeff W) * C.val) i j at e
    rw [hn, leg_inv] at e
    change _ = ((diagonal (fun i => (t ^ (-a i)).val)).map (Y.coeff W) * C.val) i j at e
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul,
      Units.val_zpow_eq_zpow_val] at e
    exact e
  · intro i j
    have e := congrArg (fun A : GL (Fin n) (Y.M W) => A.val j i) hg
    change (Y.φ W ^ m) (C⁻¹.val j i) = (C⁻¹.val * N.val.map (Y.coeff W)) j i at e
    rw [hN, Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal, mul_comm] at e
    exact e
  · have e := congrArg GeneralLinearGroup.det hf
    rw [GeneralLinearGroup.map_det, map_mul, GeneralLinearGroup.map_det, map_inv, hn, det_leg,
      ← _root_.zpow_neg] at e
    refine (congrArg Units.val e).trans ?_
    change Y.coeff W ((t ^ _).val) * _ = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  · have e := congrArg GeneralLinearGroup.det hg
    rw [GeneralLinearGroup.map_det, map_mul, GeneralLinearGroup.map_det, hn, det_leg, mul_comm] at e
    refine (congrArg Units.val e).trans ?_
    change Y.coeff W ((t ^ _).val) * _ = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl

-- Apply the order bound with l = 0 on C and l = −1 on the inverse.
-- On the determinant the two opposite inequalities force equality.
private theorem necessaryNumeric [Nontrivial (Y.M W)]
    (weight : ∀ (x : Y.M W), x ≠ 0 → ∀ (m : ℕ), 0 < m → ∀ (a l : ℤ),
      (Y.φ W ^ m) x = Y.coeff W ((p : Q₀) ^ a) * x →
      (∀ k : ℕ, ∃ y : W.R, Y.expand W ((Y.φ W ^ k) x) =
        (W.uniformizer ^ l).val * algebraMap W.R W.K y) → l * m ≤ a)
    (C : GL (Fin n) (Y.M W)) (m : ℕ) (hm : 0 < m) (a μ : Fin n → ℤ)
    (hu : ∀ i, μ i = 0 ∨ μ i = 1)
    (hc : positioned (Y := Y) (W := W) C μ)
    (N : GL (Fin n) Q₀) (hN : N.val = diagonal (fun i => (p : Q₀) ^ a i))
    (h : map (Y.coeff W) N * map (Y.φ W ^ m).toRingHom C = C) :
    (∀ i, -(m : ℤ) ≤ a i ∧ a i ≤ 0) ∧ ∑ i, a i = -(∑ i, μ i) * m := by
  obtain ⟨w₁, w₂, w₃, w₄⟩ := frameWeights C m a N hN h
  obtain ⟨o₁, o₃⟩ := orderTests hc (l := 0) (by simpa only [zero_add] using hu)
  obtain ⟨o₂, o₄⟩ := orderTests (inv_positioned hc) (l := -1) (by
    intro i
    specialize hu i
    omega)
  constructor
  · intro i
    obtain ⟨j, hj, hj'⟩ := nonzeroPair C i
    have hi := weight _ hj m hm _ _ (w₁ i j) (o₁ i j)
    have hi' := weight _ hj' m hm _ _ (w₂ i j) (o₂ j i)
    rw [zero_mul] at hi
    rw [neg_one_mul] at hi'
    omega
  · have hl := weight _ C.det.ne_zero m hm _ _ w₃ o₃
    have hr := weight _ C⁻¹.det.ne_zero m hm _ _ w₄ o₄
    rw [Finset.sum_neg_distrib, neg_mul] at hr
    rw [neg_mul]
    omega

/-- Paper: Complete IV.2.9.1, p. 438. Apply the scalar vanishing-order
estimate to the rows of the frame, the columns of its inverse and both
determinants. In a basis adapted to Frobenius this bounds each exponent
and determines their sum and the valuation of the determinant. -/
public theorem minusculeOrdersOfChart
    (vanish : ∀ z : Y.M W, Y.φ W z = z → ∀ v : W.R,
      Y.expand W z = W.uniformizer.val * algebraMap W.R W.K v → z = 0)
    {D : ShtukaDatum p n} (x : LocalShtukaChart Y D W)
    (hW : W.Geometric) (hu : ∀ i, D.μ i = 0 ∨ D.μ i = 1)
    (m : ℕ) (hm : 0 < m) (a : Fin n → ℤ)
    (b : Module.Basis (Fin n) Q₀ (Fin n → Q₀))
    (hb : ∀ i, (fun x : Fin n → Q₀ =>
      (GeneralLinearGroup.toLin D.b).toLinearEquiv (σ ∘ x))^[m] (b i) =
        (p : Q₀) ^ a i • b i) :
    D.HasDegree (∑ i, D.μ i) ∧ (∀ i, -(m : ℤ) ≤ a i ∧ a i ≤ 0) ∧
      ∑ i, a i = -(∑ i, D.μ i) * m := by
  have := geometricMeromorphicDomain Y W hW
  obtain ⟨P, B, hP, hB⟩ := diagBasis D.b m a b hb
  obtain ⟨C, hf, hc⟩ := chartInBasis D x P B hP
  obtain ⟨N, hN, hn⟩ := normFrame B C hf m
  have ho := orbitPosition D x hW hu B C hf _ hc
  have hs := necessaryNumeric (geometricLegWeight Y W hW vanish) C m hm a D.μ hu ho N
    (hN.trans hB) hn
  exact ⟨degreeOfSum D P B hP hm hB hs.2, hs⟩

end Necessity

end Masullo.PartIV.Shtukas
