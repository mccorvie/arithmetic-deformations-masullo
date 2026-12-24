module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorIteration
import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorJets_Imports

/-! Reindexing and uniqueness from last-position derivatives on the completed
framed diagonal, Complete Lemma I.3.4.2.3. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

section Positions
variable {n m k : ℕ}

theorem blocks_comp (θ : Fin (n+1) → Fin (m+1)) (τ : Fin (m+1) → Fin (k+1))
    (u : Fin (n+1) → Fin (k+1)) (h : ∀ j, τ (θ j) = u j) (x : B(F,n)) :
    F.reindexBlocks τ (F.reindexBlocks θ x) = F.reindexBlocks u x := by
  refine RingHom.congr_fun (powerEndpoint_ext
    ((F.reindexBlocks τ).comp (F.reindexBlocks θ)) (F.reindexBlocks u) ?_ ?_ ?_) x
  · exact fun s r => ⟨s,r,fun _ _ e =>
      ⟨F.reindexBlocks_congr τ s r (F.reindexBlocks_congr θ s r e),
        F.reindexBlocks_congr u s r e⟩⟩
  · intro j f
    rw [RingHom.comp_apply, reindexBlocks_endpoint, reindexBlocks_endpoint, h,
      reindexBlocks_endpoint]
  · rw [← F.powerEndpoint_X ⦋n⦌ 0, RingHom.comp_apply, reindexBlocks_endpoint,
      reindexBlocks_endpoint, powerEndpoint_X]

theorem blocks_id (x : B(F,n)) : F.reindexBlocks id x = x := by
  refine RingHom.congr_fun (powerEndpoint_ext (F.reindexBlocks id) (RingHom.id _) ?_ ?_ ?_) x
  · exact fun s r => ⟨s,r,fun _ _ h => ⟨F.reindexBlocks_congr _ _ _ h,h⟩⟩
  · exact F.reindexBlocks_endpoint id
  · rw [← F.powerEndpoint_X ⦋n⦌ 0, reindexBlocks_endpoint, powerEndpoint_X, powerEndpoint_X]

private theorem shift_congr (i : Fin F.dim) (s r : ℕ+) {x y : B(F,n+1)}
    (e : F.completedProj ⦋n+1⦌ s (r+1) x = F.completedProj ⦋n+1⦌ s (r+1) y) :
    F.completedProj ⦋n+1⦌ s r (lastShift n i x) =
    F.completedProj ⦋n+1⦌ s r (lastShift n i y) := by
  have hr : r ≤ r+1 := by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right ..
  have h := congrArg (F.levelTransition ⦋n+1⦌ (le_refl s) hr) e
  have tr (z : B(F,n+1)) := F.completedProj_transition ⦋n+1⦌ (le_refl s) hr z
  have h := (tr x).symm.trans (h.trans (tr y))
  simp only [lastShift_apply, map_add, map_mul, h, lastD_congr n i s r e]

private theorem shift_blocks (i : Fin F.dim) (θ : Fin (n+1+1) → Fin (m+1+1))
    (h : ∀ j, θ j = Fin.last (m+1) ↔ j = Fin.last (n+1)) :
    (lastShift m i).comp (F.reindexBlocks θ) = (F.reindexBlocks θ).comp (lastShift n i) := by
  apply powerEndpoint_ext
  · exact fun s r => ⟨s,r+1, fun _ _ e =>
      ⟨shift_congr i s r (F.reindexBlocks_congr _ _ _ e),
        F.reindexBlocks_congr _ s r (shift_congr i s r e)⟩⟩
  · intro j f
    rw [RingHom.comp_apply, RingHom.comp_apply, reindexBlocks_endpoint]
    by_cases hj : j = Fin.last (n+1)
    · have hs (k : ℕ) (f : A(F)) :
          lastShift k i (F.powerEndpoint ⦋k+1⦌ (Fin.last (k+1)) f) =
          F.powerEndpoint ⦋k+1⦌ (Fin.last (k+1)) (F.shift i f) := by
        simpa only [pLast_apply] using lastShift_endpoint k i f
      rw [(h j).mpr hj, hj, hs, hs, reindexBlocks_endpoint, (h _).mpr rfl]
    rw [lastShift_apply, lastD_previous _ _ _ (mt (h j).mp hj), mul_zero, add_zero,
      lastShift_apply, lastD_previous _ _ _ hj, mul_zero, add_zero, reindexBlocks_endpoint]
  · rw [← F.powerEndpoint_X ⦋n+1⦌ 0, RingHom.comp_apply, reindexBlocks_endpoint,
      powerEndpoint_X, ← powerAnchor_X, lastShift_apply, lastD_anchor, mul_zero, add_zero]

/-- The Jackson operator commutes with a substitution having just one preimage
of the last position, namely the last position of the source. -/
theorem diff_blocks (i : Fin F.dim) (θ : Fin (n+1+1) → Fin (m+1+1))
    (h : ∀ j, θ j = Fin.last (m+1) ↔ j = Fin.last (n+1)) (x : B(F,n+1)) :
    lastD m i (F.reindexBlocks θ x) = F.reindexBlocks θ (lastD n i x) := by
  have e := RingHom.congr_fun (shift_blocks i θ h) x
  have ep : F.reindexBlocks θ (F.completedDiagonalParameter ⦋n+1⦌) =
      F.completedDiagonalParameter ⦋m+1⦌ := by
    rw [← F.powerEndpoint_X ⦋n+1⦌ 0, reindexBlocks_endpoint, powerEndpoint_X]
  simp only [RingHom.comp_apply, lastShift_apply, map_add, map_mul, ep, pLast_apply,
    reindexBlocks_endpoint, (h _).mpr rfl, add_right_inj, mul_assoc] at e
  rw [← powerAnchor_X] at e
  exact F.endpoint_regular _ i (powerAnchor_regular _ (fun _ _ e => PowerSeries.X_mul_cancel e) e)

end Positions

section Collapse
open PowerSeries
local notation "S" => Polynomial ℤ
local notation "Z(" e ")" => MvPolynomial (Fin e) ℤ

private theorem endpoint_point (n : ℕ) (j : Fin (n+1)) (k : Fin F.dim) :
    F.powerEndpoint ⦋n⦌ j (F.x k) = F.completedPolynomial ⦋n⦌ (polyPoint F.dim ⦋n⦌ j k) := by
  rw [x_def, powerEndpoint_C, completedEndpoint_coordinate]

-- As for the last-position derivative, clear denominators *before* projecting.
private theorem series_regular {R : Type} [CommRing R] (f : PowerSeries R)
    (hf : IsLeftRegular (constantCoeff f)) : IsLeftRegular f := by
  have hpow (n : ℕ) (g : PowerSeries R) (hg : f * g = 0) : X^n ∣ g := by
    induction n generalizing g with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hz : constantCoeff g = 0 := hf (by
        dsimp only
        rw [← map_mul, hg, map_zero, mul_zero])
      obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hz
      rw [mul_left_comm] at hg
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih g (X_mul_cancel (hg.trans (mul_zero X).symm)))
  intro x y hxy
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hpow (n+1) _ (by rw [mul_sub, show f*x = f*y from hxy, sub_self]))
    n (Nat.lt_succ_self _)

private theorem nat_regular (n : ℕ) (hn : 0 < n) : IsLeftRegular (n : F.R.obj) := by
  have hc := F.etale
  algebraize [F.coord]
  have hreg : IsSMulRegular Z(F.dim) (n : Z(F.dim)) :=
    fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
  have hr : IsSMulRegular F.R.obj (algebraMap Z(F.dim) F.R.obj n) := hreg.of_flat
  rw [map_natCast] at hr
  exact hr

private def qEval (F : Frame) : S →+* A(F) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + X)

private theorem qEval_X : qEval F Polynomial.X = 1 + X := Polynomial.eval₂_X _ _

private theorem qEval_trunc (s : ℕ+) (x : S) :
    F.truncSeries s (qEval F x) = F.evalQ s x := by
  suffices e : (F.truncSeries s).comp (qEval F) = F.evalQ s from RingHom.congr_fun e x
  refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, qEval_X, evalQ_X, map_add, map_one, ← Polynomial.coe_X,
    truncSeries_coe, hₛ]

private theorem d_regular (n : ℕ) : IsLeftRegular (qEval F (d n)) := by
  apply series_regular
  rw [d_eq_prod, map_prod, map_prod]
  apply IsLeftRegular.prod
  intro i _
  simp only [qInt_eq_sum, map_sum, map_pow, qEval_X, map_add, map_one, constantCoeff_X,
    add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact nat_regular _ (Nat.succ_pos _)

private def weightFactor (F : Frame) (n : ℕ) (ν : Fin n → I(F)) : A(F) :=
  qEval F (∏ j, ∏ i, d (ν j i))

/-- Clearing the q-factorials is valid before projecting to finite precision. -/
private theorem gamma_clear {n : ℕ} (ν : Fin n → I(F)) :
    F.powerAnchor ⦋n⦌ (weightFactor F n ν) * F.Gamma ⦋n⦌ ν =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (F.powerEndpoint ⦋n⦌ j.succ (F.x i) -
          (1 + F.completedDiagonalParameter ⦋n⦌) ^ k * F.powerAnchor ⦋n⦌ (F.x i)) := by
  apply F.completed_ext
  intro s r
  have hq : F.completedProj ⦋n⦌ s r (1 + F.completedDiagonalParameter ⦋n⦌) =
      F.levelScalar ⦋n⦌ s r Polynomial.X := by
    rw [← p₀_evalQ, evalQ_X, ← powerAnchor_X, map_add, map_add, map_one, map_one,
      powerAnchor_proj, ← Polynomial.coe_X, truncSeries_coe, hₛ]
  rw [map_mul, gamma_proj, powerAnchor_proj, weightFactor, qEval_trunc, p₀_evalQ,
    gammaLevel_factorial]
  simp only [map_prod, map_sub, map_mul, map_pow, hq, ← powerEndpoint_zero, endpoint_point,
    completedPolynomial_proj]

private def fold₀ : Fin 3 → Fin 2 := ![0,1,0]

private theorem fold_anchor (f : A(F)) :
    F.reindexBlocks fold₀ (F.powerAnchor ⦋2⦌ f) = F.powerAnchor ⦋1⦌ f := by
  rw [← powerEndpoint_zero, reindexBlocks_endpoint, show fold₀ 0 = 0 from rfl,
    powerEndpoint_zero]

private theorem fold_gamma (ν : Fin 2 → I(F)) :
    F.reindexBlocks fold₀ (F.Gamma ⦋2⦌ ν) =
      if ν 1 = 0 then F.Gamma ⦋1⦌ (fun _ => ν 0) else 0 := by
  have reg : IsLeftRegular (F.powerAnchor ⦋1⦌ (weightFactor F 2 ν)) := by
    apply powerAnchor_regular
    simp only [weightFactor, map_prod]
    exact IsLeftRegular.prod fun _ _ => IsLeftRegular.prod fun _ _ => d_regular _
  have ht := congrArg (F.reindexBlocks fold₀) (gamma_clear ν)
  rw [map_mul, fold_anchor] at ht
  apply reg
  dsimp only
  rw [ht]
  split
  next h =>
    have hw : weightFactor F 2 ν = weightFactor F 1 (fun _ => ν 0) := by
      simp only [weightFactor, Fin.prod_univ_two, Fin.prod_univ_one, h, Pi.zero_apply,
        d_zero, Finset.prod_const_one, mul_one]
    rw [hw, gamma_clear, Fin.prod_univ_two, Fin.prod_univ_one, h]
    have hh : F.reindexBlocks fold₀ (F.completedDiagonalParameter ⦋2⦌) =
        F.completedDiagonalParameter ⦋1⦌ := by rw [← powerAnchor_X, fold_anchor, powerAnchor_X]
    simp only [Pi.zero_apply, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one,
      mul_one, map_prod, map_sub, map_mul, map_pow, map_add, map_one, hh, fold_anchor,
      reindexBlocks_endpoint, show fold₀ (0 : Fin 2).succ = (0 : Fin 1).succ from rfl]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, ν 1 i ≠ 0 := by
      by_contra! e
      exact h (funext e)
    rw [mul_zero, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi)) ?_
    rw [pow_zero, one_mul, map_sub, fold_anchor, reindexBlocks_endpoint,
      show fold₀ (1 : Fin 2).succ = 0 from rfl, powerEndpoint_zero, sub_self]

private theorem fold_coeff (x : B(F,2)) (ν : Fin 2 → I(F)) (hz : ν 1 = 0) (s r : ℕ+) :
    F.newtonLevel ⦋1⦌ s r (F.completedProj ⦋1⦌ s r (F.reindexBlocks fold₀ x)) (fun _ => ν 0) =
      Ideal.Quotient.mk _ (F.truncSeries s (F.taylorCoeff 2 x ν)) := by
  classical
  obtain ⟨L,hL⟩ := (sums_taylorCoeff 2 x).proj s r
  rw [← F.reindexBlocks_congr _ s r (hL (insert ν L) (Finset.subset_insert _ _)),
    map_sum, map_sum, map_sum, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem ν (Finset.mem_insert_self ..)]
  · rw [map_mul, fold_anchor, fold_gamma, ite_eq_left hz, map_mul, powerAnchor_proj,
      gamma_proj, newtonLevel_term, DFinsupp.single_eq_same]
  · intro μ _ hn
    rw [map_mul, fold_anchor, fold_gamma]
    split
    next h =>
      rw [map_mul, powerAnchor_proj, gamma_proj, newtonLevel_term]
      apply DFinsupp.single_eq_of_ne
      intro e
      apply hn
      funext j
      exact Fin.cases (congrFun e 0).symm (fun k => by
        rw [Subsingleton.elim k 0]; exact h.trans hz.symm) j
    next => rw [mul_zero, map_zero, map_zero]; rfl

private theorem collapse_coeff {x y : B(F,2)}
    (h : F.reindexBlocks fold₀ x = F.reindexBlocks fold₀ y)
    (ν : Fin 2 → I(F)) (hz : ν 1 = 0) :
    F.taylorCoeff 2 x ν = F.taylorCoeff 2 y ν := by
  ext k
  let s : ℕ+ := ⟨k+1,Nat.succ_pos _⟩
  let r : ℕ+ := ⟨wt (fun _ : Fin 1 => ν 0) + s.val, by exact Nat.add_pos_right _ s.pos⟩
  have he := fold_coeff x ν hz s r
  rw [h, fold_coeff y ν hz, Ideal.Quotient.eq, coeffIdeal_eq_bot _ _ _ _ _ (le_refl _),
    Ideal.mem_bot, sub_eq_zero] at he
  exact ((F.truncSeries_eq_iff s _ _).mp he k (Nat.lt_succ_self k)).symm

end Collapse

/-- Induct on the number of differentiations at the last position. -/
theorem row_induction {n : ℕ} {P : (Fin (n+1) → I(F)) → Prop}
    (zero : ∀ ν, ν (Fin.last n) = 0 → P ν)
    (step : ∀ i ν, P ν → P (lastSucc i ν)) (ν : Fin (n+1) → I(F)) : P ν := by
  by_cases hz : ν (Fin.last n) = 0
  · exact zero ν hz
  obtain ⟨i,hi⟩ : ∃ i, ν (Fin.last n) i ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  have hν := lastSucc_lastPred (F := F) i ν hi
  rw [← hν]
  exact step i _ (row_induction zero step (lastPred ν i))
termination_by ∑ i, ν (Fin.last n) i
decreasing_by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · simp only [lastPred]; split <;> omega
  · simp only [lastPred, ↓reduceIte]; omega

section Triple

/-- Specialization at coincident second and third positions. -/
@[expose] def repeatLast : Fin 3 → Fin 2 := ![0,1,1]

private theorem triple_aux {V : Type} (D : Fin F.dim → V → V)
    (x y : V → B(F,2))
    (dx : ∀ i v, lastD 1 i (x v) = x (D i v))
    (dy : ∀ i v, lastD 1 i (y v) = y (D i v))
    (h : ∀ v, F.reindexBlocks fold₀ (x v) = F.reindexBlocks fold₀ (y v))
    (v : V) : x v = y v := by
  have he : F.taylorCoeff 2 (x v) = F.taylorCoeff 2 (y v) := by
    funext ν
    induction ν using row_induction generalizing v with
    | zero ν hν => exact collapse_coeff (h v) ν hν
    | step i ν ih => rw [← taylorCoeff_lastD, ← taylorCoeff_lastD, dx, dy, ih]
  have hx := sums_taylorCoeff 2 (x v)
  rw [he] at hx
  exact ((F.completedSummable_iff ⦋2⦌ _).mpr fun s =>
    F.sums_restricted _ s (hx s)).unique hx (sums_taylorCoeff 2 (y v))

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Uniqueness by all last derivatives
at z = y. Exchange x and y to apply the Newton coefficient test at the anchor. -/
theorem triple_ext {V : Type} (D : Fin F.dim → V → V)
    (x y : V → B(F,2))
    (dx : ∀ i v, lastD 1 i (x v) = x (D i v))
    (dy : ∀ i v, lastD 1 i (y v) = y (D i v))
    (h : ∀ v, F.reindexBlocks repeatLast (x v) = F.reindexBlocks repeatLast (y v))
    (v : V) : x v = y v := by
  let τ : Fin 3 → Fin 3 := ![1,0,2]
  let σ : Fin 2 → Fin 2 := ![1,0]
  have ht : ∀ j, τ j = Fin.last (1+1) ↔ j = Fin.last (1+1) := by decide
  have hs (z : B(F,2)) : F.reindexBlocks fold₀ (F.reindexBlocks τ z) =
      F.reindexBlocks σ (F.reindexBlocks repeatLast z) := by
    rw [blocks_comp τ fold₀ (σ ∘ repeatLast) (by decide),
      blocks_comp repeatLast σ (σ ∘ repeatLast) (fun _ => rfl)]
  have e := triple_aux D (fun w => F.reindexBlocks τ (x w)) (fun w => F.reindexBlocks τ (y w))
    (fun i w => by rw [diff_blocks i τ ht, dx]) (fun i w => by rw [diff_blocks i τ ht, dy])
    (fun w => by rw [hs, hs, h]) v
  have he := congrArg (F.reindexBlocks τ) e
  rwa [blocks_comp τ τ id (by decide), blocks_comp τ τ id (by decide), blocks_id, blocks_id] at he

end Triple
end Masullo.ADII.Site.Frame.TaylorEquivalence
