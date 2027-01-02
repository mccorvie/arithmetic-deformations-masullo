module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import TauCeti.RingTheory.WittVector.Teichmuller.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt coordinates for the André construction

Paper: Complete Theorem I.3.5.3.1, pp. 102–103. Auxiliary algebra for the period
comparison. In the equation `[t] Y = F([x]) + p Y`, choose the entries of `Y` in
order. The new entry occurs on the left immediately and on the right one step
later. All calculations use Witt coordinates, including when `p = 2`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Polynomial WittVector

variable {p : ℕ} [Fact p.Prime] {A D E : Type 0} [CommRing A] [CommRing D] [CommRing E]

section Addition

-- Peel off the initial zeroes of the second summand using additivity of V.
private theorem addCoeffOfZeroBelow (w z : WittVector p E) (n : ℕ)
    (hz : ∀ k < n, z.coeff k = 0) :
    (w + z).coeff n = w.coeff n + z.coeff n := by
  induction n generalizing w z with
  | zero => exact add_coeff_zero w z
  | succ n ih =>
    conv_lhs =>
      rw [eq_teichmuller_add_verschiebung_shift w, eq_teichmuller_add_verschiebung_shift z,
        hz 0 (Nat.zero_lt_succ n), teichmuller_zero, zero_add, add_assoc, ← map_add,
        teichmuller_add_verschiebung_coeff_succ]
    rw [ih, shift_coeff, shift_coeff, Nat.add_comm 1 n]
    intro k hk
    rw [shift_coeff, Nat.add_comm, hz _ (Nat.succ_lt_succ hk)]

end Addition

/-- Map the first `n` entries, insert `u` at `n`, and leave the later entries zero. -/
def wittInsert (i : D →+* E) (Y : WittVector p D) (n : ℕ) (u : E) :
    WittVector p E :=
  WittVector.mk p fun k ↦ if k < n then i (Y.coeff k) else if k = n then u else 0

/-- The coordinates of the new partial vector. -/
theorem wittInsert_apply (i : D →+* E) (Y : WittVector p D) (n : ℕ) (u : E) (k : ℕ) :
    (wittInsert i Y n u).coeff k =
      if k < n then i (Y.coeff k) else if k = n then u else 0 := by
  rfl

section Insertion

private theorem wittInsert_eq_add (i : D →+* E) (Y : WittVector p D) (n : ℕ) (u : E)
    (hY : ∀ k ≥ n, Y.coeff k = 0) :
    wittInsert i Y n u = WittVector.map i Y + WittVector.mk p (fun k ↦ if k = n then u else 0) := by
  refine WittVector.ext fun k ↦ ?_
  rw [wittInsert_apply, coeff_add_of_disjoint, WittVector.map_coeff]
  · by_cases hk : k < n
    · simp only [ite_eq_left hk, ite_eq_right hk.ne, add_zero]
    · simp only [ite_eq_right hk, hY k (le_of_not_gt hk), map_zero, zero_add]
  intro j
  by_cases hj : j = n
  · left
    rw [WittVector.map_coeff, hj, hY n le_rfl, map_zero]
  · right
    rw [coeff_mk, ite_eq_right hj]

end Insertion

/-- In characteristic `p`, insertion preserves the right side through `n` and
adds exactly `u ^ p` to coordinate `n + 1`. Only the target needs characteristic `p`. -/
theorem wittStep [CharP E p] (i : D →+* E) (w Y : WittVector p D) (n : ℕ) (u : E)
    (hY : ∀ k ≥ n, Y.coeff k = 0) :
    (∀ k ≤ n, (WittVector.map i w + p * wittInsert i Y n u).coeff k =
      i ((w + p * Y).coeff k)) ∧
    (WittVector.map i w + p * wittInsert i Y n u).coeff (n + 1) =
      i ((w + p * Y).coeff (n + 1)) + u ^ p := by
  let z := WittVector.mk p (fun k ↦ if k = n then u else (0 : E))
  have hz : ∀ k < n + 1, (z * p).coeff k = 0 := by
    rintro (_ | k) hk
    · exact mul_charP_coeff_zero z
    · rw [mul_charP_coeff_succ, show z.coeff k = 0 from ite_eq_right (Nat.lt_of_succ_lt_succ hk).ne,
        zero_pow (Nat.Prime.ne_zero Fact.out)]
  have he : WittVector.map i w + (p : WittVector p E) * wittInsert i Y n u =
      WittVector.map i (w + (p : WittVector p D) * Y) + z * p := by
    rw [wittInsert_eq_add i Y n u hY, mul_add, ← add_assoc, map_add, map_mul, map_natCast,
      mul_comm z]
  rw [he]
  constructor
  · intro k hk
    rw [addCoeffOfZeroBelow _ _ k (fun j hj ↦ hz j (hj.trans (Nat.lt_succ_of_le hk))),
      hz k (Nat.lt_succ_of_le hk), add_zero, WittVector.map_coeff]
  · rw [addCoeffOfZeroBelow _ _ _ hz, WittVector.map_coeff, mul_charP_coeff_succ,
      show z.coeff n = u from ite_eq_left rfl]

section Evaluation

/-- Evaluating the lift at a Teichmüller representative commutes with base change. -/
theorem map_wittEval (a : A →+* D) (i : D →+* E) (F : (WittVector p A)[X]) (x : D) :
    WittVector.map i (F.eval₂ (WittVector.map a) (teichmuller p x)) =
      F.eval₂ (WittVector.map (i.comp a)) (teichmuller p (i x)) := by
  have h : (WittVector.map (p := p) i).comp (WittVector.map a) =
      WittVector.map (i.comp a) := by
    exact RingHom.ext fun _ ↦ WittVector.ext fun _ ↦ rfl
  rw [hom_eval₂, h, map_teichmuller]

/-- The triangular step for `F([x])`. In particular this applies to any monic lift. -/
theorem wittEvalStep [CharP E p] (a : A →+* D) (i : D →+* E) (F : (WittVector p A)[X])
    (x : D) (Y : WittVector p D) (n : ℕ) (u : E) (hY : ∀ k ≥ n, Y.coeff k = 0) :
    (∀ k ≤ n, (F.eval₂ (WittVector.map (i.comp a)) (teichmuller p (i x)) +
      p * wittInsert i Y n u).coeff k =
      i ((F.eval₂ (WittVector.map a) (teichmuller p x) + p * Y).coeff k)) ∧
    (F.eval₂ (WittVector.map (i.comp a)) (teichmuller p (i x)) +
      p * wittInsert i Y n u).coeff (n + 1) =
      i ((F.eval₂ (WittVector.map a) (teichmuller p x) + p * Y).coeff (n + 1)) + u ^ p := by
  rw [← map_wittEval]
  exact wittStep i _ Y n u hY

/-- If the first `n` equations hold, extending the solution by one entry is equivalent
to the single scalar equation for `u`. -/
theorem wittExtend_iff [CharP E p] (a : A →+* D) (i : D →+* E) (F : (WittVector p A)[X])
    (t : A) (x : D) (Y : WittVector p D) (n : ℕ) (u : E) (hY : ∀ k ≥ n, Y.coeff k = 0)
    (h : ∀ k < n, (teichmuller p (a t) * Y).coeff k =
      (F.eval₂ (WittVector.map a) (teichmuller p x) + p * Y).coeff k) :
    (∀ k ≤ n, (teichmuller p (i (a t)) * wittInsert i Y n u).coeff k =
      (F.eval₂ (WittVector.map (i.comp a)) (teichmuller p (i x)) +
        p * wittInsert i Y n u).coeff k) ↔
    i (a t) ^ (p ^ n) * u =
      i ((F.eval₂ (WittVector.map a) (teichmuller p x) + p * Y).coeff n) := by
  have hs := (wittEvalStep a i F x Y n u hY).1
  constructor
  · intro he
    simpa only [teichmuller_mul_coeff, wittInsert_apply, lt_self_iff_false, ↓reduceIte,
      hs n le_rfl] using he n le_rfl
  intro hu k hk
  rw [hs k hk, teichmuller_mul_coeff, wittInsert_apply]
  rcases Nat.lt_or_eq_of_le hk with hkn | rfl
  · rw [ite_eq_left hkn, ← h k hkn, teichmuller_mul_coeff, map_mul, map_pow]
  · simpa only [lt_self_iff_false, ↓reduceIte] using hu

/-- At `X` and the zero partial vector the initial right side is the reduction
of the lift along the zeroth Witt coordinate. -/
theorem wittBase (F : (WittVector p A)[X]) :
    (F.eval₂ (WittVector.map C) (teichmuller p (X : A[X])) +
      p * (0 : WittVector p A[X])).coeff 0 = F.map WittVector.constantCoeff := by
  rw [mul_zero, add_zero, ← WittVector.constantCoeff_apply, hom_eval₂,
    WittVector.constantCoeff_apply, teichmuller_coeff_zero]
  rfl

/-- The base polynomial remains monic for every prime, including two. -/
theorem wittBase_monic (F : (WittVector p A)[X]) (hF : F.Monic) :
    ((F.eval₂ (WittVector.map C) (teichmuller p (X : A[X])) +
      p * (0 : WittVector p A[X])).coeff 0).Monic := by
  rw [wittBase]
  exact hF.map _

/-- After base change from `A[X]`, the zeroth equation for the first insertion
is precisely `t u = F₀(X)`, with both sides mapped into the new ring. -/
theorem wittBase_iff [CharP E p] (F : (WittVector p A)[X]) (t : A) (i : A[X] →+* E) (u : E) :
    (teichmuller p (i (C t)) * wittInsert i (0 : WittVector p A[X]) 0 u).coeff 0 =
      (F.eval₂ (WittVector.map (i.comp C)) (teichmuller p (i X)) +
        p * wittInsert i (0 : WittVector p A[X]) 0 u).coeff 0 ↔
    i (C t) * u = i (F.map WittVector.constantCoeff) := by
  have he := wittExtend_iff C i F t X 0 0 u (fun k _ ↦ zero_coeff p _ k)
    (fun k hk ↦ (Nat.not_lt_zero k hk).elim)
  rw [wittBase, pow_zero, pow_one] at he
  exact ⟨fun h ↦ he.mp (fun k hk ↦ Nat.eq_zero_of_le_zero hk ▸ h),
    fun h ↦ he.mpr h 0 le_rfl⟩

end Evaluation

section Limit

private theorem commonStage {P : ℕ → ℕ → Prop} (h : ∀ k, ∃ N, ∀ n ≥ N, P k n)
    (m : ℕ) : ∃ N, ∀ n ≥ N, ∀ k < m, P k n := by
  induction m with
  | zero => exact ⟨0, fun _ _ k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h m
    refine ⟨max N M, fun n hn k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkm | rfl
    · exact hN n ((le_max_left _ _).trans hn) k hkm
    · exact hM n ((le_max_right _ _).trans hn)

private theorem truncate_eq_of_coeff {Y Z : WittVector p E} (m : ℕ)
    (h : ∀ k < m, Y.coeff k = Z.coeff k) :
    WittVector.truncate m Y = WittVector.truncate m Z := by
  refine TruncatedWittVector.ext fun k ↦ ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h k k.isLt]

/-- Pass from the first `n` equations at stage `n` to the full equation in the
direct limit. The maps into `E` need only preserve the base and `x`, and each
coordinate of `Y` may stabilize at its own stage. -/
theorem wittDirectLimit (F : (WittVector p A)[X]) (t : A)
    (R : ℕ → Type 0) [∀ n, CommRing (R n)] (a : ∀ n, A →+* R n) (i : ∀ n, R n →+* E)
    (b : A →+* E) (ha : ∀ n, (i n).comp (a n) = b)
    (x : ∀ n, R n) (y : ∀ n, WittVector p (R n)) (z : E) (Y : WittVector p E)
    (hx : ∀ n, i n (x n) = z)
    (hy : ∀ k, ∃ N, ∀ n ≥ N, i n ((y n).coeff k) = Y.coeff k)
    (h : ∀ n, ∀ k < n, (teichmuller p (a n t) * y n).coeff k =
      (F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) + p * y n).coeff k) :
    teichmuller p (b t) * Y = F.eval₂ (WittVector.map b) (teichmuller p z) + p * Y := by
  refine WittVector.ext fun k ↦ ?_
  obtain ⟨N, hN⟩ := commonStage hy (k + 1)
  let n := max N (k + 1)
  have hn : k + 1 ≤ n := le_max_right _ _
  have hY : WittVector.truncate (k + 1) (WittVector.map (i n) (y n)) =
      WittVector.truncate (k + 1) Y :=
    truncate_eq_of_coeff _ (hN n (le_max_left _ _))
  have he : WittVector.truncate (k + 1) (WittVector.map (i n) (teichmuller p (a n t) * y n)) =
      WittVector.truncate (k + 1) (WittVector.map (i n)
        (F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) +
          (p : WittVector p (R n)) * y n)) := by
    apply truncate_eq_of_coeff
    intro j hj
    rw [WittVector.map_coeff, WittVector.map_coeff, h n j (hj.trans_le hn)]
  have ht : i n (a n t) = b t := DFunLike.congr_fun (ha n) t
  have heq : WittVector.truncate (k + 1) (teichmuller p (b t) * Y) =
      WittVector.truncate (k + 1)
        (F.eval₂ (WittVector.map b) (teichmuller p z) + (p : WittVector p E) * Y) := by
    simpa only [map_mul, map_add, map_natCast, map_teichmuller, ht, map_wittEval, ha, hx, hY]
      using he
  have hc := congrArg (TruncatedWittVector.coeff ⟨k, Nat.lt_succ_self k⟩) heq
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  exact hc

end Limit

section Tower

variable {R : ℕ → Type 0} [∀ n, CommRing (R n)]

private theorem insert_stabilizes (f : ∀ n, R n →+* R (n + 1)) (i : ∀ n, R n →+* E)
    (hi : ∀ n, (i (n + 1)).comp (f n) = i n)
    (y : ∀ n, WittVector p (R n)) (u : ∀ n, R (n + 1))
    (hy : ∀ n, y (n + 1) = wittInsert (f n) (y n) n (u n)) (k : ℕ) :
    ∀ n ≥ k + 1, i n ((y n).coeff k) = i (k + 1) (u k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [hy, wittInsert_apply, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
  | succ n hn ih =>
    rw [hy, wittInsert_apply, ite_eq_left (show k < n from hn), ← RingHom.comp_apply, hi, ih]

private theorem tower_equations [∀ n, CharP (R n) p] (F : (WittVector p A)[X]) (t : A)
    (a : ∀ n, A →+* R n) (f : ∀ n, R n →+* R (n + 1))
    (ha : ∀ n, a (n + 1) = (f n).comp (a n))
    (x : ∀ n, R n) (hx : ∀ n, x (n + 1) = f n (x n))
    (y : ∀ n, WittVector p (R n)) (u : ∀ n, R (n + 1)) (hzero : y 0 = 0)
    (hy : ∀ n, y (n + 1) = wittInsert (f n) (y n) n (u n))
    (hu : ∀ n, f n (a n t) ^ (p ^ n) * u n =
      f n ((F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) + p * y n).coeff n)) :
    ∀ n, ∀ k < n, (teichmuller p (a n t) * y n).coeff k =
      (F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) + p * y n).coeff k := by
  have htail (n : ℕ) : ∀ k ≥ n, (y n).coeff k = 0 := by
    intro k hk
    cases n with
    | zero => rw [hzero, zero_coeff]
    | succ n =>
      rw [hy, wittInsert_apply, ite_eq_right (not_lt_of_ge (Nat.le_of_succ_le hk)),
        ite_eq_right (Nat.ne_of_gt hk)]
  intro n
  induction n with
  | zero => exact fun k hk ↦ (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    intro k hk
    rw [hy, ha, hx]
    exact (wittExtend_iff (a n) (f n) F t (x n) (y n) n (u n) (htail n) ih).mpr
      (hu n) k (Nat.le_of_lt_succ hk)

/-- For a tower built by successive insertions, the images of the chosen entries
form a solution in any ring receiving compatible maps from the stages. It suffices
to solve the single scalar equation at each step, starting with the zero vector. -/
theorem wittTowerSolution [∀ n, CharP (R n) p] (F : (WittVector p A)[X]) (t : A)
    (a : ∀ n, A →+* R n) (f : ∀ n, R n →+* R (n + 1))
    (ha : ∀ n, a (n + 1) = (f n).comp (a n))
    (x : ∀ n, R n) (hx : ∀ n, x (n + 1) = f n (x n))
    (y : ∀ n, WittVector p (R n)) (u : ∀ n, R (n + 1)) (hzero : y 0 = 0)
    (hy : ∀ n, y (n + 1) = wittInsert (f n) (y n) n (u n))
    (hu : ∀ n, f n (a n t) ^ (p ^ n) * u n =
      f n ((F.eval₂ (WittVector.map (a n)) (teichmuller p (x n)) + p * y n).coeff n))
    (i : ∀ n, R n →+* E) (hi : ∀ n, (i (n + 1)).comp (f n) = i n) :
    let Y := WittVector.mk p (fun k ↦ i (k + 1) (u k))
    teichmuller p (i 0 (a 0 t)) * Y =
      F.eval₂ (WittVector.map ((i 0).comp (a 0))) (teichmuller p (i 0 (x 0))) + p * Y := by
  intro Y
  refine wittDirectLimit F t R a i ((i 0).comp (a 0)) ?_ x y (i 0 (x 0)) Y ?_ ?_
    (tower_equations F t a f ha x hx y u hzero hy hu)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [ha, ← RingHom.comp_assoc, hi, ih]
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hx, ← RingHom.comp_apply, hi, ih]
  · exact fun k ↦ ⟨k + 1, insert_stabilizes f i hi y u hy k⟩

end Tower

end Masullo.Foundations.PrismaticSite.AOmega.Andre
