module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tate

/-! Complete, p. 346. Integral partial inverses on a single base-p digit. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

section DigitOperators

variable {V A B : Type*} [CommRing V] [AddCommGroup A] [Module V A]
  [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Digits[" n "]" => (Fin l → Fin n)

/-- The digit lowered by the initial operator, with wraparound at zero.
Higher operators preserve the digit. -/
@[expose] def lowerDigit (p : ℕ) [NeZero p] (q : Idx) (d : Digits[p]) : Digits[p] :=
  if q.2 = 0 then Function.update d q.1 (d q.1 - 1) else d

/-- The identities needed in a contraction of the initial Tate pairs.
Q projects to digit zero, U inverts the nonzero arrows with scalar b,
and W inverts the composite from digit p-1 to digit zero with that scalar. -/
structure DigitInverses (p : ℕ) (b : V) (X : Idx → Module.End V A)
    (Q : Fin l → Module.End V A) where
  U : Fin l → Module.End V A
  W : Fin l → Module.End V A
  ux : ∀ i, U i * X (i,0) = b • (1 - Q i)
  xw : ∀ i, X (i,0) ^ (p-1) * W i = b • Q i
  xu : ∀ i, X (i,0) * U i + W i * X (i,0) ^ (p-1) = b • 1
  wq : ∀ i, W i * Q i = W i
  other : ∀ i j, j ≠ (i,0) → Commute (U i) (X j) ∧ Commute (W i) (X j)
  disjoint : ∀ i j, i ≠ j → Commute (W i) (Q j)

variable (p : ℕ) [NeZero p] (e : A ≃ₗ[V] ((Fin l → Fin p) → B))

private def vec (d : Digits[p]) (b : B) : A := e.symm (Pi.single d b)

private theorem vec_zero (d : Digits[p]) : vec p e d 0 = 0 := by
  rw [vec, Pi.single_zero, map_zero]

private theorem vec_smul (d : Digits[p]) (b : B) (r : V) :
    vec p e d (r • b) = r • vec p e d b := by
  rw [vec, vec, Pi.single_smul', map_smul]

private theorem vec_ext {F G : Module.End V A}
    (h : ∀ d b, F (vec p e d b) = G (vec p e d b)) : F = G := by
  apply LinearMap.ext
  intro z
  have he : z = ∑ d, vec p e d (e z d) := by
    apply e.injective
    funext a
    simp only [map_sum, vec, LinearEquiv.apply_symm_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single a, Pi.single_eq_same]
    · intro d _ hd
      rw [Pi.single_eq_of_ne (Ne.symm hd)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [he, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

private def proj (i : Fin l) (n : ℕ) : Module.End V A :=
  e.symm.toLinearMap.comp ((LinearMap.pi (fun d : Digits[p] =>
    if (d i).val = n then LinearMap.proj d else 0)).comp e.toLinearMap)

private theorem proj_vec (i : Fin l) (n : ℕ) (d : Digits[p]) (b : B) :
    proj p e i n (vec p e d b) = if (d i).val = n then vec p e d b else 0 := by
  apply e.injective
  funext a
  simp only [proj, vec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.pi_apply, apply_ite e, map_zero]
  by_cases h : a = d
  · subst a
    split_ifs <;> rfl
  · split_ifs <;> simp only [LinearMap.proj_apply, Pi.single_eq_of_ne h, Pi.zero_apply,
      LinearMap.zero_apply]

/-- Projection onto exponent zero in the indicated direction. -/
private def zeroDigitProjection (i : Fin l) : Module.End V A := proj p e i 0

private def raiseD (i : Fin l) (d : Digits[p]) : Digits[p] :=
  Function.update d i (d i + 1)

private theorem lower_raise (i : Fin l) (d : Digits[p]) :
    lowerDigit p (i,0) (raiseD p i d) = d := by
  simp only [lowerDigit, ite_true, raiseD, Function.update_self, add_sub_cancel_right,
    Function.update_idem, Function.update_eq_self]

private theorem raise_lower (i : Fin l) (d : Digits[p]) :
    raiseD p i (lowerDigit p (i,0) d) = d := by
  simp only [lowerDigit, ite_true, raiseD, Function.update_self, sub_add_cancel,
    Function.update_idem, Function.update_eq_self]

private theorem lower_nonzero (i : Fin l) (d : Digits[p]) (h : (d i).val ≠ 0) :
    (lowerDigit p (i,0) d i).val + 1 = (d i).val := by
  rw [lowerDigit, ite_eq_left rfl, Function.update_self,
    Fin.val_sub_one_of_ne_zero (fun hd => h (by rw [hd, Fin.val_zero])), Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr h)]

private theorem raise_nonfinal (i : Fin l) (d : Digits[p]) (h : (d i).val + 1 < p) :
    (raiseD p i d i).val = (d i).val + 1 := by
  rw [raiseD, Function.update_self, Fin.val_add_one_of_lt' h]

private def backward (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) : Module.End V A :=
  ∑ d : Digits[p], if (d i).val + 1 < p then
    e.symm.toLinearMap.comp ((LinearMap.single _ _ (raiseD p i d)).comp
      ((u (raiseD p i d)).symm.toLinearMap.comp ((LinearMap.proj d).comp e.toLinearMap))) else 0

private theorem backward_vec (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (d : Digits[p]) (b : B) :
    backward p e i u (vec p e d b) = if (d i).val + 1 < p then
      vec p e (raiseD p i d) ((u (raiseD p i d)).symm b) else 0 := by
  rw [backward, LinearMap.sum_apply, Finset.sum_eq_single d]
  · split_ifs
    · simp only [vec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.proj_apply, Pi.single_eq_same]
      rfl
    · rfl
  · intro a _ ha
    split_ifs
    · simp only [vec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.proj_apply, Pi.single_eq_of_ne ha, map_zero]
    · rfl
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem inverse_x (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (r : V)
    (G : Module.End V A) (N : Digits[p] → Module.End V B)
    (hN : ∀ d, d i ≠ 0 → N d = r • (u d).toLinearMap)
    (hG : ∀ d b, G (vec p e d b) = vec p e (lowerDigit p (i,0) d) (N d b))
    (d : Digits[p]) (b : B) :
    backward p e i u (G (vec p e d b)) = if (d i).val = 0 then 0 else r • vec p e d b := by
  rw [hG, backward_vec, raise_lower]
  by_cases hd : (d i).val = 0
  · have h : ¬ (lowerDigit p (i,0) d i).val + 1 < p := fun hh => by
      have ha := raise_nonfinal p i _ hh
      rw [raise_lower, hd] at ha
      omega
    rw [ite_eq_left hd, ite_eq_right h]
  · have h := lower_nonzero p i d hd
    rw [ite_eq_right hd, ite_eq_left (h.trans_lt (d i).isLt),
      hN _ (fun he => hd (by rw [he, Fin.val_zero])), LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, map_smul, LinearEquiv.symm_apply_apply, vec_smul]

private theorem x_inverse (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (r : V)
    (G : Module.End V A) (N : Digits[p] → Module.End V B)
    (hN : ∀ d, d i ≠ 0 → N d = r • (u d).toLinearMap)
    (hG : ∀ d b, G (vec p e d b) = vec p e (lowerDigit p (i,0) d) (N d b))
    (d : Digits[p]) (b : B) :
    G (backward p e i u (vec p e d b)) = if (d i).val + 1 < p then r • vec p e d b else 0 := by
  rw [backward_vec]
  split_ifs with h
  · have hn : raiseD p i d i ≠ 0 := fun he => by
      have ha := raise_nonfinal p i d h
      rw [he, Fin.val_zero] at ha
      omega
    rw [hG, lower_raise, hN _ hn, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, vec_smul]
  · exact map_zero _

private theorem inverse_power (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (r : V)
    (G : Module.End V A) (N : Digits[p] → Module.End V B)
    (hG : ∀ d b, G (vec p e d b) = vec p e (lowerDigit p (i,0) d) (N d b))
    (h : ∀ d b, backward p e i u (G (vec p e d b)) =
      if (d i).val = 0 then 0 else r • vec p e d b)
    (n : ℕ) (d : Digits[p]) (b : B) :
    (backward p e i u ^ n) ((G ^ n) (vec p e d b)) =
      if n ≤ (d i).val then r ^ n • vec p e d b else 0 := by
  induction n generalizing d b with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul, ite_eq_left (Nat.zero_le _)]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ G, mul_apply_eq_comp, mul_apply_eq_comp, hG, ih]
    by_cases hd : (d i).val = 0
    · rw [ite_eq_right (show ¬n+1 ≤ (d i).val by omega)]
      split_ifs
      · rw [map_smul, ← hG, h, ite_eq_left hd, smul_zero]
      · exact map_zero _
    · have ha := lower_nonzero p i d hd
      by_cases hn : n+1 ≤ (d i).val
      · rw [ite_eq_left hn, ite_eq_left (show n ≤ (lowerDigit p (i,0) d i).val by omega),
          map_smul, ← hG, h, ite_eq_right hd, smul_smul, pow_succ]
      · rw [ite_eq_right hn, ite_eq_right (show ¬n ≤ (lowerDigit p (i,0) d i).val by omega), map_zero]

private theorem power_inverse (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (r : V)
    (G : Module.End V A) (h : ∀ d b, G (backward p e i u (vec p e d b)) =
      if (d i).val + 1 < p then r • vec p e d b else 0)
    (n : ℕ) (d : Digits[p]) (b : B) :
    (G ^ n) ((backward p e i u ^ n) (vec p e d b)) =
      if (d i).val + n < p then r ^ n • vec p e d b else 0 := by
  induction n generalizing d b with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_smul, Nat.add_zero, ite_eq_left (d i).isLt]
    rfl
  | succ n ih =>
    rw [pow_succ' G, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases hd : (d i).val + 1 < p
    · rw [backward_vec, ite_eq_left hd, ih, raise_nonfinal p i d hd,
        show (d i).val+1+n = (d i).val+(n+1) by omega]
      split_ifs
      · have he := h d b
        rw [ite_eq_left hd, backward_vec, ite_eq_left hd] at he
        rw [map_smul, he, smul_smul, pow_succ]
      · exact map_zero _
    · rw [backward_vec, ite_eq_right hd, map_zero, map_zero, ite_eq_right (by omega), map_zero]

private theorem power_vanish (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B)
    (n : ℕ) (d : Digits[p]) (b : B) (h : p ≤ (d i).val + n) :
    (backward p e i u ^ n) (vec p e d b) = 0 := by
  induction n generalizing d b with
  | zero => have := (d i).isLt; omega
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, backward_vec]
    split_ifs with hh
    · exact ih _ _ (by rw [raise_nonfinal p i d hh]; omega)
    · exact map_zero _

private theorem inverse_commute (i : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (r : V)
    (hr : IsSMulRegular B r) (G : Module.End V A)
    (h₁ : ∀ d b, backward p e i u (G (vec p e d b)) =
      if (d i).val = 0 then 0 else r • vec p e d b)
    (h₂ : ∀ d b, G (backward p e i u (vec p e d b)) =
      if (d i).val + 1 < p then r • vec p e d b else 0)
    (T : Module.End V A) (hc : Commute G T)
    (hT : ∀ d b, ∃ d' b', d' i = d i ∧ T (vec p e d b) = vec p e d' b') :
    Commute (backward p e i u) T := by
  let Y := backward p e i u
  let Q := proj p e i 0
  have hQ : Y * G = r • (1 - Q) := by
    refine vec_ext p e fun d b => ?_
    rw [mul_apply_eq_comp, h₁, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
      proj_vec]
    split_ifs <;> simp only [sub_self, sub_zero, smul_zero]
  have hY : Q * Y = 0 := by
    refine vec_ext p e fun d b => ?_
    rw [mul_apply_eq_comp, backward_vec, LinearMap.zero_apply]
    split_ifs with h
    · rw [proj_vec, raise_nonfinal p i d h, ite_eq_right (Nat.succ_ne_zero _)]
    · exact map_zero _
  have hQT : Q * T = T * Q := by
    refine vec_ext p e fun d b => ?_
    obtain ⟨d',b',hd',ht⟩ := hT d b
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ht, proj_vec, proj_vec, hd']
    split_ifs
    · exact ht.symm
    · exact (map_zero _).symm
  have hc' : G * Y * T = T * (G * Y) := by
    refine vec_ext p e fun d b => ?_
    obtain ⟨d',b',hd',ht⟩ := hT d b
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ht, h₂, h₂, hd']
    split_ifs
    · rw [map_smul, ht]
    · exact (map_zero _).symm
  have hmul : G * (Y * T) = G * (T * Y) := by
    rw [← mul_assoc, hc', ← mul_assoc, ← mul_assoc, hc.eq]
  have h := congrArg (Y * ·) hmul
  change Y * (G * (Y * T)) = Y * (G * (T * Y)) at h
  rw [← mul_assoc, ← mul_assoc Y G, hQ, smul_mul_assoc, smul_mul_assoc,
    sub_mul, sub_mul, one_mul, one_mul, ← mul_assoc Q Y, hY, zero_mul, sub_zero,
    ← mul_assoc Q T, hQT, mul_assoc T Q, hY, mul_zero, sub_zero] at h
  refine LinearMap.ext fun a => e.injective ?_
  funext d
  have hh := congrArg e (DFunLike.congr_fun h a)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul] at hh
  exact hr (congrFun hh d)

private theorem back_comm_proj (i j : Fin l) (u : Digits[p] → B ≃ₗ[V] B) (h : i ≠ j) :
    Commute (backward p e i u) (proj p e j 0) := by
  refine vec_ext p e fun d b => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, proj_vec, backward_vec]
  by_cases hn : (d j).val = 0
  · rw [ite_eq_left hn, backward_vec]
    split_ifs
    · rw [proj_vec, raiseD, Function.update_of_ne (Ne.symm h), ite_eq_left hn]
    · exact (map_zero _).symm
  rw [ite_eq_right hn, map_zero]
  split_ifs
  · rw [proj_vec, raiseD, Function.update_of_ne (Ne.symm h), ite_eq_right hn]
  · exact (map_zero _).symm

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. Extend the inverse arrows by zero
outside their domains. The (p-1)-st power of the backward operator is the
integral multiple of the inverse of L, supported on the zero digit. -/
private theorem digitInverses_exist (hp : 1 < p) (r : V) (hr : IsSMulRegular B r)
    (X : Idx → Module.End V A) (M : Idx → Digits[p] → Module.End V B)
    (hM : ∀ (i : Fin l) (d : Digits[p]), d i ≠ 0 → ∃ u : B ≃ₗ[V] B, M (i,0) d = r • u.toLinearMap)
    (hact : ∀ q d z, X q (e.symm (Pi.single d z)) =
      e.symm (Pi.single (lowerDigit p q d) (M q d z)))
    (hc : ∀ q s, Commute (X q) (X s)) :
    Nonempty (DigitInverses p (r^(p-1)) X (zeroDigitProjection p e)) := by
  have : Nonempty (B ≃ₗ[V] B) := ⟨LinearEquiv.refl _ _⟩
  choose! u hu using hM
  let G (i : Fin l) := X (i,0)
  let Y (i : Fin l) := backward p e i (u i)
  have h₁ (i) := inverse_x p e i (u i) r (G i) (M (i,0)) (hu i) (hact (i,0))
  have h₂ (i) := x_inverse p e i (u i) r (G i) (M (i,0)) (hu i) (hact (i,0))
  have hpow : r ^ (p-2) * r = r ^ (p-1) := by rw [← pow_succ, show p-2+1 = p-1 by omega]
  refine ⟨⟨fun i => r^(p-2) • Y i, fun i => Y i ^ (p-1), fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i j h => ?_, fun i j h => (back_comm_proj p e i j (u i) h).pow_left _⟩⟩
  · refine vec_ext p e fun d b => ?_
    rw [mul_apply_eq_comp, LinearMap.smul_apply, h₁ i, LinearMap.smul_apply,
      LinearMap.sub_apply, one_apply_eq_self, zeroDigitProjection, proj_vec]
    split_ifs <;> simp only [sub_zero, sub_self, smul_zero, smul_smul, hpow]
  · refine vec_ext p e fun d b => ?_
    rw [mul_apply_eq_comp, power_inverse p e i (u i) r (G i) (h₂ i), LinearMap.smul_apply,
      zeroDigitProjection, proj_vec]
    split_ifs <;> first | rfl | exact (smul_zero _).symm | omega
  · refine vec_ext p e fun d b => ?_
    rw [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul, h₂ i,
      mul_apply_eq_comp, inverse_power p e i (u i) r (G i) (M (i,0)) (hact (i,0)) (h₁ i),
      LinearMap.smul_apply, one_apply_eq_self]
    split_ifs <;> simp only [smul_smul, hpow, smul_zero, add_zero, zero_add] <;> omega
  · refine vec_ext p e fun d b => ?_
    rw [mul_apply_eq_comp, zeroDigitProjection, proj_vec]
    split_ifs
    · rfl
    · rw [map_zero, power_vanish p e i (u i) _ _ _ (by omega)]
  · have hT (d : Digits[p]) (b : B) : ∃ d' b', d' i = d i ∧
        X j (vec p e d b) = vec p e d' b' := by
      refine ⟨_, _, ?_, hact j d b⟩
      rw [lowerDigit]
      split_ifs with hj
      · rw [Function.update_of_ne (show i ≠ j.1 from fun he => h (Prod.ext he.symm hj))]
      · rfl
    have hY := inverse_commute p e i (u i) r hr (G i) (h₁ i) (h₂ i) (X j) (hc _ _) hT
    exact ⟨hY.smul_left _, hY.pow_left _⟩

/-- Coefficient data for dropping one digit in all directions. The product
of digit-zero projectors is the constant coefficient summand. -/
structure DigitReduction (b : V) (X : Idx → Module.End V A) (Z : Idx → Module.End V B) where
  Q : Fin l → Module.End V A
  inverses : DigitInverses p b X Q
  regular : IsSMulRegular A b
  idem : ∀ i, Q i * Q i = Q i
  commute : ∀ i j, Commute (Q i) (Q j)
  P : A →ₗ[V] B
  I : B →ₗ[V] A
  pi : ∀ z, P (I z) = z
  total : ∀ z, (List.finRange l).foldr (fun i a => Q i a) z = I (P z)
  next : ∀ j z, X (tateNext j) (I z) = I (Z j z)

private theorem zeroDigit_apply (i : Fin l) (z : A) (d : Digits[p]) :
    e (zeroDigitProjection p e i z) d = if d i = 0 then e z d else 0 := by
  simp only [zeroDigitProjection, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, Fin.val_eq_zero_iff]
  split_ifs <;> rfl

/-- The slotwise inverse arrows and the simultaneous zero-digit projection
provide the reduction data without any divisibility hypotheses on the relation scalars. -/
theorem digitReduction_exists (hp : 1 < p) (r : V) (hr : IsSMulRegular B r)
    (X : Idx → Module.End V A) (M : Idx → Digits[p] → Module.End V B)
    (hM : ∀ (i : Fin l) (d : Digits[p]), d i ≠ 0 → ∃ u : B ≃ₗ[V] B, M (i,0) d = r • u.toLinearMap)
    (hact : ∀ q d z, X q (e.symm (Pi.single d z)) =
      e.symm (Pi.single (lowerDigit p q d) (M q d z)))
    (hc : ∀ q s, Commute (X q) (X s)) :
    Nonempty (DigitReduction p (r^(p-1)) X (fun q => M (tateNext q) 0)) := by
  obtain ⟨u⟩ := digitInverses_exist p e hp r hr X M hM hact hc
  let P := (LinearMap.proj 0).comp e.toLinearMap
  let I := e.symm.toLinearMap.comp (LinearMap.single V (fun _ => B) 0)
  refine ⟨⟨_,u, ?_, fun i => ?_, fun i j => ?_, P, I, fun z => ?_, fun z => ?_, fun j z => ?_⟩⟩
  · intro a b h
    change r ^ (p-1) • a = r ^ (p-1) • b at h
    apply e.injective
    funext d
    have he := congrArg e h
    rw [map_smul, map_smul] at he
    exact hr.pow _ (congrFun he d)
  · refine LinearMap.ext fun z => e.injective (funext fun d => ?_)
    rw [mul_apply_eq_comp, zeroDigit_apply, zeroDigit_apply]
    split_ifs <;> rfl
  · refine LinearMap.ext fun z => e.injective (funext fun d => ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, zeroDigit_apply, zeroDigit_apply, zeroDigit_apply,
      zeroDigit_apply]
    split_ifs <;> rfl
  · change e (e.symm (Pi.single (M := fun _ => B) 0 z)) 0 = z
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  · classical
    apply e.injective
    funext d
    have h (s : List (Fin l)) :
        e (s.foldr (fun i a => zeroDigitProjection p e i a) z) d =
          if ∀ i ∈ s, d i = 0 then e z d else 0 := by
      induction s with
      | nil => simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, ite_true]
      | cons i s ih =>
        rw [List.foldr_cons, zeroDigit_apply, ih]
        simp only [List.forall_mem_cons, ite_and]
    change _ = e (e.symm (Pi.single (M := fun _ => B) 0 (e z 0))) d
    rw [h, LinearEquiv.apply_symm_apply]
    by_cases hd : d = 0
    · subst d
      simp only [Pi.zero_apply, implies_true, ite_true, Pi.single_eq_same]
    rw [ite_eq_right (fun h => hd (funext fun i => h _ (List.mem_finRange i))),
      Pi.single_eq_of_ne hd]
  · change X (tateNext j) (e.symm (Pi.single 0 z)) = _
    rw [hact, lowerDigit, ite_eq_right (show (tateNext j).2 ≠ 0 from Nat.succ_ne_zero _)]
    rfl

end DigitOperators

end Masullo.ADIII.IntegralTate
