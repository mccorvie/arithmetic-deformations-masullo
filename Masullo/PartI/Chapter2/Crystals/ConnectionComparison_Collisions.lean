module

public import Masullo.PartI.Chapter2.Crystals.Systems
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The Jackson chain rule when a substitution identifies several variables,
as used in Complete Theorem I.2.2.3.3, p. 62. -/

noncomputable section
namespace Masullo.Complete.Crystals
open Masullo.ADII Masullo.ADII.Scholze.RelativeNerve Masullo.Complete.Globalisation
open scoped Classical

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable {I G : Type*} [DecidableEq I] [Monoid G]

private theorem ordered_set_insert (f : I → G) (hc : ∀ i j, Commute (f i) (f j))
    (s : Finset I) (i : I) (hi : i ∉ s) :
    ((insert i s).toList.map f).prod = ((s.toList.map f).prod) * f i := by
  have h (t : Finset I) : t.noncommProd f (fun i _ j _ _ => hc i j) = (t.toList.map f).prod := by
    simpa only [Finset.toList_toFinset] using Finset.noncommProd_toFinset t.toList f
      (fun i _ j _ _ => hc i j) (Finset.nodup_toList t)
  exact (h (insert i s)).symm.trans
    ((Finset.noncommProd_insert_of_notMem' s i f (fun a _ b _ _ => hc a b) hi).trans
      (congrArg (· * f i) (h s)))

private theorem pairwise_map_commute (l : List I) (f : I → G) (hc : ∀ i j, Commute (f i) (f j)) :
    (l.map f).Pairwise Commute := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons i l ih =>
    rw [List.map_cons, List.pairwise_cons]
    exact ⟨fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hc i j, ih⟩

private theorem filter_prod (l : List I) (f : I → G) (s : Finset I) :
    (l.map fun i => if i ∈ s then f i else 1).prod = ((l.filter (· ∈ s)).map f).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, h, decide_true, ite_true, ih]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, one_mul, ih]

end

section
/-- For commuting operators, the product over a subset is the product over all
indices with exponent one on the subset and exponent zero off it. -/
public theorem subset_product_exponents {n : ℕ} {G : Type*} [Monoid G]
    (f : Fin n → G) (hc : ∀ i j, Commute (f i) (f j))
    (s : Finset (Fin n)) (ν : Exps n) (hν : ∀ i, ν i = if i ∈ s then 1 else 0) :
    (s.toList.map f).prod = (List.ofFn fun i => f i ^ ν i).prod := by
  let l := List.ofFn (id : Fin n → Fin n)
  have hl : l.Nodup := List.nodup_ofFn_ofInjective Function.injective_id
  have hperm : s.toList.Perm (l.filter (· ∈ s)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList s) (hl.filter _)).mpr
    intro x
    simp only [Finset.mem_toList, List.mem_filter, decide_eq_true_eq, l, List.mem_ofFn, id_eq,
      exists_eq, true_and]
  have hprod := (hperm.map f).prod_eq' (pairwise_map_commute s.toList f hc)
  have he (i : Fin n) : f i ^ ν i = if i ∈ s then f i else 1 := by
    rw [hν]
    split
    · rw [pow_one]
    · rw [pow_zero]
  exact hprod.trans ((filter_prod l f s).symm.trans
    (by rw [show (fun i => if i ∈ s then f i else 1) = fun i => f i ^ ν i from funext fun i => (he i).symm]
        exact congrArg List.prod List.map_ofFn))
end

section
variable {n m : ℕ} {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    (U : ToricPresentation n A) (V : ToricPresentation m B)

local notation "BU" => U.toAmbient.Bf U.J
local notation "BV'" => V.toAmbient.Bf V.J

private theorem frac_domain : IsDomain BU := by
  have hD : adamsDenoms P[n] ≤ nonZeroDivisors P[n] := by
    rw [adamsDenoms_def, Submonoid.closure_le]
    rintro _ ⟨i, _, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.C_ne_zero.mpr
      (Polynomial.cyclotomic.monic i ℤ).ne_zero)
  let := IsLocalization.isDomain_localization hD
  exact (U.toAmbient.multiplication_injective U.J).isDomain (U.toAmbient.multiplication U.J)

private theorem frac_coeff_injective : Function.Injective (algebraMap P[n] BU) := by
  intro x y hxy
  apply U.toAmbient.algebraMap_adams_injective
  rw [← (U.toAmbient.multiplication U.J).commutes x, ← (U.toAmbient.multiplication U.J).commutes y, hxy]

private def shiftFactor (i : Fin n) : BU :=
  algebraMap P[n] BU (MvPolynomial.C h * MvPolynomial.X i)

private theorem factor_ne_zero (i : Fin n) : shiftFactor U i ≠ 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  intro he
  exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    (frac_coeff_injective U (he.trans (map_zero _).symm))

private theorem frac_partial_one (i : Fin n) : fractionPartial U i 1 = 0 := by
  have he := fractionPartial_coeff U i (MvPolynomial.C 1)
  rw [polynomial_C, MvPolynomial.C_1, map_one, map_zero] at he
  exact he

private def fracShift (i : Fin n) : BU →+* BU where
  toFun x := x + shiftFactor U i * fractionPartial U i x
  map_zero' := by simp only [map_zero, mul_zero, add_zero]
  map_one' := by rw [frac_partial_one, mul_zero, add_zero]
  map_add' x y := by rw [map_add, mul_add]; ring
  map_mul' x y := by rw [fractionPartial_mul]; unfold shiftFactor; ring

private theorem fracShift_coeff (i : Fin n) (x : P[n]) :
    fracShift U i (algebraMap P[n] BU x) = algebraMap P[n] BU (jacksonShift i x) := by
  change algebraMap P[n] BU x + shiftFactor U i * fractionPartial U i (algebraMap P[n] BU x) = _
  rw [fractionPartial_coeff, shiftFactor, ← map_mul, ← map_add, jacksonPolynomial_difference, add_sub_cancel]

private theorem partial_factor_zero (i j : Fin n) (hij : i ≠ j) :
    fractionPartial U i (shiftFactor U j) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hz : jacksonPolynomial i (MvPolynomial.X j) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    rw [mul_zero, jacksonPolynomial_difference, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (Ne.symm hij), sub_self]
  rw [shiftFactor, fractionPartial_coeff, jacksonPolynomial_mul, polynomial_C, hz,
    mul_zero, zero_mul, add_zero, map_zero]

private theorem partial_shift_commute (i j : Fin n) (hij : i ≠ j) (x : BU) :
    fractionPartial U i (fracShift U j x) = fracShift U j (fractionPartial U i x) := by
  change fractionPartial U i (x + shiftFactor U j * fractionPartial U j x) = _
  rw [map_add, fractionPartial_mul, partial_factor_zero U i j hij]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  exact congrArg (fun y => fractionPartial U i x + shiftFactor U j * y)
    (fractionPartial_commute U i j x)

variable {I : Type} [DecidableEq I] (p : I → Fin n)

private def shiftList : List I → BU →+* BU
  | [] => RingHom.id BU
  | i :: l => (fracShift U (p i)).comp (shiftList l)

private theorem shiftList_partial (hp : Function.Injective p) (i : I) (l : List I)
    (hi : i ∉ l) (x : BU) :
    fractionPartial U (p i) (shiftList U p l x) = shiftList U p l (fractionPartial U (p i) x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have ht : i ∉ l := fun h => hi (List.mem_cons.mpr (Or.inr h))
    exact (partial_shift_commute U (p i) (p j) (fun h => hj (hp h)) _).trans
      (congrArg (fracShift U (p j)) (ih ht))

private theorem shiftList_constant (l : List I) (s : S) :
    shiftList U p l (algebraMap P[n] BU (MvPolynomial.C s)) = algebraMap P[n] BU (MvPolynomial.C s) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change fracShift U (p i) (shiftList U p l _) = _
    rw [ih, fracShift_coeff]
    exact congrArg (algebraMap P[n] BU) ((jacksonShift (p i)).commutes s)

private theorem shiftList_variable (hp : Function.Injective p) (l : List I) (hn : l.Nodup) (k : Fin n) :
    shiftList U p l (algebraMap P[n] BU (MvPolynomial.X k)) =
      if ∃ i ∈ l, p i = k then
        algebraMap P[n] BU (MvPolynomial.C Polynomial.X * MvPolynomial.X k)
      else algebraMap P[n] BU (MvPolynomial.X k) := by
  induction l with
  | nil => simp only [shiftList, RingHom.id_apply, List.not_mem_nil, false_and, exists_false, ite_false]
  | cons i l ih =>
    have hnot : i ∉ l := (List.nodup_cons.mp hn).1
    have htail := (List.nodup_cons.mp hn).2
    change fracShift U (p i) (shiftList U p l _) = _
    rw [ih htail]
    have hcons : (∃ j ∈ i :: l, p j = k) ↔ p i = k ∨ ∃ j ∈ l, p j = k := by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [hcons]
    by_cases hk : p i = k
    · have htail' : ¬ ∃ j ∈ l, p j = k := by
        rintro ⟨j, hj, hjk⟩
        exact hnot (hp (hjk.trans hk.symm) ▸ hj)
      rw [ite_eq_right htail', ite_eq_left (Or.inl hk), fracShift_coeff]
      simp only [jacksonShift, MvPolynomial.aeval_X, ← hk, ite_true]
    · by_cases ht : ∃ j ∈ l, p j = k
      · rw [ite_eq_left ht, ite_eq_left (Or.inr ht), fracShift_coeff, map_mul,
          show jacksonShift (p i) (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X from
            (jacksonShift (p i)).commutes _]
        simp only [jacksonShift, MvPolynomial.aeval_X, ite_eq_right (Ne.symm hk)]
      · rw [ite_eq_right ht, ite_eq_right (not_or.mpr ⟨hk, ht⟩), fracShift_coeff]
        simp only [jacksonShift, MvPolynomial.aeval_X, ite_eq_right (Ne.symm hk)]

private def partialOp (i : I) : AddMonoid.End BU :=
  (fractionPartial U (p i)).toAddMonoidHom

private def partialSet (s : Finset I) : AddMonoid.End BU :=
  (s.toList.map (partialOp U p)).prod

private theorem partialSet_empty (x : BU) : partialSet U p ∅ x = x := by
  rw [partialSet, Finset.toList_empty, List.map_nil, List.prod_nil]
  rfl

private theorem partialSet_insert (s : Finset I) (i : I) (hi : i ∉ s) :
    partialSet U p (insert i s) = partialSet U p s * partialOp U p i :=
  ordered_set_insert (partialOp U p) (fun i j => AddMonoidHom.ext
    (fractionPartial_commute U (p i) (p j))) s i hi

private theorem shiftList_expand (hp : Function.Injective p)
    (F : BU →+* BV') (k : BV')
    (l : List I) (hn : l.Nodup) (hf : ∀ i ∈ l, F (shiftFactor U (p i)) = k) (x : BU) :
    F (shiftList U p l x) =
      ∑ s ∈ l.toFinset.powerset, k ^ s.card * F (partialSet U p s x) := by
  induction l generalizing x with
  | nil =>
    simp only [shiftList, RingHom.id_apply, List.toFinset_nil, Finset.powerset_empty,
      Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, partialSet_empty]
  | cons i l ih =>
    have hnot : i ∉ l := (List.nodup_cons.mp hn).1
    have htail := (List.nodup_cons.mp hn).2
    have hl (j : I) (hj : j ∈ l) := hf j (List.mem_cons.mpr (Or.inr hj))
    have hk := hf i (List.mem_cons.mpr (Or.inl rfl))
    change F (shiftList U p l x + shiftFactor U (p i) * fractionPartial U (p i) (shiftList U p l x)) = _
    rw [map_add, map_mul, hk, shiftList_partial U p hp i l hnot, ih htail hl x,
      ih htail hl (fractionPartial U (p i) x), Finset.mul_sum, List.toFinset_cons,
      Finset.sum_powerset_insert (by simpa only [List.mem_toFinset] using hnot)]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    have hns : i ∉ s := fun h => hnot (List.mem_toFinset.mp (Finset.mem_powerset.mp hs h))
    rw [Finset.card_insert_of_notMem hns, partialSet_insert U p s i hns, pow_succ',
      mul_assoc]
    rfl

variable (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (u : Fin n → Fin m)

private theorem map_coeff (hg : g.toRingHom = (MvPolynomial.rename u (R := S)).toRingHom) (x : P[n]) :
    ToricPresentation.fractionalMap g (algebraMap P[n] BU x) =
      algebraMap P[m] BV' (MvPolynomial.rename u x) := by
  rw [fractionalMap_eq_tensorMap, g.tensorMap_algebraMap, hg]
  rfl

private theorem shiftList_rename (hg : g.toRingHom = (MvPolynomial.rename u (R := S)).toRingHom) (hp : Function.Injective p) (l : List I) (hn : l.Nodup)
    (j : Fin m) (hf : ∀ k, u k = j ↔ ∃ i ∈ l, p i = k) (x : BU) :
    ToricPresentation.fractionalMap g (shiftList U p l x) =
      fracShift V j (ToricPresentation.fractionalMap g x) := by
  let F := ToricPresentation.fractionalMap g
  let f₁ := F.comp (shiftList U p l)
  let f₂ := (fracShift V j).comp F
  let ι := algebraMap P[n] BU
  have hpoly : f₁.comp ι = f₂.comp ι := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change F (shiftList U p l (ι (MvPolynomial.C s))) = fracShift V j (F (ι (MvPolynomial.C s)))
      rw [shiftList_constant, map_coeff U V g u hg, MvPolynomial.rename_C, fracShift_coeff]
      exact congrArg (algebraMap P[m] BV') ((jacksonShift j).commutes s).symm
    · intro k
      change F (shiftList U p l (ι (MvPolynomial.X k))) = fracShift V j (F (ι (MvPolynomial.X k)))
      rw [shiftList_variable U p hp l hn k, map_coeff U V g u hg, MvPolynomial.rename_X, fracShift_coeff]
      by_cases hk : u k = j
      · rw [ite_eq_left ((hf k).mp hk), map_coeff U V g u hg, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X, ite_eq_left hk, map_mul]
      · rw [ite_eq_right (fun h => hk ((hf k).mpr h)), map_coeff U V g u hg, MvPolynomial.rename_X,
          jacksonShift, MvPolynomial.aeval_X, ite_eq_right hk]
  obtain ⟨s, hs, a, hx⟩ := exists_clear U x
  have he (b : P[n]) : f₁ (ι b) = f₂ (ι b) := RingHom.congr_fun hpoly b
  have hreg : IsLeftRegular (f₁ (ι s)) := by
    have hsc : ∃ c : S, MvPolynomial.C c = s := by
      rw [adamsDenoms_def] at hs
      refine Submonoid.closure_induction (motive := fun z _ => ∃ c : S, MvPolynomial.C c = z) ?_ ?_ ?_ hs
      · rintro _ ⟨m, _, rfl⟩
        exact ⟨_, rfl⟩
      · exact ⟨1, map_one _⟩
      · rintro a b _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s * t, map_mul _ _ _⟩
    obtain ⟨c, hc⟩ := hsc
    have hfix : shiftList U p l (ι s) = ι s := by
      rw [← hc]; exact shiftList_constant U p l c
    have heq : f₁ (ι s) = algebraMap P[m] BV' (g.toRingHom s) := by
      change F (shiftList U p l (ι s)) = _
      rw [hfix, map_coeff U V g u hg, hg]
      rfl
    rw [heq]
    have hu := IsLocalization.map_units (Localization (adamsDenoms P[m]))
      (⟨g.toRingHom s, g.maps_adamsDenoms hs⟩ : adamsDenoms P[m])
    intro x y hxy
    apply V.toAmbient.multiplication_injective V.J
    have e := congrArg (V.toAmbient.multiplication V.J) hxy
    simp only [map_mul, AlgHom.commutes] at e
    exact hu.mul_right_inj.mp e
  have h₁ := congrArg f₁ hx
  have h₂ := congrArg f₂ hx
  rw [map_mul] at h₁ h₂
  exact hreg (h₁.trans ((he a).trans (h₂.symm.trans (congrArg (· * f₂ x) (he s).symm))))

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Jackson differentiation after a
coordinate substitution sums the mixed derivatives over the nonempty subsets
of the fibre. The formula holds before restricting to the diagonal. -/
public theorem fractional_partial_collision (hg : g.toRingHom = (MvPolynomial.rename u (R := S)).toRingHom) (hp : Function.Injective p)
    (s : Finset I) (j : Fin m) (hf : ∀ k, u k = j ↔ ∃ i ∈ s, p i = k) (x : BU) :
    fractionPartial V j (ToricPresentation.fractionalMap g x) =
      ∑ t ∈ s.powerset.filter Finset.Nonempty, (algebraMap P[m] BV' (MvPolynomial.C h * MvPolynomial.X j)) ^ (t.card - 1) *
        ToricPresentation.fractionalMap g
          ((List.prod (α := AddMonoid.End BU) (t.toList.map fun i => (fractionPartial U (p i)).toAddMonoidHom)) x) := by
  let F := ToricPresentation.fractionalMap g
  let k := shiftFactor V j
  have hF (i : I) (hi : i ∈ s.toList) : F (shiftFactor U (p i)) = k := by
    have hu := (hf (p i)).mpr ⟨i, Finset.mem_toList.mp hi, rfl⟩
    rw [shiftFactor, map_coeff U V g u hg, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hu]
    rfl
  have h₁ := shiftList_expand U V p hp F k s.toList (Finset.nodup_toList s) hF x
  rw [Finset.toList_toFinset] at h₁
  have h₂ := shiftList_rename U V p g u hg hp s.toList (Finset.nodup_toList s) j
    (fun i => (hf i).trans (by simp only [Finset.mem_toList])) x
  have h₃ : F x + k * fractionPartial V j (F x) =
      ∑ t ∈ s.powerset, k ^ t.card * F (partialSet U p t x) := h₂.symm.trans h₁
  have hsplit : s.powerset = insert ∅ (s.powerset.filter Finset.Nonempty) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro h
      obtain he | ht := Finset.eq_empty_or_nonempty t
      · exact Or.inl he
      · exact Or.inr ⟨h, ht⟩
    · rintro (rfl | h)
      · exact Finset.empty_subset s
      · exact h.1
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.not_nonempty_empty, and_false, not_false_eq_true]),
    Finset.card_empty, pow_zero, one_mul] at h₃
  have h₄ : ∑ t ∈ s.powerset.filter Finset.Nonempty, k ^ t.card * F (partialSet U p t x) =
      k * ∑ t ∈ s.powerset.filter Finset.Nonempty, k ^ (t.card - 1) * F (partialSet U p t x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hcard : t.card = (t.card - 1) + 1 := by
      have := Finset.card_pos.mpr (Finset.mem_filter.mp ht).2
      omega
    exact (congrArg (fun n => k ^ n * F (partialSet U p t x)) hcard).trans
      (by rw [pow_succ', mul_assoc])
  rw [h₄, partialSet_empty] at h₃
  let _ := frac_domain V
  exact mul_left_cancel₀ (factor_ne_zero V j) (add_left_cancel h₃)

end
end Masullo.Complete.Crystals
