module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Masullo.PartIV.Chapter1.LocalChartTorsion_Arcs_Imports

/-! Complete IV.1.4.2.1, p. 386. Gauss points centered at a compatible
system of roots. We work directly at finite levels in characteristic zero.
The ultrafilter construction is adapted from the arcs of GluingCompatibility. -/

noncomputable section
namespace Masullo.PartIV.Chapter1.Torsion
open Filter Topology Polynomial
universe u

/-- Every term of a polynomial is bounded by its value at a Gauss point. -/
@[expose] public def Gauss {E K : Type u} [CommRing E] [NormedField K] (f : E →+* K) (z : K) : Prop :=
  ∀ (P : E[X]) (i : ℕ), ‖f (P.coeff i)‖ * ‖z‖ ^ i ≤ ‖P.eval₂ f z‖

/-- The Gauss inequalities persist under restriction of coefficients. -/
private theorem Gauss.comp {E F K : Type u} [CommRing E] [CommRing F] [NormedField K]
    {f : E →+* K} {z : K} (h : Gauss f z) (g : F →+* E) : Gauss (f.comp g) z := by
  intro P i
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using h (P.map g) i

private theorem gauss_linear {L K : Type u} [NormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] [NormedField K] (f : L →+* K) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (z : K) (hz : ∀ a, ‖z - f a‖ = max ‖z‖ ‖a‖) : Gauss f z := by
  let v := NormedField.toAbsoluteValue L
  have hna : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  let good (P : L[X]) := P.gaussNorm v ‖z‖ ≤ ‖P.eval₂ f z‖
  have hm {P Q} (hp : good P) (hq : good Q) : good (P * Q) := by
    unfold good at *
    rw [eval₂_mul, norm_mul]
    exact (gaussNorm_mul_le v hna P Q (norm_nonneg z)).trans
      (mul_le_mul hp hq (gaussNorm_nonneg v Q (norm_nonneg z)) (norm_nonneg _))
  have hc (a : L) : good (C a) := by
    unfold good
    rw [gaussNorm_C, eval₂_C, hf]
    exact le_rfl
  have hl (a : L) : good (X - C a) := by
    unfold good
    rw [eval₂_sub, eval₂_X, eval₂_C, hz]
    obtain ⟨i, hi⟩ := exists_eq_gaussNorm v ‖z‖ (X - C a)
    rw [hi, coeff_sub, coeff_X, coeff_C]
    by_cases h : i = 0
    · subst i
      simp only [one_ne_zero, ↓reduceIte, zero_sub, AbsoluteValue.map_neg, pow_zero, mul_one]
      exact le_max_right _ _
    by_cases h' : i = 1
    · subst i
      simp only [h, ↓reduceIte, sub_zero, map_one, pow_one, one_mul, le_max_left]
    simp only [h, Ne.symm h', ↓reduceIte, sub_zero, map_zero, zero_mul]
    exact (norm_nonneg z).trans (le_max_left _ _)
  have hall (s : Multiset L) : good (s.map fun a ↦ X - C a).prod := by
    induction s using Multiset.induction_on with
    | empty => simpa only [Multiset.map_zero, Multiset.prod_zero, map_one] using hc 1
    | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact hm (hl a) ih
  intro P i
  rw [hf]
  refine (le_gaussNorm v P (norm_nonneg z) i).trans ?_
  change good P
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  exact hm (hc _) (hall _)

section Disc
open scoped ENNReal
open Polynomial
variable {L J : Type u} [NontriviallyNormedField L] [IsUltrametricDist L] [IsAlgClosed L]
local notation "Fns" J:max L:max => lp (fun _ : J ↦ L) ∞

-- Work in bounded functions throughout. An ultrafilter gives a multiplicative
-- seminorm even before restricting to the closed algebra of disc functions.
private def discConst (J : Type u) : L →+* Fns J L where
  toFun a := ⟨fun _ ↦ a, memℓp_infty_iff.mpr ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def discEval (j : J) : Fns J L →+* L where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def boundedNorm (f : Fns J L) (j : J) : Set.Icc (0 : ℝ) ‖f‖ :=
  ⟨‖f j‖, norm_nonneg _, lp.norm_apply_le_norm ENNReal.top_ne_zero f j⟩

private theorem disc_limit (q : Ultrafilter J) (f : Fns J L) :
    Tendsto (fun j ↦ ‖discEval j f‖) q
      (𝓝 (Ultrafilter.extend (boundedNorm f) q).val) := by
  have h := ((continuous_ultrafilter_extend (boundedNorm f)).subtypeVal.tendsto q).comp
    q.tendsto_pure_self
  simp only [Function.comp_def, ultrafilter_extend_pure] at h
  exact h

private def discVal (q : Ultrafilter J) : MulRingSeminorm (Fns J L) where
  toFun f := (Ultrafilter.extend (boundedNorm f) q).val
  map_zero' := tendsto_nhds_unique (disc_limit q 0) (by
    simp only [map_zero, norm_zero]; exact tendsto_const_nhds)
  map_one' := tendsto_nhds_unique (disc_limit q 1) (by
    simp only [map_one, norm_one]; exact tendsto_const_nhds)
  map_mul' f g := tendsto_nhds_unique (disc_limit q (f * g)) (by
    simp only [map_mul, norm_mul]; exact (disc_limit q f).mul (disc_limit q g))
  neg' f := tendsto_nhds_unique (disc_limit q (-f)) (by
    simp only [map_neg, norm_neg]; exact disc_limit q f)
  add_le' f g := le_of_tendsto_of_tendsto (disc_limit q (f + g))
    ((disc_limit q f).add (disc_limit q g))
    (Eventually.of_forall fun j ↦ by dsimp only; rw [map_add]; exact norm_add_le _ _)

private theorem discVal_limit (q : Ultrafilter J) (f : Fns J L) :
    Tendsto (fun j ↦ ‖discEval j f‖) q (𝓝 (discVal q f)) := disc_limit q f

private theorem discVal_eval (f : Fns J L) : Continuous fun q ↦ discVal q f :=
  (continuous_ultrafilter_extend (boundedNorm f)).subtypeVal

private theorem discVal_ultra (q : Ultrafilter J) (f g : Fns J L) :
    discVal q (f + g) ≤ max (discVal q f) (discVal q g) :=
  le_of_tendsto_of_tendsto (discVal_limit q _) ((discVal_limit q f).max (discVal_limit q g))
    (Eventually.of_forall fun j ↦ by dsimp only; rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _)

private theorem discVal_const (q : Ultrafilter J) (a : L) : discVal q (discConst J a) = ‖a‖ :=
  tendsto_nhds_unique (discVal_limit q _) (tendsto_const_nhds (x := ‖a‖))

private theorem discVal_pure (j : J) (f : Fns J L) : discVal (pure j) f = ‖discEval j f‖ :=
  congrArg Subtype.val (ultrafilter_extend_pure (boundedNorm f) j)

private def discGauss (t : Fns J L) (a : L) (q : Ultrafilter J) : Prop :=
  ∀ b : L, discVal q (t - discConst J b) = max (discVal q (t - discConst J a)) ‖a - b‖

private theorem discGauss_closed (t : Fns J L) (a : L) :
    IsClosed {q | discGauss t a q} := by
  simp only [discGauss, Set.ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_eq (discVal_eval _)
    ((discVal_eval _).max continuous_const)

private theorem discGauss_pure (t : Fns J L) (j : J) :
    discGauss t (discEval j t) (pure j) := by
  intro b
  rw [discVal_pure, discVal_pure, map_sub, map_sub]
  have he (x : L) : discEval j (discConst J x) = x := rfl
  rw [he, he, sub_self, norm_zero, max_eq_right (norm_nonneg _)]

-- Approach a radius from below. Every fixed exceptional distance is
-- eventually avoided, so a single limit works for all linear factors.
private theorem discGauss_exists (t : Fns J L) (a : L) {s : ℝ} (hs : 0 ≤ s)
    (hl : ∀ z : L, ‖z‖ ≤ s → ∃ j, discEval j t = a + z) :
    ∃ q, discGauss t a q ∧ discVal q (t - discConst J a) = s := by
  rcases hs.eq_or_lt with rfl | hs'
  · obtain ⟨j, hj⟩ := hl 0 (norm_zero.le)
    rw [add_zero] at hj
    subst a
    refine ⟨pure j, discGauss_pure t j, ?_⟩
    rw [discVal_pure, map_sub, show discEval j (discConst J (discEval j t)) = discEval j t from rfl,
      sub_self, norm_zero]
  have h (x : ℝ) : ∃ j, x < s → x < ‖discEval j t - a‖ ∧ ‖discEval j t - a‖ < s := by
    by_cases hx : x < s
    · obtain ⟨z, hz, hz'⟩ := NormedField.exists_lt_norm_lt_of_isAlgClosed L
        (le_max_left 0 x) (max_lt hs' hx)
      obtain ⟨j, hj⟩ := hl z hz'.le
      exact ⟨j, fun _ ↦ by rw [hj, add_sub_cancel_left]; exact ⟨(le_max_right _ _).trans_lt hz, hz'⟩⟩
    · exact ⟨(hl 0 (norm_zero.trans_le hs)).choose, fun h ↦ (hx h).elim⟩
  choose j hj using h
  let q := (Ultrafilter.of (𝓝[<] s)).map j
  have he : ∀ᶠ x in 𝓝[<] s, x < s := self_mem_nhdsWithin
  have hq : Tendsto (fun i ↦ ‖discEval i t - a‖) q (𝓝 s) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine Tendsto.mono_left (tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩)
      (Ultrafilter.of_le _)
    · filter_upwards [he, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx hx'
      exact lt_trans hx' (hj x hx).1
    · exact he.mono fun x hx ↦ (hj x hx).2.trans hr
  have ha : discVal q (t - discConst J a) = s := by
    apply tendsto_nhds_unique (discVal_limit q _)
    simp only [map_sub]
    exact hq
  refine ⟨q, fun b ↦ ?_, ha⟩
  rw [ha]
  apply tendsto_nhds_unique (discVal_limit q _)
  refine (hq.max tendsto_const_nhds).congr' ?_
  have hne : ∀ᶠ i in (q : Filter J), ‖discEval i t - a‖ ≠ ‖a - b‖ := by
    rcases lt_or_ge ‖a - b‖ s with hb | hb
    · exact (hq.eventually (lt_mem_nhds hb)).mono fun _ h ↦ ne_of_gt h
    · rw [Ultrafilter.coe_map, eventually_map]
      exact (he.filter_mono (Ultrafilter.of_le _)).mono fun x hx ↦ ((hj x hx).2.trans_le hb).ne
  filter_upwards [hne] with i hi
  rw [map_sub]
  exact (IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _ hi).symm

private theorem discVal_poly {t f : Fns J L} (P : L[X])
    (hf : ∀ j, discEval j f = P.eval (discEval j t)) (q : Ultrafilter J) :
    discVal q f = ‖P.leadingCoeff‖ *
      (P.roots.map fun c ↦ discVal q (t - discConst J c)).prod := by
  have he : f = discConst J P.leadingCoeff * (P.roots.map fun c ↦ t - discConst J c).prod := by
    apply Subtype.ext
    funext j
    suffices discEval j f = discEval j
        (discConst J P.leadingCoeff * (P.roots.map fun c ↦ t - discConst J c).prod) from this
    rw [hf, (IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, map_multiset_prod,
      Multiset.map_map]
    simp only [Function.comp_def, map_sub]
    rfl
  rw [he, map_mul, discVal_const, map_multiset_prod, Multiset.map_map]
  rfl

private theorem discGauss_dominates {t f : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) (P : L[X]) (hf : ∀ j, discEval j f = P.eval (discEval j t)) :
    ‖P.eval a‖ ≤ discVal q f := by
  rw [discVal_poly P hf, (IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul,
    Multiset.norm_prod, Multiset.map_map]
  exact mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _
    (fun _ _ ↦ norm_nonneg _) fun b _ ↦ (le_max_right _ _).trans_eq (hq b).symm) (norm_nonneg _)

private theorem discGauss_pow {t : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) (n : ℕ) : discGauss (t ^ n) (a ^ n) q := by
  intro b
  have h (c : L) : ‖a ^ n - c‖ ≤ discVal q (t ^ n - discConst J c) := by
    have hp := discGauss_dominates (f := t ^ n - discConst J c) hq (X ^ n - Polynomial.C c)
      (fun j ↦ by rw [map_sub, map_pow, eval_sub, eval_C, eval_pow, eval_X]; rfl)
    rwa [eval_sub, eval_C, eval_pow, eval_X] at hp
  have hu (x y : L) : discVal q (t ^ n - discConst J y) ≤
      max (discVal q (t ^ n - discConst J x)) ‖x - y‖ := by
    have hi := discVal_ultra q (t ^ n - discConst J x) (discConst J (x - y))
    rw [discVal_const, map_sub, sub_add_sub_cancel] at hi
    exact hi
  apply le_antisymm (hu _ _)
  have h' := hu b (a ^ n)
  rw [norm_sub_rev] at h'
  exact max_le (h'.trans (max_le le_rfl (h b))) (h b)

-- The image radius under the power map. The root a contributes the
-- factor s, so the product is strictly increasing even at a multiple root.
private def powerRadius (a : L) (d : ℕ) (s : ℝ) :=
  ((X ^ d - Polynomial.C (a ^ d)).roots.map fun b ↦ max s ‖a - b‖).prod

private theorem powerRadius_root (a : L) {d : ℕ} (hd : d ≠ 0) :
    ∃ m, (X ^ d - Polynomial.C (a ^ d)).roots = a ::ₘ m := by
  apply Multiset.exists_cons_of_mem
  rw [mem_roots (monic_X_pow_sub_C _ hd).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
    eval_C, sub_self]

private theorem powerRadius_zero (a : L) {d : ℕ} (hd : d ≠ 0) : powerRadius a d 0 = 0 := by
  obtain ⟨m, hm⟩ := powerRadius_root a hd
  rw [powerRadius, hm, Multiset.map_cons, Multiset.prod_cons, sub_self, norm_zero,
    max_self, zero_mul]

private theorem discNorm_sub (a b : L) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

private theorem powerRadius_outer (a : L) {d : ℕ} (hd : d ≠ 0) {R : ℝ} (ha : ‖a‖ ≤ R) :
    powerRadius a d R = R ^ d := by
  let P := X ^ d - Polynomial.C (a ^ d)
  have h : (P.roots.map fun b ↦ max R ‖a - b‖) = P.roots.map fun _ ↦ R := by
    apply Multiset.map_congr rfl
    intro b hb
    have he : b ^ d = a ^ d := by
      rw [mem_roots (monic_X_pow_sub_C _ hd).ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X,
        eval_C, sub_eq_zero] at hb
      exact hb
    have hn : ‖b‖ = ‖a‖ := by
      rw [← pow_left_inj₀ (norm_nonneg b) (norm_nonneg a) hd, ← norm_pow, ← norm_pow, he]
    exact max_eq_left ((discNorm_sub a b).trans (max_le ha (hn.trans_le ha)))
  have hc : P.roots.card = d := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans
    (natDegree_X_pow_sub_C _)
  exact (congrArg Multiset.prod h).trans (by
    rw [Multiset.map_const', Multiset.prod_replicate, hc])

private theorem discGauss_radius {t : Fns J L} {q : Ultrafilter J} {a : L}
    (hq : discGauss t a q) {d : ℕ} (hd : d ≠ 0) :
    discVal q (t ^ d - discConst J (a ^ d)) =
      powerRadius a d (discVal q (t - discConst J a)) := by
  rw [discVal_poly (t := t) (X ^ d - Polynomial.C (a ^ d))
    (fun j ↦ by rw [map_sub, map_pow, eval_sub, eval_pow, eval_X, eval_C]; rfl),
    (monic_X_pow_sub_C _ hd).leadingCoeff, norm_one, one_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ ↦ hq b)

private theorem discGauss_lift (t : Fns J L) (a : L) {d : ℕ} (hd : d ≠ 0)
    {R : ℝ} (ha : ‖a‖ ≤ R) (hl : ∀ z : L, ‖z‖ ≤ R → ∃ j, discEval j t = z)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (R ^ d)) :
    ∃ q, discGauss t a q ∧ discVal q (t ^ d - discConst J (a ^ d)) = r := by
  have hc : Continuous (powerRadius a d) :=
    continuous_multiset_prod _ fun _ _ ↦ continuous_id.max continuous_const
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc ((norm_nonneg a).trans ha)
    hc.continuousOn (show r ∈ Set.Icc (powerRadius a d 0) (powerRadius a d R) by
      rw [powerRadius_zero a hd, powerRadius_outer a hd ha]; exact hr)
  obtain ⟨q, hq, hqs⟩ := discGauss_exists t a hs fun z hz ↦
    hl _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (hz.trans hs')))
  exact ⟨q, hq, by rw [discGauss_radius hq hd, hqs, he]⟩

/-- Bounded coordinates on a set of compatible roots. Each projection
covers its full closed disc, which allows the finite-level construction. -/
private structure RootDisc (J L : Type u) [NontriviallyNormedField L] where
  p : ℕ
  pos : 0 < p
  t : ℕ → Fns J L
  step : ∀ n, t (n + 1) ^ p = t n
  R : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ R n
  small : ∀ n, R n < 1
  pow : ∀ n, R n ^ (p ^ n) = R 0
  bound : ∀ n, ‖t n‖ ≤ R n
  lift : ∀ n (z : L), ‖z‖ ≤ R n → ∃ j, discEval j (t n) = z

private theorem disc_iterate {A : Type*} [Monoid A] {p : ℕ} {t : ℕ → A}
    (ht : ∀ n, t (n + 1) ^ p = t n) (n i : ℕ) : t (n + i) ^ (p ^ i) = t n := by
  induction i with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ i ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, ht, ih]

private theorem disc_tower {p : ℕ} (hp : 0 < p) (n : ℕ) (z : L) :
    ∃ x : ℕ → L, (∀ i, x (i + 1) ^ p = x i) ∧ x n = z := by
  choose r hr using fun a : L ↦ IsAlgClosed.exists_pow_nat_eq a hp
  induction n with
  | zero =>
    refine ⟨fun i ↦ r^[i] z, fun i ↦ ?_, rfl⟩
    dsimp only
    rw [Function.iterate_succ_apply', hr]
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := ih
    exact ⟨fun i ↦ Nat.casesOn i (x 0 ^ p) x, fun i ↦ by
      cases i with
      | zero => rfl
      | succ i => exact hx i, h⟩

private theorem rootDisc_exists {p : ℕ} (hp : 0 < p) (a b : ℕ → L)
    (ha : ∀ i, a (i + 1) ^ p = a i) (hb : ∀ i, b (i + 1) ^ p = b i)
    (ha₀ : ‖a 0‖ < 1) (hb₀ : ‖b 0‖ < 1) :
    ∃ (J : Type u) (D : RootDisc J L) (j k : J), D.p = p ∧
      (∀ n, discEval j (D.t n) = a n) ∧ ∀ n, discEval k (D.t n) = b n := by
  let R (n : ℕ) := max ‖a n‖ ‖b n‖
  have hR (n) : 0 ≤ R n := (norm_nonneg _).trans (le_max_left _ _)
  have hpow (n) : R n ^ (p ^ n) = R 0 := by
    have h (x : ℕ → L) (hx : ∀ i, x (i + 1) ^ p = x i) : ‖x n‖ ^ (p ^ n) = ‖x 0‖ := by
      simpa only [zero_add, norm_pow] using congrArg norm (disc_iterate hx 0 n)
    rcases le_total ‖a n‖ ‖b n‖ with hle | hle
    · have hle' := pow_le_pow_left₀ (norm_nonneg _) hle (p ^ n)
      rw [h a ha, h b hb] at hle'
      dsimp only [R]
      rw [max_eq_right hle, max_eq_right hle', h b hb]
    · have hle' := pow_le_pow_left₀ (norm_nonneg _) hle (p ^ n)
      rw [h b hb, h a ha] at hle'
      dsimp only [R]
      rw [max_eq_left hle, max_eq_left hle', h a ha]
  have hsmall (n) : R n < 1 := lt_of_not_ge fun h ↦
    (max_lt ha₀ hb₀).not_ge ((one_le_pow₀ h).trans_eq (hpow n))
  let J := {x : ℕ → L // (∀ i, x (i + 1) ^ p = x i) ∧ ‖x 0‖ ≤ R 0}
  have hbound (n) (j : J) : ‖j.val n‖ ≤ R n := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (hR n) (pow_ne_zero n hp.ne'), ← norm_pow,
      hpow, show j.val n ^ (p ^ n) = j.val 0 by
        simpa only [zero_add] using disc_iterate j.property.1 0 n]
    exact j.property.2
  let t (n : ℕ) : Fns J L := ⟨fun j ↦ j.val n, memℓp_infty_iff.mpr
    ⟨R n, by rintro _ ⟨j, rfl⟩; exact hbound n j⟩⟩
  have hl (n) (z : L) (hz : ‖z‖ ≤ R n) : ∃ j, discEval j (t n) = z := by
    obtain ⟨x, hx, he⟩ := disc_tower hp n z
    have h := pow_le_pow_left₀ (norm_nonneg _) hz (p ^ n)
    rw [hpow, ← norm_pow, ← he,
      show x n ^ (p ^ n) = x 0 by simpa only [zero_add] using disc_iterate hx 0 n] at h
    exact ⟨⟨x, hx, h⟩, he⟩
  exact ⟨J, ⟨p, hp, t, fun n ↦ lp.ext (funext fun j ↦ j.property.1 n), R, hR, hsmall,
    hpow, fun n ↦ lp.norm_le_of_forall_le (hR n) (hbound n), hl⟩, ⟨a, ha, le_max_left _ _⟩,
    ⟨b, hb, le_max_right _ _⟩, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace RootDisc

private theorem t_pow (D : RootDisc J L) (n : ℕ) : D.t n ^ (D.p ^ n) = D.t 0 := by
  simpa only [zero_add] using disc_iterate D.step 0 n

private theorem center_le (D : RootDisc J L) (j : J) (n : ℕ) : ‖discEval j (D.t n)‖ ≤ D.R n :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero (D.t n) j).trans (D.bound n)

private def onBranch (D : RootDisc J L) (j : J) (q : Ultrafilter J) :=
  ∀ n, discGauss (D.t n) (discEval j (D.t n)) q

private def radius (D : RootDisc J L) (j : J) (q : Ultrafilter J) (n : ℕ) :=
  discVal q (D.t n - discConst J (discEval j (D.t n)))

-- The closed conditions at successive levels are nested by discGauss_pow.
-- Each finite stage realizes the prescribed radius at level zero.
private theorem branch_exists (D : RootDisc J L) (j : J) (r : Set.Icc 0 (D.R 0)) :
    ∃ q, D.onBranch j q ∧ D.radius j q 0 = r.val := by
  let s (n : ℕ) := {q | discGauss (D.t n) (discEval j (D.t n)) q ∧ D.radius j q 0 = r.val}
  have closed (n) : IsClosed (s n) :=
    (discGauss_closed _ _).inter (isClosed_eq (discVal_eval _) continuous_const)
  have sub (n) : s (n + 1) ⊆ s n := by
    rintro q ⟨hq, hr⟩
    have h := discGauss_pow hq D.p
    rw [← map_pow, D.step] at h
    exact ⟨h, hr⟩
  have ne (n) : (s n).Nonempty := by
    obtain ⟨q, hq, hr⟩ := discGauss_lift (D.t n) _ (pow_ne_zero n D.pos.ne')
      (D.center_le j n) (D.lift n) (r := r.val) (by rw [D.pow]; exact r.property)
    rw [← map_pow, D.t_pow] at hr
    exact ⟨q, hq, hr⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s sub ne (closed 0).isCompact closed
  exact ⟨q, fun n ↦ (Set.mem_iInter.mp hq n).1, (Set.mem_iInter.mp hq 0).2⟩

end RootDisc

/-- Realize a seminorm by a complete field for which bounded integers
imply the ultrametric inequality. -/
public theorem completeRealization {R : Type u} [CommRing R] (p : MulRingSeminorm R)
    (hn : ∀ n : ℕ, p n ≤ 1) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (f : R →+* K), ∀ a, ‖f a‖ = p a := by
  obtain ⟨L, _, f, h⟩ := realize p
  let K := UniformSpace.Completion L
  let g := (algebraMap L K).comp f
  have hg (a) : ‖g a‖ = p a := by rw [RingHom.comp_apply, norm_algebraMap', h]
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    fun n ↦ by rw [← map_natCast g, hg]; exact hn n
  exact ⟨K, inferInstance, inferInstance, inferInstance, g, hg⟩

private theorem moveTower {p : ℕ} (hp : 0 < p) (a : ℕ → L)
    (ha : ∀ n, a (n + 1) ^ p = a n) (h₀ : ‖a 0‖ < 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ ‖a 0‖) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (f : L →+* K) (b : ℕ → K), (∀ z, ‖f z‖ = ‖z‖) ∧
      (∀ n, b (n + 1) ^ p = b n) ∧ ‖b 0‖ = ‖a 0‖ ∧ ‖b 0 - f (a 0)‖ = r ∧
      ∀ n, Gauss f (b n - f (a n)) := by
  obtain ⟨J, D, j, _, he, hj, _⟩ := rootDisc_exists hp a a ha ha h₀ h₀
  have hR := hr'.trans ((congrArg norm (hj 0).symm).trans_le (D.center_le j 0))
  obtain ⟨q, hq, hd⟩ := D.branch_exists j ⟨r, hr, hR⟩
  obtain ⟨K, _, _, _, e, hn⟩ := completeRealization (discVal (L := L) q) (fun n ↦ by
    rw [← map_natCast (discConst (L := L) J), discVal_const]
    exact IsUltrametricDist.norm_natCast_le_one _ _)
  let f := e.comp (discConst J)
  have hf (z) : ‖f z‖ = ‖z‖ := (hn _).trans (discVal_const q z)
  let b := fun n ↦ e (D.t n)
  have hd' : ‖b 0 - f (a 0)‖ = r := by
    rw [← hj, RingHom.comp_apply, show b 0 = e (D.t 0) from rfl, ← map_sub, hn]
    exact hd
  have hg (n) (z : L) : ‖b n - f z‖ = max ‖b n - f (a n)‖ ‖a n - z‖ := by
    rw [← hj, RingHom.comp_apply, RingHom.comp_apply, show b n = e (D.t n) from rfl,
      ← map_sub, ← map_sub, hn, hn]
    exact hq n z
  refine ⟨K, inferInstance, inferInstance, inferInstance, f, b, hf, fun n ↦ ?_, ?_, hd', fun n ↦ ?_⟩
  · rw [← he]
    exact (map_pow e _ _).symm.trans (congrArg e (D.step n))
  · simpa only [map_zero, sub_zero, hd', max_eq_right hr'] using hg 0 0
  · apply gauss_linear f hf
    intro z
    rw [sub_sub, ← map_add, hg n (a n + z), sub_add_cancel_left, norm_neg]

end Disc

/-- A point of the finite algebra can be kept as a field of constants while
the tower is moved to the Gauss point of any specified zeroth radius. -/
public theorem gaussTower {E : Type u} [CommRing E] (y : MulRingSeminorm E)
    (hn : ∀ n : ℕ, y n ≤ 1) {p : ℕ} (hp : 0 < p) (t : ℕ → E)
    (ht : ∀ n, t (n + 1) ^ p = t n) (h₀ : 0 < y (t 0)) (h₁ : y (t 0) < 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ y (t 0)) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (f : E →+* K) (b : ℕ → K), (∀ z, ‖f z‖ = y z) ∧
      (∀ n, b (n + 1) ^ p = b n) ∧ ‖b 0‖ = y (t 0) ∧ ‖b 0 - f (t 0)‖ = r ∧
      ∀ n, Gauss f (b n - f (t n)) := by
  obtain ⟨L, _, _, _, i, hi⟩ := completeRealization y hn
  let : NontriviallyNormedField L := .mk
    ⟨(i (t 0))⁻¹, by rw [norm_inv, hi]; exact (one_lt_inv₀ h₀).2 h₁⟩
  let A := AlgebraicClosure L
  let : NormedField A := spectralNorm.normedField L A
  let : NormedAlgebra L A := spectralNorm.normedAlgebra L A
  have : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := L) (L := A))
  let j := (algebraMap L A).comp i
  have hj (a) : ‖j a‖ = y a := by rw [RingHom.comp_apply, norm_algebraMap', hi]
  let : NontriviallyNormedField A := .mk
    ⟨(j (t 0))⁻¹, by rw [norm_inv, hj]; exact (one_lt_inv₀ h₀).2 h₁⟩
  obtain ⟨K, _, _, _, f, b, hf, hb, he, hd, hg⟩ :=
    moveTower hp (fun n ↦ j (t n)) (fun n ↦ by rw [← map_pow, ht])
      ((hj _).trans_lt h₁) r hr (hr'.trans_eq (hj _).symm)
  exact ⟨K, inferInstance, inferInstance, inferInstance, f.comp j, b,
    fun z ↦ (hf _).trans (hj z), hb, he.trans (hj _), hd, fun n ↦ (hg n).comp j⟩

end Masullo.PartIV.Chapter1.Torsion
