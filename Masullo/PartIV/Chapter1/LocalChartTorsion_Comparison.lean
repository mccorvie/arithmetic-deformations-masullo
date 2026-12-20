module

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import Masullo.PartIV.Chapter1.LocalChartTorsion_Arcs
import Masullo.PartIV.Chapter1.LocalChartTorsion_Comparison_Imports

/-! Complete IV.1.4.2.1, p. 386. Comparison of two Gauss evaluations of a
Laurent algebra, keeping track also of one point of a finite algebra over it. -/

public section
noncomputable section
namespace Masullo.PartIV.Chapter1.Torsion
open Polynomial Filter Topology
universe u

variable {A E F K L : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing E] [Algebra A E] [Field F] [NormedField K] [NormedField L]

/-- Data used from a mixed chart. Finite Laurent sums in these roots are dense. -/
structure Coordinates (A F : Type u) [CommRing A] [TopologicalSpace A] [Field F] where
  c : F →+* A
  t : ℕ → A
  p : ℕ
  step : ∀ n, t (n + 1) ^ p = t n
  pos : 0 < p
  unit : ∀ n, IsUnit (t n)
  dense : ∀ R : Subring A, IsClosed (R : Set A) → (∀ z, c z ∈ R) →
    (∀ n a b (w : A), w * t n ^ a = t n ^ b → w ∈ R) → ∀ w, w ∈ R

/-- The difference of the two evaluations is Gauss at every finite level.
The first evaluation includes the finite algebra in its coefficients. -/
structure Motion (D : Coordinates A F) (f : E →+* K) (g : A →+* K) : Prop where
  base : ∀ z, g (D.c z) = f (algebraMap A E (D.c z))
  cont : Continuous g
  gauss : ∀ n, Gauss f (g (D.t n) - f (algebraMap A E (D.t n)))

section
variable {f : E →+* K} {i : E →+* L} {g : A →+* K} {j : A →+* L}
  {D : Coordinates A F}

private theorem term_bound [IsUltrametricDist K] (f : E →+* K) (x : K) (P : E[X]) :
    ∃ n, ‖P.eval₂ f x‖ ≤ ‖f (P.coeff n)‖ * ‖x‖ ^ n := by
  rw [eval₂_eq_sum_range]
  obtain ⟨n, _, hn⟩ := IsUltrametricDist.isNonarchimedean_norm.finset_image_add_of_nonempty
    (fun n ↦ f (P.coeff n) * x ^ n) (Finset.nonempty_range_add_one (n := P.natDegree))
  exact ⟨n, hn.trans_eq (by rw [norm_mul, norm_pow])⟩

private theorem compare_eval [IsUltrametricDist K] {x : K} {y : L}
    (he : ∀ a, ‖f a‖ = ‖i a‖) (hy : Gauss i y) (h : ‖x‖ ≤ ‖y‖) (P : E[X]) :
    ‖P.eval₂ f x‖ ≤ ‖P.eval₂ i y‖ := by
  obtain ⟨n, hn⟩ := term_bound f x P
  rw [he] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) h n)
    (norm_nonneg _)).trans (hy P n))

-- A displacement only grows in norm if the norm of its image by the
-- power map grows as well. Apply the Gauss inequality to the difference polynomial.
private theorem compare_radius [IsUltrametricDist L] {x : K} {y : L}
    (he : ∀ a, ‖f a‖ = ‖i a‖) (hx : Gauss f x) (_hy : Gauss i y)
    (a : E) {d : ℕ} (hd : d ≠ 0)
    (h : ‖(x + f a) ^ d - f a ^ d‖ ≤ ‖(y + i a) ^ d - i a ^ d‖) :
    ‖x‖ ≤ ‖y‖ := by
  let P := (X + C a) ^ d - C (a ^ d)
  have hP (k : E →+* K) (z : K) : P.eval₂ k z = (z + k a) ^ d - k a ^ d := by
    simp only [P, eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_C, map_pow]
  have hp : ‖P.eval₂ f x‖ ≤ ‖P.eval₂ i y‖ := by
    rw [hP]
    simpa only [P, eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_C, map_pow] using h
  have h0 : P.coeff 0 = 0 := by
    simp only [coeff_zero_eq_eval_zero, P, eval_sub, eval_pow, eval_add, eval_X, eval_C, zero_add,
      sub_self]
  by_contra! hlt
  have hpos : 0 < ‖P.eval₂ f x‖ := by
    have ht := hx P d
    have hc : P.coeff d = 1 := by
      have : Nontrivial E := f.domain_nontrivial
      rw [coeff_sub, coeff_C, ite_eq_right hd, sub_zero]
      simpa only [natDegree_pow_X_add_C] using ((monic_X_add_C a).pow d).coeff_natDegree
    rw [hc, map_one, norm_one, one_mul] at ht
    exact (pow_pos ((norm_nonneg _).trans_lt hlt) d).trans_le ht
  obtain ⟨n, hn⟩ := term_bound i y P
  have hu := hp.trans hn
  have hc := (pos_of_mul_pos_left (hpos.trans_le hu) (pow_nonneg (norm_nonneg y) n))
  have hn0 : n ≠ 0 := by
    intro e
    rw [e, h0, map_zero, norm_zero] at hc
    exact lt_irrefl _ hc
  have ht := hx P n
  rw [he] at ht
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) hn0) hc).not_ge
    (ht.trans hu)

private theorem tower_pow (D : Coordinates A F) (n k : ℕ) :
    D.t (n + k) ^ (D.p ^ k) = D.t n := by
  induction k with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, D.step, ih]

private theorem radii [IsUltrametricDist L] (hf : Motion D f g) (hi : Motion D i j)
    (he : ∀ a, ‖f a‖ = ‖i a‖)
    (h : ‖g (D.t 0) - f (algebraMap A E (D.t 0))‖ ≤
      ‖j (D.t 0) - i (algebraMap A E (D.t 0))‖) (n : ℕ) :
    ‖g (D.t n) - f (algebraMap A E (D.t n))‖ ≤
      ‖j (D.t n) - i (algebraMap A E (D.t n))‖ := by
  apply compare_radius he (hf.gauss n) (hi.gauss n) (algebraMap A E (D.t n))
    (pow_ne_zero n D.pos.ne')
  have ht : D.t n ^ (D.p ^ n) = D.t 0 := by simpa only [zero_add] using tower_pow D 0 n
  simp only [sub_add_cancel, ← map_pow, ht]
  exact h

private def polynomials (D : Coordinates A F) (f : E →+* K) (g : A →+* K)
    (i : E →+* L) (j : A →+* L) : Subring (K × L) where
  carrier := {w | ∀ᶠ n in atTop, ∃ P : E[X],
    P.eval₂ f (g (D.t n)) = w.1 ∧ P.eval₂ i (j (D.t n)) = w.2}
  zero_mem' := Eventually.of_forall fun _ ↦ ⟨0, eval₂_zero _ _, eval₂_zero _ _⟩
  one_mem' := Eventually.of_forall fun _ ↦ ⟨1, eval₂_one _ _, eval₂_one _ _⟩
  neg_mem' hu := hu.mono fun _ ⟨P, hx, hy⟩ ↦
    ⟨-P, by rw [eval₂_neg, hx]; rfl, by rw [eval₂_neg, hy]; rfl⟩
  add_mem' hu hv := (hu.and hv).mono fun _ ⟨⟨P, hx, hy⟩, ⟨Q, hx', hy'⟩⟩ ↦
    ⟨P + Q, by rw [eval₂_add, hx, hx']; rfl, by rw [eval₂_add, hy, hy']; rfl⟩
  mul_mem' hu hv := (hu.and hv).mono fun _ ⟨⟨P, hx, hy⟩, ⟨Q, hx', hy'⟩⟩ ↦
    ⟨P * Q, by rw [eval₂_mul, hx, hx']; rfl, by rw [eval₂_mul, hy, hy']; rfl⟩

private def fractions (R : Subring (K × L)) : Subring (K × L) where
  carrier := {w | ∃ d ∈ R, 0 < ‖d.1‖ ∧ ‖d.1‖ = ‖d.2‖ ∧ w * d ∈ R}
  one_mem' := ⟨1, R.one_mem, by simp, by simp, by rw [one_mul]; exact R.one_mem⟩
  zero_mem' := ⟨1, R.one_mem, by simp, by simp, by rw [zero_mul]; exact R.zero_mem⟩
  neg_mem' := by
    rintro x ⟨d, hd, h, he, hx⟩
    exact ⟨d, hd, h, he, by rw [neg_mul]; exact R.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨d, hd, h, he, hx⟩ ⟨c, hc, h', he', hy⟩
    refine ⟨d*c, R.mul_mem hd hc, by rw [Prod.fst_mul, norm_mul]; exact mul_pos h h',
      by rw [Prod.fst_mul, Prod.snd_mul, norm_mul, norm_mul, he, he'], ?_⟩
    rw [add_mul, ← mul_assoc, mul_left_comm y]
    exact R.add_mem (R.mul_mem hx hc) (R.mul_mem hd hy)
  mul_mem' := by
    rintro x y ⟨d, hd, h, he, hx⟩ ⟨c, hc, h', he', hy⟩
    refine ⟨d*c, R.mul_mem hd hc, by rw [Prod.fst_mul, norm_mul]; exact mul_pos h h',
      by rw [Prod.fst_mul, Prod.snd_mul, norm_mul, norm_mul, he, he'], ?_⟩
    rw [mul_mul_mul_comm]
    exact R.mul_mem hx hy

private theorem frac_mem {R : Subring (K × L)} {w} (hw : w ∈ R) :
    w ∈ (fractions R).topologicalClosure :=
  (fractions R).le_topologicalClosure ⟨1, R.one_mem, by simp, by simp, by rw [mul_one]; exact hw⟩

private theorem frac_le {R : Subring (K × L)} (hle : ∀ w ∈ R, ‖w.1‖ ≤ ‖w.2‖) :
    ∀ w ∈ (fractions R).topologicalClosure, ‖w.1‖ ≤ ‖w.2‖ := by
  refine fun w hw ↦ closure_minimal (s := (fractions R : Set (K × L))) ?_
    (isClosed_le continuous_fst.norm continuous_snd.norm) hw
  rintro a ⟨d, hd, h, he, ha⟩
  have hh := hle _ ha
  rw [Prod.fst_mul, Prod.snd_mul, norm_mul, norm_mul, ← he] at hh
  exact le_of_mul_le_mul_right hh h

private theorem root_norm (D : Coordinates A F) (g : A →+* K) (j : A →+* L)
    (h : ‖g (D.t 0)‖ = ‖j (D.t 0)‖) (n : ℕ) : ‖g (D.t n)‖ = ‖j (D.t n)‖ := by
  have ht : D.t n ^ (D.p ^ n) = D.t 0 := by simpa only [zero_add] using tower_pow D 0 n
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero n D.pos.ne'),
    ← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ht]
  exact h

/-- A common ring of pairs on which the two evaluations are ordered.
It contains both the constants from the finite algebra and the entire
moving chart, by Laurent density. -/
theorem Motion.compare [IsUltrametricDist K] [IsUltrametricDist L]
    (hf : Motion D f g) (hi : Motion D i j)
    (he : ∀ a, ‖f a‖ = ‖i a‖) (ht : ‖g (D.t 0)‖ = ‖j (D.t 0)‖)
    (h : ‖g (D.t 0) - f (algebraMap A E (D.t 0))‖ ≤
      ‖j (D.t 0) - i (algebraMap A E (D.t 0))‖) :
    ∃ R : Subring (K × L), (∀ b, (f b, i b) ∈ R) ∧ (∀ a, (g a, j a) ∈ R) ∧
      ∀ w ∈ R, ‖w.1‖ ≤ ‖w.2‖ := by
  let R := polynomials D f g i j
  let W := (fractions R).topologicalClosure
  have hc (b) : (f b, i b) ∈ R := Eventually.of_forall fun _ ↦ ⟨C b, eval₂_C _ _, eval₂_C _ _⟩
  have hr (n) : (g (D.t n), j (D.t n)) ∈ R := by
    refine (eventually_ge_atTop n).mono fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.le.dest hm
    refine ⟨X ^ (D.p ^ k), ?_, ?_⟩ <;> rw [eval₂_pow, eval₂_X, ← map_pow, tower_pow]
  refine ⟨W, fun b ↦ frac_mem (hc b), ?_, frac_le ?_⟩
  · refine D.dense (W.comap (g.prod j))
      ((fractions R).isClosed_topologicalClosure.preimage (hf.cont.prodMk hi.cont)) ?_ ?_
    · intro z
      change (g (D.c z), j (D.c z)) ∈ W
      rw [hf.base, hi.base]
      exact frac_mem (hc _)
    · intro n a b w hw
      apply (fractions R).le_topologicalClosure
      refine ⟨(g.prod j) (D.t n ^ a), by rw [map_pow]; exact R.pow_mem (hr n) a,
        norm_pos_iff.mpr (((D.unit n).pow a).map g).ne_zero, ?_, ?_⟩
      · change ‖g _‖ = ‖j _‖
        rw [map_pow, map_pow, norm_pow, norm_pow, root_norm D g j ht]
      · rw [← map_mul, hw, map_pow]
        exact R.pow_mem (hr n) b
  · intro w hw
    obtain ⟨n, P, hP, hQ⟩ := Filter.Eventually.exists hw
    have hl := compare_eval he (hi.gauss n) (radii hf hi he h n)
      (P.comp (X + C (algebraMap A E (D.t n))))
    simpa only [eval₂_comp, eval₂_add, eval₂_X, eval₂_C, sub_add_cancel, hP, hQ] using hl

/-- The stationary motion is the Gauss evaluation of radius zero. -/
private theorem Motion.center (D : Coordinates A F) (f : E →+* K)
    (hc : Continuous (f.comp (algebraMap A E))) :
    Motion D f (f.comp (algebraMap A E)) := by
  refine ⟨fun _ ↦ rfl, hc, fun n P m ↦ ?_⟩
  rw [RingHom.comp_apply, sub_self, eval₂_at_zero, norm_zero]
  cases m with
  | zero => rw [pow_zero, mul_one]
  | succ m => rw [zero_pow (Nat.succ_ne_zero m), mul_zero]; exact norm_nonneg _

/-- An element algebraic over the constants is unchanged under
specialization to the center of a Gauss disc. -/
theorem Motion.integral [IsUltrametricDist K] (hf : Motion D f g)
    (hc : Continuous (f.comp (algebraMap A E)))
    (ht : ‖f (algebraMap A E (D.t 0))‖ = ‖g (D.t 0)‖)
    (a : A) (ha : letI := (g.comp D.c).toAlgebra; IsIntegral F (g a)) :
    g a = f (algebraMap A E a) := by
  let u := f.comp (algebraMap A E)
  obtain ⟨R, hR, hg, hl⟩ := (Motion.center D f hc).compare hf (fun _ ↦ rfl) ht
    (by rw [RingHom.comp_apply, sub_self, norm_zero]; exact norm_nonneg _)
  let := (g.comp D.c).toAlgebra
  have hk (z : F) : (algebraMap F K z, algebraMap F K z) ∈ R := by
    change (g (D.c z), g (D.c z)) ∈ R
    rw [hf.base]
    exact hR _
  have spec {x y : K} (hxy : (x,y) ∈ R) (P : F[X]) (hy : aeval y P = 0) :
      aeval x P = 0 := by
    have h : (aeval x P, aeval y P) ∈ R := by
      rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range]
      have hs := R.sum_mem (t := Finset.range (P.natDegree + 1))
        (fun n _ ↦ R.mul_mem (hk (P.coeff n)) (R.pow_mem hxy n))
      convert hs using 1
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> rfl
    exact norm_le_zero_iff.mp ((hl _ h).trans_eq (by simp only [hy, norm_zero]))
  have hu : IsIntegral F (u a) := by
    obtain ⟨P, hm, he⟩ := ha
    exact ⟨P, hm, spec (hg a) P he⟩
  let z := g a - u a
  have hz : (0, z) ∈ R := by
    have hh : (u a, g a) - (u a, u a) ∈ R := R.sub_mem (hg a) (hR (algebraMap A E a))
    simpa only [Prod.mk_sub_mk, sub_self] using hh
  have he := spec hz (minpoly F z) (minpoly.aeval F z)
  rw [aeval_def, eval₂_at_zero, map_eq_zero] at he
  exact sub_eq_zero.mp ((minpoly.coeff_zero_eq_zero (ha.sub hu)).mp he)

/-- At zero radius the whole map is the center, by density. -/
theorem Motion.zero [IsUltrametricDist K] (hf : Motion D f g)
    (hc : Continuous (f.comp (algebraMap A E)))
    (h : ‖g (D.t 0) - f (algebraMap A E (D.t 0))‖ = 0) :
    ∀ a, g a = f (algebraMap A E a) := by
  let u := f.comp (algebraMap A E)
  have hr (n) : g (D.t n) = u (D.t n) := by
    have hh := radii hf (Motion.center D f hc) (fun _ ↦ rfl)
      (h.trans_le (norm_nonneg _)) n
    rw [RingHom.comp_apply, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hh
    exact hh
  refine D.dense (g.eqLocus u) (isClosed_eq hf.cont hc) hf.base ?_
  intro n a b w hw
  change g w = u w
  apply (((D.unit n).map u).pow a).mul_left_inj.mp
  rw [← map_pow, ← map_mul, hw, map_pow, ← hr, ← map_pow, ← map_mul, hw]
  rw [map_pow, map_pow, hr]

end

section
variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}

/-- Extend the paired norm comparison to rational values in the
completed residue field by approximating them by fractions. -/
theorem compare_residue (R : Subring (K × L)) (hle : ∀ w ∈ R, ‖w.1‖ ≤ ‖w.2‖)
    (x : RankOneSpectrum S ϖ ρ) (k : x.CompletedResidueField →+* K)
    (l : x.CompletedResidueField →+* L) (hk : Isometry k) (hl : Isometry l)
    (hr : ∀ a, (k (x.residueMap a), l (x.residueMap a)) ∈ R) :
    ∃ W : Subring (K × L), R ≤ W ∧ (∀ a, (k a, l a) ∈ W) ∧
      ∀ w ∈ W, ‖w.1‖ ≤ ‖w.2‖ := by
  let W := (fractions R).topologicalClosure
  refine ⟨W, fun _ ↦ frac_mem, ?_, frac_le hle⟩
  have hs : IsClosed {a | (k a, l a) ∈ W} :=
    (fractions R).isClosed_topologicalClosure.preimage (hk.continuous.prodMk hl.continuous)
  refine fun a ↦ closure_minimal ?_ hs (x.denseRange_residueFracMap a)
  rintro _ ⟨t, rfl⟩
  have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
  let A := S.carrier ⧸ x.kerIdeal
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective A t
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hc' : x.residueMap c ≠ 0 := by
    rw [← x.residueFracMap_mk]
    exact (map_ne_zero x.residueFracMap).mpr
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc)
  apply (fractions R).le_topologicalClosure
  refine ⟨_, hr c, norm_pos_iff.mpr ((map_ne_zero k).mpr hc'), ?_, ?_⟩
  · exact (hk.norm_map_of_map_zero (map_zero k) _).trans (hl.norm_map_of_map_zero (map_zero l) _).symm
  · have hm (a) : x.residueFracMap (algebraMap A (FractionRing A) (Ideal.Quotient.mk _ a)) =
        x.residueMap a := x.residueFracMap_mk a
    rw [map_div₀, hm b, hm c]
    simp only [map_div₀, Prod.mk_mul_mk,
      div_mul_cancel₀ _ ((map_ne_zero k).mpr hc'), div_mul_cancel₀ _ ((map_ne_zero l).mpr hc')]
    exact hr b

end
end Masullo.PartIV.Chapter1.Torsion
