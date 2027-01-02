module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Circle
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-!
# The two Artin–Schreier covers do not split over the circle

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `B∞ = C⟨T ^ (± 1 / p ^ ∞)⟩`. We
prove that neither `X ^ p - X = 1 / T♭` nor `X ^ p - X = 1 / (p♭ T♭)` has a solution in the tilt of
`B∞`. So the splitting in the tilt of the untilt `T` is a property of `T`, and it fails over the base.

The proof reduces a scaled solution modulo `p` and looks at its coefficients. The equation relates
the coefficients at `h` and `p h`, and it forces infinitely many nonzero coefficients along
`-1 / p, -1 / p ^ 2, …` in a finite sum.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open scoped NormedField Valued

section Coefficients

/-- In characteristic `p` the `p`-th power of a finite sum of monomials is computed on
coefficients. -/
theorem coeff_pow_smul {p : ℕ} [hp : Fact p.Prime] {R H : Type*} [CommRing R] [CharP R p]
    [AddCommGroup H] [HasUniqueDiv H] (f : AddMonoidAlgebra R H) (h : H) :
    (f ^ p).coeff (p • h) = f.coeff h ^ p := by
  classical
  have hp0 := hp.out.ne_zero
  have hinj : Function.Injective fun x : H => p • x := nsmul_right_injective hp0
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hchar : CharP (AddMonoidAlgebra R H) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [AddMonoidAlgebra.natCast_def, CharP.cast_eq_zero, AddMonoidAlgebra.single_zero]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_pow hp0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finsupp.zero_apply, zero_pow hp0]
  | add f g hf hg =>
    rw [add_pow_char, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg, add_pow_char]
  | single g r =>
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hg : g = h
    · rw [ite_eq_left hg, ite_eq_left (congrArg _ hg)]
    · rw [ite_eq_right hg, ite_eq_right fun e => hg (hinj e), zero_pow hp0]

/-- There is no finitely supported integral solution, modulo `p`, of the relation between the
coefficients at `h` and `p h` which comes from `z ^ p = δ ^ (p - 1) (z + T ^ g₀)`. -/
theorem no_finite_solution {p : ℕ} [hp : Fact p.Prime] {K H : Type*} [NormedField K]
    [IsUltrametricDist K] [AddCommGroup H] [HasUniqueDiv H] (c : H → K)
    (hfin : (Function.support c).Finite) (hc : ∀ h, ‖c h‖ ≤ 1) {δ : K} {ε : ℝ} (hε : ε < ‖δ‖ ^ p)
    (hδ : ‖δ‖ ≤ 1) (hε0 : 0 ≤ ε) (g : ℕ → H) (hg0 : g 0 ≠ 0) (hg : ∀ k, p • g (k + 1) = g k)
    (h0 : ∀ h, p • h = g 0 → ‖c h ^ p - δ ^ (p - 1) * (c (p • h) + 1)‖ ≤ ε)
    (h1 : ∀ h, p • h ≠ g 0 → ‖c h ^ p - δ ^ (p - 1) * c (p • h)‖ ≤ ε) : False := by
  have hp0 := hp.out.ne_zero
  have hε1 : ε < 1 := hε.trans_le (pow_le_one₀ (norm_nonneg _) hδ)
  have hδ0 : 0 < ‖δ‖ := by
    refine (norm_nonneg _).lt_of_ne fun h => ?_
    rw [← h, zero_pow hp0] at hε
    exact hε.not_ge hε0
  have hsucc : ‖δ‖ ^ p = ‖δ‖ ^ (p - 1) * ‖δ‖ := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  -- Two elements whose difference is smaller than one of them have the same norm.
  have heq {x y : K} (hxy : ‖x - y‖ ≤ ε) (hy : ε < ‖y‖) : ‖x‖ = ‖y‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - y) (y := y)
      (hxy.trans_lt hy).ne
    rwa [sub_add_cancel, max_eq_right (hxy.trans_lt hy).le] at h
  have hmul {m n : ℕ} {x : H} (hx : x ≠ 0) (h : m • x = n • x) : m = n :=
    IsAddTorsionFree.nsmul_left_injective hx h
  -- The coefficient at `g 0` is topologically nilpotent.
  have hsmall : ‖c (g 0)‖ < 1 := by
    refine (hc _).lt_of_ne fun hone => ?_
    have hall (j : ℕ) : ‖c (p ^ j • g 0)‖ = 1 := by
      induction j with
      | zero => rwa [pow_zero, one_smul]
      | succ j ih =>
        have hne : p • p ^ j • g 0 ≠ g 0 := fun h => by
          rw [smul_smul, ← pow_succ'] at h
          have h2 := hmul hg0 (h.trans (one_smul ℕ _).symm)
          exact absurd h2 (Nat.one_lt_pow j.succ_ne_zero hp.out.one_lt).ne'
        have h2 := h1 _ hne
        rw [norm_sub_rev] at h2
        have h3 := heq h2 (by rwa [norm_pow, ih, one_pow])
        rw [norm_pow, ih, one_pow, norm_mul, norm_pow, smul_smul, ← pow_succ'] at h3
        refine le_antisymm (hc _) ?_
        rw [← h3]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hδ)
    refine Set.infinite_range_of_injective (f := fun j : ℕ => p ^ j • g 0)
      (fun i j h => Nat.pow_right_injective hp.out.two_le (hmul hg0 h)) (hfin.subset ?_)
    rintro _ ⟨j, rfl⟩
    exact norm_ne_zero_iff.mp ((hall j).trans_ne one_ne_zero)
  have hgk (k : ℕ) : p ^ k • g k = g 0 := by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ, mul_smul, hg, ih]
  have hgne (k : ℕ) : g k ≠ 0 := fun h => hg0 (by rw [← hgk k, h, smul_zero])
  have hinj : Function.Injective g := by
    intro i j h
    by_contra hij
    wlog hlt : i < j generalizing i j
    · exact this h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
    have h2 := hgk j
    rw [← h, ← hgk i] at h2
    exact absurd (Nat.pow_right_injective hp.out.two_le (hmul (hgne i) h2)) (Ne.symm hij)
  -- The coefficients at `g 1, g 2, …` are bounded below by `δ`.
  have hlow (k : ℕ) : ‖δ‖ ≤ ‖c (g (k + 1))‖ := by
    induction k with
    | zero =>
      have h2 := h0 (g 1) (hg 0)
      rw [hg 0] at h2
      have h3 : ‖c (g 0) + 1‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hsmall.ne),
          norm_one, max_eq_right hsmall.le]
      have h4 : ‖δ ^ (p - 1) * (c (g 0) + 1)‖ = ‖δ‖ ^ (p - 1) := by
        rw [norm_mul, h3, mul_one, norm_pow]
      have h5 : ‖δ‖ ^ p ≤ ‖δ‖ ^ (p - 1) := by
        rw [hsucc]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hδ
      have h6 := heq h2 (h4 ▸ hε.trans_le h5)
      rw [norm_pow, h4] at h6
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp0).mp (h6 ▸ h5)
    | succ k ih =>
      have hne : p • g (k + 1 + 1) ≠ g 0 := by
        rw [hg]
        exact fun h => absurd (hinj h) k.succ_ne_zero
      have h2 := h1 _ hne
      rw [hg] at h2
      have h4 : ‖δ‖ ^ p ≤ ‖δ ^ (p - 1) * c (g (k + 1))‖ := by
        rw [norm_mul, norm_pow, hsucc]
        exact mul_le_mul_of_nonneg_left ih (pow_nonneg (norm_nonneg _) _)
      have h6 := heq h2 (hε.trans_le h4)
      rw [norm_pow] at h6
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp0).mp (h6 ▸ h4)
  refine Set.infinite_range_of_injective (f := fun k : ℕ => g (k + 1))
    (fun i j h => Nat.succ_injective (hinj h)) (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact norm_pos_iff.mp (hδ0.trans_le (hlow k))

end Coefficients

section Torus

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "H" => lattice q d

private theorem dvd_norm {x : O} (h : (q : O) ∣ x) : ‖(x : c.C)‖ ≤ ‖(q : c.C)‖ := by
  obtain ⟨y, rfl⟩ := h
  rw [Subring.coe_mul, norm_mul, Subring.coe_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Valued.integer.norm_le_one y)

/-- The scaled Artin–Schreier equation has no solution modulo `p` in the integral torus. -/
theorem no_torus_solution {δ : O} (hδ : ‖(q : c.C)‖ < ‖(δ : c.C)‖ ^ q) (g : ℕ → H)
    (hg0 : g 0 ≠ 0) (hg : ∀ k, q • g (k + 1) = g k) (z : Torus(q, O, H)) :
    ¬ (q : Torus(q, O, H)) ∣ z ^ q - algebraMap O _ (δ ^ (q - 1)) *
      (z + algebraMap (AddMonoidAlgebra O H) _ (AddMonoidAlgebra.single (g 0) 1)) := by
  classical
  intro hz
  obtain ⟨f, hf⟩ := approx (p := q) 1 z
  have hr : reduce H q O 1 z = reduce H q O 1 (algebraMap _ _ f) := by
    rw [← sub_eq_zero, ← map_sub, reduce_zero]
    exact hf
  let R' := O ⧸ Ideal.span {(q : O) ^ 1}
  let π : O →+* R' := Ideal.Quotient.mk _
  have hπ (x : O) : π x = 0 ↔ (q : O) ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
  have hn : Nontrivial R' := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
    rw [Ideal.span_singleton_eq_top, pow_one] at h
    exact c.nonunit.out h
  have hchar : CharP R' q := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast π, hπ])
  let F := AddMonoidAlgebra.mapRingHom H π f
  have hF : F ^ q = AddMonoidAlgebra.single 0 (π δ ^ (q - 1)) *
      (F + AddMonoidAlgebra.single (g 0) 1) := by
    have h : reduce H q O 1 (z ^ q - algebraMap O _ (δ ^ (q - 1)) *
        (z + algebraMap (AddMonoidAlgebra O H) _ (AddMonoidAlgebra.single (g 0) 1))) = 0 := by
      rw [reduce_zero, pow_one]
      exact hz
    rw [IsScalarTower.algebraMap_apply O (AddMonoidAlgebra O H) Torus(q, O, H), map_sub, map_mul,
      map_add, map_pow, hr, reduce_of, reduce_of, reduce_of, sub_eq_zero] at h
    rw [AddMonoidAlgebra.mapRingHom_single, map_one] at h
    refine h.trans (congrArg (· * _) ?_)
    rw [← map_pow]
    exact AddMonoidAlgebra.mapRingHom_single ..
  have hcoef (h : H) : π (f.coeff h) ^ q = π δ ^ (q - 1) *
      (π (f.coeff (q • h)) + if g 0 = q • h then 1 else 0) := by
    have h2 := coeff_pow_smul F h
    rw [hF, AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
    exact h2.symm
  refine no_finite_solution (fun h => (f.coeff h : c.C)) (δ := (δ : c.C)) (ε := ‖(q : c.C)‖)
    (f.coeff.support.finite_toSet.subset fun h hh => Finsupp.mem_support_iff.mpr fun hh' => hh ?_) (fun h => Valued.integer.norm_le_one _)
    hδ (Valued.integer.norm_le_one δ) (norm_nonneg _) g hg0 hg (fun h hh => ?_) fun h hh => ?_
  · exact congrArg (Subtype.val : O → c.C) hh'
  · have h2 := hcoef h
    rw [ite_eq_left hh.symm] at h2
    refine dvd_norm c (x := f.coeff h ^ q - δ ^ (q - 1) * (f.coeff (q • h) + 1)) ((hπ _).mp ?_)
    rw [map_sub, map_mul, map_add, map_pow, map_pow, map_one, h2, sub_self]
  · have h2 := hcoef h
    rw [ite_eq_right (Ne.symm hh), add_zero] at h2
    refine dvd_norm c (x := f.coeff h ^ q - δ ^ (q - 1) * f.coeff (q • h)) ((hπ _).mp ?_)
    rw [map_sub, map_mul, map_pow, map_pow, h2, sub_self]

/-- An Artin–Schreier equation with right side `b` has no solution in the tilt, if a scaling of `b`
has the monomial `T ^ g₀` as its zeroth coordinate. -/
theorem no_tilt_solution {δ : O} (hδ : ‖(q : c.C)‖ < ‖(δ : c.C)‖ ^ q) (g : ℕ → H)
    (hg0 : g 0 ≠ 0) (hg : ∀ k, q • g (k + 1) = g k) {ϖ b y : uniformTilt q (TorusRing c d)}
    (hϖ : uniformTilt.coeff q (TorusRing c d) 0 ϖ =
      algebraMap Torus(q, O, H) (TorusRing c d) (algebraMap O _ δ))
    (hb : uniformTilt.coeff q (TorusRing c d) 0 (ϖ * b) = algebraMap Torus(q, O, H) (TorusRing c d)
      (algebraMap (AddMonoidAlgebra O H) _ (AddMonoidAlgebra.single (g 0) 1)))
    (hy : y ^ q - y = b) : False := by
  let E := TorusRing c d
  let P := (Pair.powerBounded E).tilt (p := q)
  have hmem (x : uniformTilt q E) : x ∈ P.plus ↔ uniformTilt.coeff q E 0 x ∈
      powerBoundedSubring E := by
    rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, Pair.powerBounded_plus]
  have himage (x : Torus(q, O, H)) : algebraMap _ E x ∈ powerBoundedSubring E :=
    (TorusRing.mem_powerBounded_iff c d _).mpr ⟨x, rfl⟩
  have hϖ' : ϖ ∈ P.plus := (hmem _).mpr (hϖ ▸ himage _)
  have hb' : ϖ * b ∈ P.plus := (hmem _).mpr (hb ▸ himage _)
  have hz : ϖ * y ∈ P.plus := by
    have h := scaled_mem_plus (P := P) (D := uniformTilt q E) (δ := ⟨ϖ, hϖ'⟩) (y := y) hy hb'
    rwa [Pair.finiteAlgebra_self] at h
  obtain ⟨z, hz0⟩ := (TorusRing.mem_powerBounded_iff c d _).mp ((hmem _).mp hz)
  have heq : (ϖ * y) ^ q = ϖ ^ (q - 1) * (ϖ * y + ϖ * b) := by
    have h : ϖ ^ q = ϖ ^ (q - 1) * ϖ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [mul_pow, sub_eq_iff_eq_add.mp hy, h]
    ring
  obtain ⟨r, hr, hr'⟩ := uniformTilt.coeff_add_sub_mem ((hmem _).mp hz) ((hmem _).mp hb') 0
  obtain ⟨r, rfl⟩ := (TorusRing.mem_powerBounded_iff c d _).mp hr
  have h0 := congrArg (uniformTilt.coeff q E 0) heq
  rw [map_pow, map_mul _ (ϖ ^ (q - 1)), map_pow] at h0
  have hinj : Function.Injective (algebraMap Torus(q, O, H) E) :=
    IsLocalization.injective (M := Submonoid.powers (q : Torus(q, O, H)))
      (GenericRing q Torus(q, O, H)) (Submonoid.powers_le.mpr (regular _ (prime_norm c).1))
  refine no_torus_solution c d hδ g hg0 hg z ⟨algebraMap O _ (δ ^ (q - 1)) * r, hinj ?_⟩
  have hsum : uniformTilt.coeff q E 0 (ϖ * y + ϖ * b) = algebraMap _ E z +
      algebraMap Torus(q, O, H) E
        (algebraMap (AddMonoidAlgebra O H) _ (AddMonoidAlgebra.single (g 0) 1)) +
        (q : E) * algebraMap _ E r := by
    rw [hz0, ← hb]
    have h2 : (q : E) * algebraMap _ E r = _ := hr'
    rw [h2]
    ring
  rw [hsum, hϖ, ← hz0] at h0
  rw [map_sub, map_pow, h0]
  simp only [map_mul, map_add, map_pow, map_natCast]
  ring

/-- Taking `p ^ n`-th roots in the tilt shifts the coordinates. -/
theorem coeff_zero_root (n : ℕ) (x : uniformTilt q (TorusRing c d)) :
    uniformTilt.coeff q (TorusRing c d) 0
      ((iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q n).symm x) =
      uniformTilt.coeff q (TorusRing c d) n x := by
  conv_rhs => rw [← (iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q n).apply_symm_apply x]
  have h := uniformTilt.coeff_pow_p_pow
    ((iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q n).symm x) 0 n
  rw [zero_add, ← map_pow, ← iterateFrobeniusEquiv_def (uniformTilt q (TorusRing c d)) q n] at h
  exact h.symm

/-- The zeroth coordinate of `(1 / T♭) ^ (1 / p ^ n)` is the monomial `T ^ (- 1 / p ^ n)`. -/
theorem coeff_zero_root_integralPole (i : Fin d) (n : ℕ) :
    uniformTilt.coeff q (TorusRing c d) 0
      ((iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q n).symm (integralPole c d i)) =
      algebraMap Torus(q, O, H) (TorusRing c d) (algebraMap (AddMonoidAlgebra O H) _
        (AddMonoidAlgebra.single (frac q d n (Pi.single i (-1))) 1)) := by
  have h := congrArg (fun x => uniformTilt.coeff q (TorusRing c d) 0
    ((iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q n).symm x)) (integralPole_mul c d i)
  simp only [map_mul, map_one] at h
  refine left_inv_eq_right_inv h ?_
  rw [coeff_zero_root, coeff_coordinate, u_eq, ← map_mul, ← map_mul,
    AddMonoidAlgebra.single_mul_single, ← map_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
    map_zero, one_mul]
  exact (congrArg _ (map_one _)).trans (map_one _)

/-- The exponents `- 1 / p ^ (n + k)` are nonzero. -/
theorem frac_neg_ne_zero (i : Fin d) (n : ℕ) : frac q d n (Pi.single i (-1)) ≠ 0 := by
  intro h
  have h1 := frac_injective q d n (h.trans (map_zero _).symm)
  have h2 := congrFun h1 i
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact absurd h2 (by decide)

/-- Paper: Sch1 Theorem 9.3. **The first cover does not split over the circle.** The equation
`X ^ p - X = 1 / T♭` has no solution in the tilt of `B∞`. -/
theorem integralPole_no_solution (i : Fin d) (y : uniformTilt q (TorusRing c d)) :
    y ^ q - y ≠ integralPole c d i := by
  intro hy
  refine no_tilt_solution c d (δ := 1) ?_ (fun k => frac q d k (Pi.single i (-1)))
    (frac_neg_ne_zero d i 0) (fun k => frac_succ q d k _) (ϖ := 1) ?_ ?_ hy
  · rw [Subring.coe_one, norm_one, one_pow]
    exact (prime_norm c).2
  · rw [map_one, map_one, map_one]
  · have h := coeff_zero_root_integralPole c d i 0
    rwa [iterateFrobeniusEquiv_symm_zero_apply, ← one_mul (integralPole c d i)] at h

/-- Paper: Sch1 Theorem 9.3. **The second cover does not split over the circle.** The equation
`X ^ p - X = 1 / (p♭ T♭)` has no solution in the tilt of `B∞`. -/
theorem generalPole_no_solution (i : Fin d) (y : uniformTilt q (TorusRing c d)) :
    y ^ q - y ≠ generalPole c d i := by
  intro hy
  let F := iterateFrobeniusEquiv (uniformTilt q (TorusRing c d)) q 2
  let r := (exists_prime_roots c).choose
  have hr0 : r 0 = (q : O) := (exists_prime_roots c).choose_spec.1
  have hr (n : ℕ) : r (n + 1) ^ q = r n := (exists_prime_roots c).choose_spec.2 n
  have hb : primeRoot c d * generalPole c d i = integralPole c d i := by
    refine (isUnit_coordinate c d i).mul_right_cancel ?_
    rw [integralPole_mul, ← generalPole_mul c d i]
    ring
  refine no_tilt_solution c d (δ := r 2) ?_ (fun k => frac q d (k + 2) (Pi.single i (-1)))
    (frac_neg_ne_zero d i 2) (fun k => frac_succ q d (k + 2) _) (ϖ := F.symm (primeRoot c d))
    (b := F.symm (generalPole c d i)) (y := F.symm y) ?_ ?_ ?_
  · have h1 : ‖(r 1 : c.C)‖ ^ q = ‖(q : c.C)‖ := by
      rw [← norm_pow, ← Subring.coe_pow, hr 0, hr0, Subring.coe_natCast]
    have h2 : ‖(r 2 : c.C)‖ ^ q = ‖(r 1 : c.C)‖ := by
      rw [← norm_pow, ← Subring.coe_pow, hr 1]
    have h3 : ‖(r 1 : c.C)‖ < 1 :=
      (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h1 ▸ (prime_norm c).2)
    have h4 : 0 < ‖(r 1 : c.C)‖ := by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h, zero_pow hp.out.ne_zero] at h1
      exact (prime_norm c).1.ne h1
    rw [h2, ← h1]
    exact pow_lt_self_of_lt_one₀ h4 h3 hp.out.one_lt
  · rw [coeff_zero_root, coeff_primeRoot]
  · rw [← map_mul, hb]
    exact coeff_zero_root_integralPole c d i 2
  · rw [← map_pow, ← map_sub, hy]

end Torus

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
