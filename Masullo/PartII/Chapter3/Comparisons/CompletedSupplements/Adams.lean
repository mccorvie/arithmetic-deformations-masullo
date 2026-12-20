module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.CompletedComparison
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat.Taylor
public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor
import Masullo.PartI.Chapter2.CrystallineSite.Comparison

/-!
# The prime-power Adams algebra over the cyclotomic base

Paper: Complete Corollary II.3.3.3.3, p. 180. The scalar factorial ideals on ℤ[q], the equality
H_A = ℋ and the prime-power Adams envelopes D(P,K) with their Čech nerves, with the comparison
C_(H_A)(R) ≃ C_ℋ(R).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section AdamsAlgebra

open ADII ADII.Hab

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The scalar factorial ideal 𝔣_r = ∏_(n=2)^r
J_n^⌊r/n⌋ on A = ℤ[q], with J_n = (Φ_n(q)). All orders n occur, also for the prime-power
fractions. -/
@[expose] def cyclotomicFactorial (r : ℕ) : Ideal S :=
  ∏ n ∈ Finset.Icc 2 r, Ideal.span {Polynomial.cyclotomic n ℤ} ^ (r / n)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). For a normalized all-orders prism on
A = ℤ[q] with the cyclotomic generators d_n = Φ_n(q) (see `Masullo.PartII.Chapter2.exists_cyclotomicPrism`) the scalar
factorial ideal before completion is `cyclotomicFactorial`. -/
theorem weight_cyclotomic {G : AllOrders.Prism S} (N : AllOrders.Normalized G)
    (hN : ∀ n, 1 < n → N.d n = Polynomial.cyclotomic n ℤ) (r : ℕ) :
    AllOrders.factorialIdeal G r = cyclotomicFactorial r := by
  refine Finset.prod_congr rfl fun n hn => ?_
  have h : 1 < n := lt_of_lt_of_le one_lt_two (Finset.mem_Icc.mp hn).1
  rw [← N.generates n h, hN n h]

section CsRestFactorial

private theorem csRest_d_eq_prod_cyclotomic (r : ℕ) :
    d r = ∏ n ∈ Finset.Icc 2 r, Polynomial.cyclotomic n ℤ ^ (r / n) := by
  let f : ℕ → S := fun n => Polynomial.cyclotomic n ℤ
  rw [d_eq_prod]
  have hq : ∀ m ∈ Finset.range r, qInt (m + 1) = ∏ n ∈ (m + 1).divisors.erase 1, f n := by
    intro m _
    have hpoly := Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos m) ℤ
    rw [qInt_eq_sum]
    rw [hpoly, Finset.sum_range]
  rw [Finset.prod_congr rfl hq]
  have hswap : ∏ m ∈ Finset.range r, ∏ n ∈ (m + 1).divisors.erase 1, f n =
      ∏ n ∈ Finset.Icc 2 r, ∏ m ∈ (Finset.range r).filter (fun m => n ∣ m + 1), f n := by
    trans (∏ m ∈ Finset.range r, ∏ n ∈ (Finset.Icc 2 r).filter (fun n => n ∣ m + 1), f n)
    · apply Finset.prod_congr rfl
      intro m hm
      congr 1
      ext n
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hm ⊢
      constructor
      · rintro ⟨hd1, hdvd, _⟩
        have hdpos : 0 < n := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos m)
        have hdle : n ≤ r := (Nat.le_of_dvd (Nat.succ_pos m) hdvd).trans (Nat.succ_le_of_lt hm)
        exact ⟨⟨by omega, hdle⟩, hdvd⟩
      · rintro ⟨⟨hd2, _⟩, hdvd⟩
        exact ⟨by omega, hdvd, Nat.succ_ne_zero m⟩
    · rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m, d⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.1, hx.1, hx.2.2⟩
      · rintro ⟨m₁, d₁⟩ _ ⟨m₂, d₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨d, m⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_filter] at hy
        exact ⟨⟨m, d⟩, Finset.mem_sigma.mpr ⟨hy.2.1, Finset.mem_filter.mpr ⟨hy.1, hy.2.2⟩⟩, rfl⟩
  rw [hswap]
  apply Finset.prod_congr rfl
  intro n hn
  rw [Finset.prod_const]
  congr 1
  have hd2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hd0 : 0 < n := by omega
  have hcard : ((Finset.range r).filter (fun m => n ∣ m + 1)).card =
      (Finset.range (r / n)).card := by
    refine Finset.card_bij (fun m _ => (m + 1) / n - 1) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      have hpos : 0 < (m + 1) / n := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hm.2) hd0
      have hle : (m + 1) / n ≤ r / n := Nat.div_le_div_right (Nat.succ_le_of_lt hm.1)
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      have hpos₁ : 0 < (m₁ + 1) / n := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m₁) hm₁.2) hd0
      have hpos₂ : 0 < (m₂ + 1) / n := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m₂) hm₂.2) hd0
      have hdiv : (m₁ + 1) / n = (m₂ + 1) / n := by omega
      have heq : m₁ + 1 = m₂ + 1 := by
        rw [← Nat.mul_div_cancel' hm₁.2, hdiv, Nat.mul_div_cancel' hm₂.2]
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨n * (k + 1) - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hpos : 0 < n * (k + 1) := Nat.mul_pos hd0 (Nat.succ_pos k)
        have hle : n * (k + 1) ≤ r :=
          (Nat.mul_le_mul_left n (Nat.succ_le_of_lt hk)).trans (Nat.mul_div_le r n)
        exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right n (k + 1)⟩
      · have hpos : 0 < n * (k + 1) := Nat.mul_pos hd0 (Nat.succ_pos k)
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_right _ hd0, Nat.add_sub_cancel]
  rw [hcard, Finset.card_range]

end CsRestFactorial

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). On the cyclotomic base the scalar
factorial ideal is generated by the q-factorial [r]_q!. -/
theorem cyclotomicFactorial_eq (r : ℕ) : cyclotomicFactorial r = Ideal.span {d r} := by
  rw [csRest_d_eq_prod_cyclotomic, cyclotomicFactorial, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun n _ => Ideal.span_singleton_pow _ _

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. For I = (q−1) the ideal I^r 𝔣_r is the r-th ideal
in the definition of the Habiro ring, generated by ∏_(j=1)^r (1 − q^j). -/
theorem cyclotomicLevel_eq (r : ℕ) :
    Ideal.span {h} ^ r * cyclotomicFactorial r = habiroSystem.level r := by
  rw [cyclotomicFactorial_eq, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  show _ = Ideal.span {a r}
  rw [a_eq, neg_pow, mul_assoc]
  exact (Ideal.span_singleton_mul_left_unit ((isUnit_neg_one (α := S)).pow r) _).symm

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The tower A/(I^r 𝔣_r) on A = ℤ[q], whose limit is
the coefficient ring H_A. -/
@[expose] def cyclotomicSystem : Masullo.System S where
  level r := Ideal.span {h} ^ r * cyclotomicFactorial r
  anti r s hrs := by
    simp only [cyclotomicLevel_eq]
    exact habiroSystem.anti hrs

section CsRestHabiro

private theorem csRest_a_dvd {i j : ℕ} (hij : i ≤ j) : a i ∣ a j :=
  Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hij)

private theorem csRest_a_ne_zero (r : ℕ) : a r ≠ 0 := by
  intro h0
  have h1 : Polynomial.eval 0 (a r) = 1 := by
    rw [a, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero j), sub_zero]
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

private theorem csRest_mk_eq_iff (n : ℕ) (u v : S) :
    Ideal.Quotient.mk (habiroSystem.level n) u = Ideal.Quotient.mk (habiroSystem.level n) v ↔
      a n ∣ u - v :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem u v).trans Ideal.mem_span_singleton

private theorem csRest_ext {x y : Habiro} (hxy : ∀ n, proj n x = proj n y) : x = y :=
  Subtype.ext (funext fun n => (proj_apply n x).symm.trans ((hxy n).trans (proj_apply n y)))

private theorem csRest_proj_algebraMap (n : ℕ) (s : S) :
    proj n (algebraMap S Habiro s) = Ideal.Quotient.mk (habiroSystem.level n) s :=
  proj_ofS n s

private theorem csRest_lift (x : Habiro) :
    ∃ X : ℕ → S, (∀ n, proj n x = Ideal.Quotient.mk (habiroSystem.level n) (X n)) ∧
      ∀ i j, i ≤ j → a i ∣ X j - X i := by
  choose X hX using fun n => Ideal.Quotient.mk_surjective (proj n x)
  refine ⟨X, fun n => (hX n).symm, fun i j hij => ?_⟩
  rw [← csRest_mk_eq_iff, hX i, ← proj_compat x hij, ← hX j, Ideal.Quotient.factor_mk]

private def CsRestGood (t : S) : Prop := ∀ n, ∃ M, n ≤ M ∧ t * a n ∣ a M

private theorem CsRestGood.ne_zero {t : S} (ht : CsRestGood t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨M, -, hM⟩ := ht 0
  rw [zero_mul] at hM
  exact csRest_a_ne_zero M (zero_dvd_iff.mp hM)

private theorem CsRestGood.mul {t u : S} (ht : CsRestGood t) (hu : CsRestGood u) :
    CsRestGood (t * u) := fun n => by
  obtain ⟨M, hM, hd⟩ := ht n
  obtain ⟨M', hM', hd'⟩ := hu M
  refine ⟨M', hM.trans hM', ?_⟩
  have e : t * u * a n = u * (t * a n) := by ring
  rw [e]
  exact (mul_dvd_mul_left u hd).trans hd'

private theorem csRest_good_one : CsRestGood 1 := fun n => ⟨n, le_rfl, by rw [one_mul]⟩

private theorem csRest_good_one_sub_pow {k : ℕ} (hk : 0 < k) : CsRestGood (1 - Polynomial.X ^ k) :=
  fun n => by
  obtain ⟨j, hj⟩ : ∃ j, k * (n / k + 1) = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero (n / k)))
  have hn : n ≤ j := by
    have hlt := Nat.lt_mul_div_succ n hk
    rw [hj] at hlt
    exact Nat.lt_succ_iff.mp hlt
  refine ⟨j + 1, hn.trans (Nat.le_succ j), ?_⟩
  rw [a_succ, mul_comm (1 - Polynomial.X ^ k) (a n)]
  refine mul_dvd_mul (csRest_a_dvd hn) ?_
  rw [← hj, pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

private theorem csRest_good_a (r : ℕ) : CsRestGood (a r) := by
  induction r with
  | zero => rw [a, Finset.prod_range_zero]; exact csRest_good_one
  | succ r ih => rw [a_succ]; exact ih.mul (csRest_good_one_sub_pow (Nat.succ_pos r))

private theorem CsRestGood.decomp {t : S} (ht : CsRestGood t) (x : Habiro) :
    ∃ (y : S) (w : Habiro), x = algebraMap S Habiro y + algebraMap S Habiro t * w := by
  have ht0 := ht.ne_zero
  obtain ⟨X, hX, hc⟩ := csRest_lift x
  choose M hM hd using ht
  have htN : t ∣ a (M 0) := (Dvd.intro _ rfl).trans (hd 0)
  obtain ⟨K, hK0, hKn, hKs⟩ : ∃ K : ℕ → ℕ, (∀ n, M 0 ≤ K n) ∧ (∀ n, M n ≤ K n) ∧
      ∀ n, K n ≤ K (n + 1) :=
    ⟨fun n => ∑ i ∈ Finset.range (n + 1), M i,
      fun n => Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos n)),
      fun n => Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ n),
      fun n => (Nat.le_add_right _ _).trans (Finset.sum_range_succ M (n + 1)).symm.le⟩
  choose W hW using fun n => htN.trans (hc (M 0) (K n) (hK0 n))
  have hstep : ∀ n, a n ∣ W (n + 1) - W n := fun n => by
    apply (mul_dvd_mul_iff_left ht0).mp
    have e : t * (W (n + 1) - W n) =
        (X (K (n + 1)) - X (M n)) - (X (K n) - X (M n)) := by
      rw [mul_sub, ← hW, ← hW]
      ring
    rw [e]
    exact dvd_sub ((hd n).trans (hc (M n) _ ((hKn n).trans (hKs n))))
      ((hd n).trans (hc (M n) _ (hKn n)))
  let w : Habiro := ⟨fun n => Ideal.Quotient.mk (habiroSystem.level n) (W n), by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    exact (Ideal.Quotient.factor_mk _ _).trans ((csRest_mk_eq_iff n _ _).mpr (hstep n))⟩
  have hw (n : ℕ) : proj n w = Ideal.Quotient.mk (habiroSystem.level n) (W n) :=
    proj_apply n w
  refine ⟨X (M 0), w, csRest_ext fun n => ?_⟩
  rw [map_add, map_mul, hX n, csRest_proj_algebraMap, csRest_proj_algebraMap, hw, ← map_mul,
    ← map_add, csRest_mk_eq_iff, ← hW]
  have e : X n - (X (M 0) + (X (K n) - X (M 0))) = -(X (K n) - X n) := by ring
  rw [e]
  exact (dvd_neg).mpr (hc n (K n) ((hM n).trans (hKn n)))

private theorem csRest_hom_eq_id (ψ : Habiro →+* Habiro)
    (hψ : ∀ s : S, ψ (algebraMap S Habiro s) = algebraMap S Habiro s) : ψ = RingHom.id _ := by
  refine RingHom.ext fun x => csRest_ext fun n => ?_
  obtain ⟨y, w, rfl⟩ := (csRest_good_a n).decomp x
  rw [map_add, map_mul, hψ, hψ, map_add, map_mul, csRest_proj_algebraMap,
    csRest_proj_algebraMap, RingHom.id_apply, map_add, map_mul, csRest_proj_algebraMap,
    csRest_proj_algebraMap]
  have h0 : Ideal.Quotient.mk (habiroSystem.level n) (a n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h0, zero_mul, zero_mul]

end CsRestHabiro

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The equality H_A = ℋ. There is exactly one ring
isomorphism from H_A = lim_r A/(I^r 𝔣_r) to the Habiro ring which is the identity on ℤ[q]. -/
theorem cyclotomicBase_existsUnique :
    ∃! e : cyclotomicSystem.limit ≃+* Habiro, ∀ s : S,
      e (cyclotomicSystem.of s) = algebraMap S Habiro s := by
  have hsys : cyclotomicSystem = habiroSystem := by
    have hl : cyclotomicSystem.level = habiroSystem.level := funext cyclotomicLevel_eq
    revert hl
    generalize cyclotomicSystem = F
    generalize habiroSystem = G
    cases F
    cases G
    intro hl
    simp only at hl
    subst hl
    rfl
  obtain ⟨θ, hθ⟩ : ∃ θ : cyclotomicSystem.limit ≃+* Habiro,
      ∀ s : S, θ (cyclotomicSystem.of s) = algebraMap S Habiro s := by
    revert hsys
    suffices H : ∀ F G : Masullo.System S, F = G →
        ∃ θ : F.limit ≃+* G.limit, ∀ s : S, θ (F.of s) = G.of s from
      fun hs => H _ _ hs
    rintro F G rfl
    exact ⟨RingEquiv.refl _, fun s => rfl⟩
  refine ⟨θ, hθ, fun e he => ?_⟩
  have hid := csRest_hom_eq_id (e.toRingHom.comp θ.symm.toRingHom) fun s => by
    have h1 : θ.symm (algebraMap S Habiro s) = cyclotomicSystem.of s :=
      θ.symm_apply_eq.mpr (hθ s).symm
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1, he]
  refine RingEquiv.ext fun x => ?_
  have := RingHom.congr_fun hid (θ x)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, RingHom.id_apply] using this

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). All the denominators at all primes, in a
toric polynomial presentation P over ℤ[q]. -/
@[expose] def adamsDenoms (U : ToricPresentation e R) : Submonoid P[e] :=
  ⨆ p : Nat.Primes, U.toAmbient.denoms p

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The localization at the denominators of
one prime maps to the common localization. -/
@[expose] def toCommonFractions (U : ToricPresentation e R) (p : Nat.Primes) :
    Localization (U.toAmbient.denoms p) →ₐ[P[e]] Localization (adamsDenoms U) :=
  IsLocalization.liftAlgHom (M := U.toAmbient.denoms p) (f := Algebra.ofId P[e] _) fun y =>
    IsLocalization.map_units _
      (⟨y.val, le_iSup (fun q : Nat.Primes => U.toAmbient.denoms q) p y.property⟩ : adamsDenoms U)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The prime-power Adams algebra F of a
presentation P → R with K = (h, J). It is the P-subalgebra of the common localization generated by
φ_p(x)/[p]_q for x in K, with their δ_p-iterates, for all primes p. -/
@[expose] def adamsFractions (U : ToricPresentation e R) :
    Subalgebra P[e] (Localization (adamsDenoms U)) :=
  ⨆ p : Nat.Primes, (U.toAmbient.Ef U.a p).map (toCommonFractions U p)

section CsRestUnits

private theorem csRest_toT_eq_zero (U : ToricPresentation e R) (r : ℕ) {y : P[e]}
    (hy : y ∈ U.a ^ r) : U.toT r y = 0 := by
  have h0 : (Ideal.Quotient.mk (U.a ^ r)) y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  change (1 : ℚ) ⊗ₜ[ℤ] ((Ideal.Quotient.mk (U.a ^ r)) y) = 0
  rw [h0, TensorProduct.tmul_zero]

private theorem csRest_orbit_qInt_sum (L : Ambient P[e]) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P[e] (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P[e] Polynomial.X) ^ (p.val ^ j)) ^ i := by
  let q := algebraMap S P[e] Polynomial.X
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ : (φ : P[e] → P[e]) = L.lambda.adams p.val :=
    L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ q = q ^ p.val := (congrFun hφ q).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change φ ((q ^ (p.val ^ j)) ^ i) = (q ^ (p.val ^ (j + 1))) ^ i
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem csRest_toT_denoms_isUnit (U : ToricPresentation e R) (r : ℕ) (p : Nat.Primes) :
    U.toAmbient.denoms p ≤ (IsUnit.submonoid (U.T r)).comap (U.toT r) := by
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
    change IsUnit (U.toT r (n : P[e]))
    rw [map_intCast]
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hn').map (algebraMap ℚ (U.T r))
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsUnit (U.toT r ((U.toAmbient.lambda.adams p.val)^[j]
      (algebraMap S P[e] (qInt p.val))))
    rw [csRest_orbit_qInt_sum]
    let q := algebraMap S P[e] Polynomial.X
    have hq1 : q - 1 ∈ U.a := by
      have : q - 1 = algebraMap S P[e] h := by simp only [q, h, map_sub, map_one]
      rw [this]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hdiff : (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) - (p.val : P[e]) ∈ U.a := by
      have hp_sum : (p.val : P[e]) = ∑ _i ∈ Finset.range p.val, (1 : P[e]) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_one]
      rw [hp_sum, ← Finset.sum_sub_distrib]
      refine U.a.sum_mem fun i _ => ?_
      rw [← pow_mul]
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow q 1 (p.val ^ j * i)
      rw [one_pow] at hc
      rw [hc]
      exact U.a.mul_mem_right c hq1
    let η : U.T r := U.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) - (p.val : U.T r)
    have hnil : η ^ r = 0 := by
      dsimp only [η]
      rw [← map_natCast (U.toT r) p.val, ← map_sub, ← map_pow]
      exact csRest_toT_eq_zero U r (Ideal.pow_mem_pow hdiff r)
    have hpu : IsUnit (p.val : U.T r) := by
      have hp' : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp').map (algebraMap ℚ (U.T r))
    let pinv : U.T r := ↑(hpu.unit⁻¹)
    have hpinv : (p.val : U.T r) * pinv = 1 := hpu.mul_val_inv
    let ξ : U.T r := -(pinv * η)
    have hξ : ξ ^ r = 0 := by
      dsimp only [ξ]
      rw [neg_pow, mul_pow, hnil, mul_zero, mul_zero]
    refine isUnit_iff_exists_inv.mpr ⟨pinv * ∑ i ∈ Finset.range r, ξ ^ i, ?_⟩
    have h1 : U.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) * pinv = 1 - ξ := by
      have : U.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) = (p.val : U.T r) + η := by
        dsimp only [η]; ring
      rw [this, add_mul, hpinv]
      dsimp only [ξ]; ring
    rw [← mul_assoc, h1, mul_comm, geom_sum_mul_neg, hξ, sub_zero]

private theorem csRest_adamsDenoms_unit (U : ToricPresentation e R) (r : ℕ) :
    adamsDenoms U ≤ (IsUnit.submonoid (U.T r)).comap (U.toT r) :=
  iSup_le fun p => csRest_toT_denoms_isUnit U r p

private theorem csRest_hom_ext (U : ToricPresentation e R) {A : Type*} [CommRing A]
    (σ σ' : adamsFractions U →+* A)
    (hσ : ∀ x : P[e], σ (algebraMap P[e] _ x) = σ' (algebraMap P[e] _ x))
    (hu : ∀ s ∈ adamsDenoms U, IsUnit (σ (algebraMap P[e] _ s))) : σ = σ' := by
  refine RingHom.ext fun x => ?_
  obtain ⟨⟨a, s⟩, hys⟩ := IsLocalization.surj (adamsDenoms U) x.val
  have hclear : algebraMap P[e] (adamsFractions U) s.val * x = algebraMap P[e] _ a :=
    Subtype.ext (by
      change algebraMap P[e] (Localization (adamsDenoms U)) s.val * x.val =
        algebraMap P[e] (Localization (adamsDenoms U)) a
      rw [mul_comm]; exact hys)
  refine (hu s.val s.property).mul_left_cancel ?_
  calc σ (algebraMap P[e] _ s.val) * σ x = σ (algebraMap P[e] _ a) := by
        rw [← map_mul, hclear]
    _ = σ' (algebraMap P[e] _ a) := hσ a
    _ = σ' (algebraMap P[e] _ s.val) * σ' x := by rw [← map_mul, hclear]
    _ = σ (algebraMap P[e] _ s.val) * σ' x := by rw [hσ s.val]

end CsRestUnits

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). All denominators become units in (P/K^r) ⊗
ℚ, so fractions have unique values there. -/
theorem adamsJet_existsUnique (U : ToricPresentation e R) (r : ℕ) :
    ∃! τ : adamsFractions U →+* U.T r, ∀ x : P[e], τ (algebraMap P[e] _ x) = U.toT r x := by
  have hu : ∀ s : adamsDenoms U, IsUnit (U.toT r s.1) := fun s =>
    csRest_adamsDenoms_unit U r s.2
  let g : Localization (adamsDenoms U) →+* U.T r :=
    IsLocalization.lift (M := adamsDenoms U) (g := U.toT r) hu
  have hg : ∀ x : P[e], g (algebraMap P[e] (Localization (adamsDenoms U)) x) = U.toT r x :=
    fun x => IsLocalization.lift_eq hu x
  refine ⟨g.comp (adamsFractions U).val.toRingHom, fun x => ?_, fun τ hτ => ?_⟩
  · exact hg x
  · refine csRest_hom_ext U τ _ (fun x => (hτ x).trans (hg x).symm) (fun s _ => ?_)
    rw [hτ]
    exact hu ⟨s, by assumption⟩

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Evaluation F → (P/K^r) ⊗ ℚ. Its kernel is
the ideal M_r. -/
def adamsJet (U : ToricPresentation e R) (r : ℕ) : adamsFractions U →+* U.T r :=
  (adamsJet_existsUnique U r).exists.choose

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of `adamsJet`. -/
theorem adamsJet_def (U : ToricPresentation e R) (r : ℕ) :
    adamsJet U r = (adamsJet_existsUnique U r).exists.choose := by
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The ideal G_r = b_r M_r of the h-factorial
filtration on F, with b_r = [r]_q!. -/
@[expose] def adamsLevel (U : ToricPresentation e R) (r : ℕ) : Ideal (adamsFractions U) :=
  Ideal.span {algebraMap P[e] _ (algebraMap S P[e] (d r))} * RingHom.ker (adamsJet U r)

section CsRestJet

/-- The transition map between the rational jet rings. -/
private def csRest_Ttrans (U : ToricPresentation e R) {r s : ℕ} (hrs : r ≤ s) :
    U.T s →+* U.T r :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right hrs :
      U.a ^ s ≤ U.a ^ r))).toRingHom

private theorem csRest_Ttrans_toT (U : ToricPresentation e R) {r s : ℕ} (hrs : r ≤ s) (x : P[e]) :
    csRest_Ttrans U hrs (U.toT s x) = U.toT r x := by
  change Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) _
    ((1 : ℚ) ⊗ₜ[ℤ] (Ideal.Quotient.mk (U.a ^ s) x)) = (1 : ℚ) ⊗ₜ[ℤ] (Ideal.Quotient.mk (U.a ^ r) x)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

private theorem csRest_jet_trans (U : ToricPresentation e R) {r s : ℕ} (hrs : r ≤ s)
    (x : adamsFractions U) :
    csRest_Ttrans U hrs (adamsJet U s x) = adamsJet U r x := by
  have h1 : ∀ y : P[e], ((csRest_Ttrans U hrs).comp (adamsJet U s)) (algebraMap P[e] _ y) =
      U.toT r y := fun y => by
    rw [RingHom.comp_apply, adamsJet_def, (adamsJet_existsUnique U s).exists.choose_spec,
      csRest_Ttrans_toT]
  have h2 : ∀ y : P[e], (adamsJet U r) (algebraMap P[e] _ y) = U.toT r y := fun y => by
    rw [adamsJet_def]; exact (adamsJet_existsUnique U r).exists.choose_spec y
  exact congrArg (fun f : adamsFractions U →+* U.T r => f x)
    ((adamsJet_existsUnique U r).unique h1 h2 |>.trans (rfl))

private theorem csRest_jet_algebraMap (U : ToricPresentation e R) (r : ℕ) (y : P[e]) :
    adamsJet U r (algebraMap P[e] (adamsFractions U) y) = U.toT r y := by
  rw [adamsJet_def]
  exact (adamsJet_existsUnique U r).exists.choose_spec y

private theorem csRest_jet_h_pow (U : ToricPresentation e R) (r : ℕ) :
    adamsJet U r (algebraMap P[e] (adamsFractions U) (algebraMap S P[e] (h ^ r))) = 0 := by
  rw [csRest_jet_algebraMap]
  refine csRest_toT_eq_zero U r ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) r

private theorem csRest_d_dvd {r s : ℕ} (hrs : r ≤ s) : d r ∣ d s := by
  rw [d_eq_prod, d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hrs)

end CsRestJet

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The ideals G_r decrease with r. -/
theorem adamsLevel_antitone (U : ToricPresentation e R) : Antitone (adamsLevel U) := by
  intro r s hrs
  refine Ideal.mul_mono ?_ ?_
  · rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (map_dvd _ (csRest_d_dvd hrs))
  · intro x hx
    have hx' : adamsJet U s x = 0 := hx
    change adamsJet U r x = 0
    rw [← csRest_jet_trans U hrs, hx', map_zero]

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The tower F/G_r. -/
@[expose] def adamsSystem (U : ToricPresentation e R) : Masullo.System (adamsFractions U) :=
  ⟨adamsLevel U, adamsLevel_antitone U⟩

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The ideal I^r 𝔣_r of ℤ[q] maps into G_r,
since h^r belongs to K^r. -/
theorem habiroLevel_le (U : ToricPresentation e R) (r : ℕ) :
    habiroSystem.level r ≤ ((adamsSystem U).level r).comap
      ((algebraMap P[e] (adamsFractions U)).comp (algebraMap S P[e])) := by
  rw [habiroSystem, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  show _ ∈ adamsLevel U r
  rw [RingHom.comp_apply, a_eq, neg_pow]
  have e1 : algebraMap P[e] (adamsFractions U) (algebraMap S P[e] ((-1) ^ r * h ^ r * d r)) =
      (algebraMap P[e] (adamsFractions U) (algebraMap S P[e] (d r))) *
        ((-1) ^ r * algebraMap P[e] (adamsFractions U) (algebraMap S P[e] (h ^ r))) := by
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [e1]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
  exact Ideal.mul_mem_left _ _ (show _ ∈ RingHom.ker (adamsJet U r) from csRest_jet_h_pow U r)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The ring map from H_A = ℋ to the
h-factorial completion of F. -/
@[expose] def habiroToAdams (U : ToricPresentation e R) : Habiro →+* (adamsSystem U).limit :=
  habiroSystem.map (adamsSystem U) _ id monotone_id (habiroLevel_le U)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The h-factorial completion D(P,K) = lim_r
F/G_r of the prime-power Adams algebra, as an algebra over H_A = ℋ. -/
@[expose] def adamsEnvelope (U : ToricPresentation e R) : CommAlgCat.{0} Habiro :=
  letI := (habiroToAdams U).toAlgebra
  CommAlgCat.of Habiro (adamsSystem U).limit

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The map from fractions to their
h-factorial completion. -/
@[expose] def toAdamsEnvelope (U : ToricPresentation e R) : adamsFractions U →+* adamsEnvelope U :=
  (adamsSystem U).of

variable {U : ToricPresentation e R} {V : ToricPresentation k R'} {W : ToricPresentation l R''}

section CsRestFrac

private theorem csRest_adamsDenoms_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    adamsDenoms U ≤ (adamsDenoms V).comap g.toRingHom.toMonoidHom :=
  iSup_le fun p => (g.maps_denoms p).trans fun _ hx =>
    (le_iSup (fun q : Nat.Primes => V.toAmbient.denoms q) p : _ ≤ adamsDenoms V) hx

/-- The map of common localizations induced by a map of presentations. -/
private def csRest_Phi (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    Localization (adamsDenoms U) →+* Localization (adamsDenoms V) :=
  IsLocalization.map (Localization (adamsDenoms V)) g.toRingHom (csRest_adamsDenoms_map g)

private theorem csRest_Phi_algebraMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) : csRest_Phi g (algebraMap P[e] (Localization (adamsDenoms U)) x) =
      algebraMap P[k] (Localization (adamsDenoms V)) (g.toRingHom x) :=
  IsLocalization.map_eq (M := adamsDenoms U) (T := adamsDenoms V) (csRest_adamsDenoms_map g) x

private theorem csRest_Phi_toCommon (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (p : Nat.Primes) (y : Localization (U.toAmbient.denoms p)) :
    csRest_Phi g (toCommonFractions U p y) = toCommonFractions V p (g.localized p y) := by
  have hring : (csRest_Phi g).comp (toCommonFractions U p).toRingHom =
      (toCommonFractions V p).toRingHom.comp (g.localized p) := by
    refine IsLocalization.ringHom_ext (U.toAmbient.denoms p) ?_
    refine RingHom.ext fun x => ?_
    have hloc : g.localized p (algebraMap P[e] (Localization (U.toAmbient.denoms p)) x) =
        algebraMap P[k] (Localization (V.toAmbient.denoms p)) (g.toRingHom x) :=
      IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
        (g.maps_denoms p) x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes]
    rw [csRest_Phi_algebraMap, hloc]
    exact (AlgHom.commutes (toCommonFractions V p) (g.toRingHom x)).symm
  exact RingHom.congr_fun hring y

private theorem csRest_Phi_mem (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    {x : Localization (adamsDenoms U)} (hx : x ∈ adamsFractions U) :
    csRest_Phi g x ∈ adamsFractions V := by
  refine Algebra.iSup_induction (fun p : Nat.Primes =>
    (U.toAmbient.Ef U.a p).map (toCommonFractions U p))
    (motive := fun y => csRest_Phi g y ∈ adamsFractions V) hx ?_ ?_ ?_ ?_
  · intro p a ha
    obtain ⟨y, hy, rfl⟩ := ha
    show csRest_Phi g (toCommonFractions U p y) ∈ adamsFractions V
    rw [csRest_Phi_toCommon]
    have hyJ : y ∈ U.toAmbient.Ef U.J p := by
      rw [← fractional_add_h U.toAmbient U.J p]; exact hy
    have hm := g.maps_fraction p ⟨y, hyJ⟩
    have hmV : g.localized p y ∈ V.toAmbient.Ef V.a p := by
      rw [show V.a = V.J ⊔ Ideal.span {algebraMap S P[k] h} from rfl,
        fractional_add_h V.toAmbient V.J p]
      exact hm
    exact le_iSup (fun q : Nat.Primes => (V.toAmbient.Ef V.a q).map (toCommonFractions V q)) p
      ⟨g.localized p y, hmV, rfl⟩
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b ha hb
    rw [map_mul]
    exact mul_mem ha hb
  · intro r
    rw [csRest_Phi_algebraMap]
    exact Subalgebra.algebraMap_mem _ _

end CsRestFrac

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). A map of presentations, commuting with the
Adams operations and respecting the kernels, extends uniquely to the algebras of fractions. -/
theorem adamsFractionsMap_existsUnique
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    ∃! φ : adamsFractions U →+* adamsFractions V, ∀ x : P[e],
      φ (algebraMap P[e] _ x) = algebraMap P[k] _ (g.toRingHom x) := by
  let f : adamsFractions U →+* adamsFractions V :=
    ((csRest_Phi g).comp (adamsFractions U).val.toRingHom).codRestrict
      (adamsFractions V).toSubring fun x => csRest_Phi_mem g x.property
  have hf : ∀ x : P[e], f (algebraMap P[e] _ x) = algebraMap P[k] _ (g.toRingHom x) := fun x =>
    Subtype.ext (csRest_Phi_algebraMap g x)
  refine ⟨f, hf, fun φ hφ => ?_⟩
  have hinj : Function.Injective (adamsFractions V).val.toRingHom := Subtype.val_injective
  have hext : (adamsFractions V).val.toRingHom.comp φ = (adamsFractions V).val.toRingHom.comp f := by
    refine csRest_hom_ext U _ _ (fun x => ?_) (fun s hs => ?_)
    · simp only [RingHom.comp_apply, hφ, hf]
    · simp only [RingHom.comp_apply, hφ]
      have : (adamsFractions V).val.toRingHom (algebraMap P[k] (adamsFractions V) (g.toRingHom s)) =
          algebraMap P[k] (Localization (adamsDenoms V)) (g.toRingHom s) := rfl
      rw [this]
      exact IsLocalization.map_units (Localization (adamsDenoms V))
        (⟨g.toRingHom s, csRest_adamsDenoms_map g hs⟩ : adamsDenoms V)
  exact RingHom.ext fun x => hinj (RingHom.congr_fun hext x)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The map of prime-power Adams algebras
induced by a map of presentations. -/
def adamsFractionsMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    adamsFractions U →+* adamsFractions V :=
  (adamsFractionsMap_existsUnique g).exists.choose

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of `adamsFractionsMap`. -/
theorem adamsFractionsMap_def (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    adamsFractionsMap g = (adamsFractionsMap_existsUnique g).exists.choose := by
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Maps of presentations preserve every ideal
G_r. -/
theorem adamsFractionsMap_level (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (r : ℕ) :
    (adamsSystem U).level r ≤ ((adamsSystem V).level r).comap (adamsFractionsMap g) := by
  have hcar : U.a ≤ V.a.comap g.toRingHom := fun x hx => g.carries hx
  have hpow : U.a ^ r ≤ (V.a ^ r).comap g.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hcar) r
  let ψ : (P[e] ⧸ U.a ^ r) →ₐ[ℤ] (P[k] ⧸ V.a ^ r) :=
    { Ideal.quotientMap (V.a ^ r) g.toRingHom hpow with
      commutes' := fun z => by
        change (Ideal.quotientMap (V.a ^ r) g.toRingHom hpow) (algebraMap ℤ _ z) =
          algebraMap ℤ _ z
        simp only [eq_intCast, map_intCast] }
  let Tm : U.T r →+* V.T r := (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) ψ).toRingHom
  have hTm : ∀ x : P[e], Tm (U.toT r x) = V.toT r (g.toRingHom x) := fun x => by
    change Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) _ ((1 : ℚ) ⊗ₜ[ℤ] (Ideal.Quotient.mk (U.a ^ r) x))
      = (1 : ℚ) ⊗ₜ[ℤ] (Ideal.Quotient.mk (V.a ^ r) (g.toRingHom x))
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hjet : (adamsJet V r).comp (adamsFractionsMap g) = Tm.comp (adamsJet U r) := by
    refine csRest_hom_ext U _ _ (fun x => ?_) (fun s hs => ?_)
    · simp only [RingHom.comp_apply]
      rw [adamsFractionsMap_def, (adamsFractionsMap_existsUnique g).exists.choose_spec x,
        csRest_jet_algebraMap, csRest_jet_algebraMap, hTm]
    · simp only [RingHom.comp_apply]
      rw [adamsFractionsMap_def, (adamsFractionsMap_existsUnique g).exists.choose_spec s,
        csRest_jet_algebraMap]
      exact csRest_adamsDenoms_unit V r (csRest_adamsDenoms_map g hs)
  have hfrac : ∀ x : S, adamsFractionsMap g (algebraMap P[e] _ (algebraMap S P[e] x)) =
      algebraMap P[k] _ (algebraMap S P[k] x) := fun x => by
    rw [adamsFractionsMap_def, (adamsFractionsMap_existsUnique g).exists.choose_spec]
    exact congrArg (algebraMap P[k] _) (g.over x)
  refine Ideal.mul_le.mpr fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [Ideal.mem_comap, map_mul, map_mul, hfrac]
  have hb' : adamsFractionsMap g b ∈ RingHom.ker (adamsJet V r) := by
    have hb0 : adamsJet U r b = 0 := hb
    show adamsJet V r (adamsFractionsMap g b) = 0
    rw [← RingHom.comp_apply, hjet, RingHom.comp_apply, hb0, map_zero]
  have := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self
    (algebraMap P[k] (adamsFractions V) (algebraMap S P[k] (d r))))
    (Ideal.mul_mem_left (RingHom.ker (adamsJet V r)) (adamsFractionsMap g c) hb')
  have key : ∀ x y z : adamsFractions V, y * x * z = x * (y * z) := fun x y z => by ring
  rw [key]
  exact this

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The map of h-factorial completions induced
by a map of presentations. -/
@[expose] def adamsEnvelopeRingHom (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    adamsEnvelope U →+* adamsEnvelope V :=
  (adamsSystem U).map (adamsSystem V) (adamsFractionsMap g) id monotone_id
    (adamsFractionsMap_level g)

section CsRestEnv

private theorem csRest_fracMap_algebraMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) : adamsFractionsMap g (algebraMap P[e] _ x) =
      algebraMap P[k] _ (g.toRingHom x) := by
  rw [adamsFractionsMap_def]
  exact (adamsFractionsMap_existsUnique g).exists.choose_spec x

private theorem csRest_id_apply (x : P[e]) :
    (PresentationMap.id U.toAmbient U.J).toRingHom x = x := by
  simp [PresentationMap.id]

private theorem csRest_comp_apply (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P[e]) :
    (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
  simp [PresentationMap.comp]

private theorem csRest_envRingHom_val (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (y : adamsEnvelope U) (n : ℕ) :
    (adamsEnvelopeRingHom g y).val n = Ideal.quotientMap ((adamsSystem V).level n)
      (adamsFractionsMap g) (adamsFractionsMap_level g n) (y.val n) := rfl

end CsRestEnv

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The induced maps of completions are linear
over ℋ. -/
theorem adamsEnvelopeRingHom_commutes (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : Habiro) : adamsEnvelopeRingHom g (algebraMap Habiro (adamsEnvelope U) x) =
      algebraMap Habiro (adamsEnvelope V) x := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap _ (adamsFractionsMap g) _
      (Ideal.quotientMap _ ((algebraMap P[e] (adamsFractions U)).comp (algebraMap S P[e])) _
        (x.val n)) =
    Ideal.quotientMap _ ((algebraMap P[k] (adamsFractions V)).comp (algebraMap S P[k])) _
      (x.val n)
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  refine congrArg _ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, adamsFractionsMap_def,
    (adamsFractionsMap_existsUnique g).exists.choose_spec]
  exact congrArg (algebraMap P[k] _) (g.over b)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The induced map of completions as an arrow
of commutative ℋ-algebras. -/
@[expose] def adamsEnvelopeMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    adamsEnvelope U ⟶ adamsEnvelope V :=
  CommAlgCat.ofHom (R := Habiro) (X := (adamsEnvelope U : Type)) (Y := (adamsEnvelope V : Type))
    (show adamsEnvelope U →ₐ[Habiro] adamsEnvelope V from
      { adamsEnvelopeRingHom g with commutes' := adamsEnvelopeRingHom_commutes g })

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The identity of a presentation acts as the
identity. -/
theorem adamsEnvelopeMap_id (U : ToricPresentation e R) :
    adamsEnvelopeMap (PresentationMap.id U.toAmbient U.J) = 𝟙 (adamsEnvelope U) := by
  have hid : adamsFractionsMap (PresentationMap.id U.toAmbient U.J) = RingHom.id _ :=
    (adamsFractionsMap_existsUnique (PresentationMap.id U.toAmbient U.J)).unique
      (csRest_fracMap_algebraMap _) fun x => by
        rw [csRest_id_apply]; rfl
  refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
  show adamsEnvelopeRingHom (PresentationMap.id U.toAmbient U.J) y = y
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val n)
  rw [csRest_envRingHom_val, ← hb, Ideal.quotientMap_mk, hid]
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Maps of presentations compose on
completions. -/
theorem adamsEnvelopeMap_comp (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    adamsEnvelopeMap (g.comp f) = adamsEnvelopeMap f ≫ adamsEnvelopeMap g := by
  have hcomp : adamsFractionsMap (g.comp f) =
      (adamsFractionsMap g).comp (adamsFractionsMap f) :=
    (adamsFractionsMap_existsUnique (g.comp f)).unique (csRest_fracMap_algebraMap _) fun x => by
      rw [RingHom.comp_apply, csRest_fracMap_algebraMap, csRest_fracMap_algebraMap,
        csRest_comp_apply]
  refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
  show adamsEnvelopeRingHom (g.comp f) y = adamsEnvelopeRingHom g (adamsEnvelopeRingHom f y)
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val n)
  rw [csRest_envRingHom_val, csRest_envRingHom_val, csRest_envRingHom_val, ← hb,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hcomp]
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The assignment (P,K) ↦ D(P,K) on toric
presentations, functorial for substitutions. It is the input for the same Čech nerves which define
C_ℋ. -/
@[expose] def adamsData : EnvelopeData where
  obj U := adamsEnvelope U
  map g _ := adamsEnvelopeMap g
  map_id U := adamsEnvelopeMap_id U
  map_comp f g _ _ _ := adamsEnvelopeMap_comp f g

section CsRestMultiplication

private theorem csRest_Bf_ext (U : ToricPresentation e R) {T : Type} [CommRing T]
    [Algebra P[e] T] {f g : U.toAmbient.Bf U.J →ₐ[P[e]] T}
    (hfg : ∀ p (x : U.toAmbient.Ef U.J p),
      f (U.toAmbient.includeFraction U.J p x) = g (U.toAmbient.includeFraction U.J p x)) :
    f = g := by
  have he : CommAlgCat.ofHom f = CommAlgCat.ofHom g := by
    apply Sigma.hom_ext
    intro p
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (hfg p)
  exact congrArg CommAlgCat.Hom.hom he

private theorem csRest_adamsFractions_eq (U : ToricPresentation e R) :
    adamsFractions U = ⨆ p : Nat.Primes, (U.toAmbient.Ef U.J p).map (toCommonFractions U p) := by
  rw [adamsFractions]
  congr 1
  funext p
  rw [show U.a = U.J ⊔ Ideal.span {algebraMap S P[e] h} from rfl, fractional_add_h]

private theorem csRest_multiplication_injective (U : ToricPresentation e R)
    (μ : U.toAmbient.Bf U.J →ₐ[P[e]] Localization (adamsDenoms U))
    (hμ : ∀ p (x : U.toAmbient.Ef U.J p),
      μ (U.toAmbient.includeFraction U.J p x) = toCommonFractions U p x.val) :
    Function.Injective μ := by
  let L := U.toAmbient
  let C := Localization (rationalAdamsDenoms P[e])
  let ι : Localization (adamsDenoms U) →ₐ[P[e]] C :=
    IsLocalization.liftAlgHom (M := adamsDenoms U) (f := Algebra.ofId P[e] C)
      (fun y => IsLocalization.map_units C
        (⟨y.val, iSup_le (fun p => L.denoms_le_rationalAdamsDenoms p) y.property⟩ :
          rationalAdamsDenoms P[e]))
  let ν : Localization (ADII.adamsDenoms P[e]) →ₐ[P[e]] C :=
    { adamsRationalize P[e] with commutes' := adamsRationalize_algebraMap P[e] }
  have hcomp : ι.comp μ = ν.comp (L.multiplication U.J) := by
    apply csRest_Bf_ext U
    intro p x
    have he : ι.toRingHom.comp (toCommonFractions U p).toRingHom =
        L.factorToRational p := by
      apply IsLocalization.ringHom_ext (L.denoms p)
      exact RingHom.ext fun y => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]
        exact (L.factorToRational_algebraMap p y).symm
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hμ]
    exact (RingHom.congr_fun he x.val).trans (L.multiplication_includeFraction U.J p x).symm
  intro x y he
  apply L.multiplication_injective U.J
  apply L.adamsRationalize_injective
  exact (DFunLike.congr_fun hcomp x).symm.trans
    ((congrArg ι he).trans (DFunLike.congr_fun hcomp y))

end CsRestMultiplication

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof), Equation (I.1.2.2.1). Multiplication of
fractions identifies the tensor product over P of the prime-wise envelopes E_p^f with the
prime-power Adams algebra F. -/
theorem multiplication_existsUnique (U : ToricPresentation e R) :
    ∃! ρ : U.toAmbient.Bf U.J ≃ₐ[P[e]] adamsFractions U,
      ∀ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p),
        (ρ (U.toAmbient.includeFraction U.J p x)).val = toCommonFractions U p x.val := by
  let L := U.toAmbient
  let f (p : Nat.Primes) : L.Ef U.J p →ₐ[P[e]] Localization (adamsDenoms U) :=
    (toCommonFractions U p).comp (L.Ef U.J p).val
  let μ : L.Bf U.J →ₐ[P[e]] Localization (adamsDenoms U) :=
    (Sigma.desc fun p => CommAlgCat.ofHom (f p)).hom
  have hμ (p : Nat.Primes) (x : L.Ef U.J p) :
      μ (L.includeFraction U.J p x) = toCommonFractions U p x.val :=
    congrArg (fun k => k.hom x) (Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (f p)) p)
  have hμinj := csRest_multiplication_injective U μ hμ
  have hμrange : μ.range = adamsFractions U := by
    rw [csRest_adamsFractions_eq U]
    apply le_antisymm
    · let A := ⨆ p : Nat.Primes, (L.Ef U.J p).map (toCommonFractions U p)
      let i (p : Nat.Primes) : L.Ef U.J p →ₐ[P[e]] A :=
        (f p).codRestrict A (fun x => le_iSup
          (fun q : Nat.Primes => (L.Ef U.J q).map (toCommonFractions U q)) p
            ⟨x.val, x.property, rfl⟩)
      let g : L.Bf U.J →ₐ[P[e]] A :=
        (Sigma.desc fun p => CommAlgCat.ofHom (i p)).hom
      have hg : A.val.comp g = μ := by
        apply csRest_Bf_ext U
        intro p x
        have hh : g (L.includeFraction U.J p x) = i p x :=
          congrArg (fun k => k.hom x) (Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (i p)) p)
        rw [AlgHom.comp_apply, hh, hμ]
        rfl
      rintro _ ⟨b, rfl⟩
      rw [← hg]
      exact (g b).property
    · refine iSup_le fun p => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨L.includeFraction U.J p ⟨x, hx⟩, hμ p ⟨x, hx⟩⟩
  let ρ := (AlgEquiv.ofInjective μ hμinj).trans (Subalgebra.equivOfEq _ _ hμrange)
  have hρ (p : Nat.Primes) (x : L.Ef U.J p) :
      (ρ (L.includeFraction U.J p x)).val = toCommonFractions U p x.val := hμ p x
  refine ⟨ρ, hρ, fun ψ hψ => ?_⟩
  have hh : (adamsFractions U).val.comp ψ.toAlgHom =
      (adamsFractions U).val.comp ρ.toAlgHom :=
    csRest_Bf_ext U (fun p x => (hψ p x).trans (hρ p x).symm)
  exact AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun hh x)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The isomorphism given by multiplication of
fractions from the tensor product of the prime-wise envelopes to F. -/
def multiplication (U : ToricPresentation e R) :
    U.toAmbient.Bf U.J ≃ₐ[P[e]] adamsFractions U :=
  (multiplication_existsUnique U).exists.choose

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of `multiplication`. -/
theorem multiplication_def (U : ToricPresentation e R) :
    multiplication U = (multiplication_existsUnique U).exists.choose := by
  rfl

open scoped Pointwise in
/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The ideals G_r agree under multiplication
of fractions, since K = (h,J) and b_r = [r]_q!. -/
theorem multiplication_level (U : ToricPresentation e R) (r : ℕ) :
    (adamsSystem U).level r =
      (U.fractional.GSystem.level r).map (multiplication U).toRingEquiv.toRingHom := by
  classical
  let ρ := multiplication U
  let f := ρ.toRingEquiv.toRingHom
  cases r with
  | zero =>
    have h1 : U.toT 0 1 = 0 := csRest_toT_eq_zero U 0 (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    have hk : RingHom.ker (adamsJet U 0) = ⊤ := by
      rw [Ideal.eq_top_iff_one, RingHom.mem_ker, ← map_one (algebraMap P[e] (adamsFractions U)), csRest_jet_algebraMap]
      exact h1
    have hd : d 0 = 1 := by rw [d_eq_prod, Finset.prod_range_zero]
    show adamsLevel U 0 = (⊤ : Ideal (U.toAmbient.Bf U.J)).map f
    rw [adamsLevel, hk, hd, map_one, map_one, Ideal.span_singleton_one, Ideal.map_top, Ideal.mul_top]
  | succ n =>
    let τ : U.toAmbient.Bf U.J →+* U.T (n + 1) :=
      U.fractional.tau ⟨n + 1, n.succ_pos⟩
    let g := ρ.symm.toRingEquiv.toRingHom
    have hτ : τ.comp g = adamsJet U (n + 1) := by
      apply (adamsJet_existsUnique U (n + 1)).unique
      · intro x
        rw [RingHom.comp_apply]
        have hx : g (algebraMap P[e] (adamsFractions U) x) =
            algebraMap P[e] (U.toAmbient.Bf U.J) x := ρ.symm.commutes x
        rw [hx]
        exact U.fractional.tau_coeff ⟨n + 1, n.succ_pos⟩ x
      · exact csRest_jet_algebraMap U (n + 1)
    have hker : RingHom.ker τ = (RingHom.ker (adamsJet U (n + 1))).comap f := by
      ext x
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← hτ, RingHom.comp_apply]
      exact Iff.of_eq (congrArg (fun z => τ z = 0) (ρ.symm_apply_apply x)).symm
    have hG : U.fractional.GSystem.level (n + 1) =
        algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] (d (n + 1))) •
          RingHom.ker τ := rfl
    have hf : f (algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] (d (n + 1)))) =
        algebraMap P[e] (adamsFractions U) (algebraMap S P[e] (d (n + 1))) :=
      ρ.commutes _
    show adamsLevel U (n + 1) = (U.fractional.GSystem.level (n + 1)).map f
    rw [hG, Ideal.map_pointwise_smul, hf, hker, Ideal.map_comap_of_surjective f ρ.surjective,
      adamsLevel, ← Submodule.ideal_span_singleton_smul]
    rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The map from the envelope 𝒟_ℋ(P,J),
completed for the ideals H_r, to the completion of F for the ideals G_r. The two filtrations are
cofinal by Theorem I.1.3.3.2. -/
@[expose] def envelopeComparison (U : ToricPresentation e R) :
    U.habiroEnvelope →+* adamsEnvelope U :=
  (U.fractional.GSystem.map (adamsSystem U) (multiplication U).toRingEquiv.toRingHom id monotone_id
    (fun r => by rw [multiplication_level]; exact Ideal.le_comap_map)).comp
      U.fractional.GHEquiv.symm.toRingHom

section CsRestCompletion

private theorem csRest_limit_bijective {A B : Type*} [CommRing A] [CommRing B]
    (F : Masullo.System A) (G : Masullo.System B) (f : A ≃+* B)
    (h : ∀ n, G.level n = (F.level n).map f.toRingHom)
    (hle : ∀ n, F.level n ≤ (G.level n).comap f.toRingHom) :
    Function.Bijective (F.map G f.toRingHom id monotone_id hle) := by
  have e (n : ℕ) : Function.Bijective (Ideal.quotientMap (G.level n) f.toRingHom (hle n)) :=
    (Ideal.quotientEquiv (F.level n) (G.level n) f (h n)).bijective
  constructor
  · intro x y hxy
    exact Subtype.ext (funext fun n => (e n).1
      (congrArg (fun z : G.limit => z.val n) hxy))
  · intro y
    choose x hx using fun n => (e n).2 (y.val n)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    apply (e n).1
    rw [hx n, ← G.compat y (Nat.le_succ n), ← hx (n + 1)]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n + 1))
    rw [← ha]
    rfl

end CsRestCompletion

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The two h-factorial completions agree. -/
theorem envelopeComparison_bijective (U : ToricPresentation e R) :
    Function.Bijective (envelopeComparison U) := by
  exact (csRest_limit_bijective U.fractional.GSystem (adamsSystem U)
    (multiplication U).toRingEquiv (multiplication_level U) _).comp U.fractional.GHEquiv.symm.bijective

section CsRestComparison

private theorem csRest_comparison_le (U : ToricPresentation e R) (n : ℕ) :
    U.fractional.HSystem.level (3 * n) ≤
      ((adamsSystem U).level n).comap (multiplication U).toRingEquiv.toRingHom := by
  rw [multiplication_level]
  exact (U.fractional.H_three_le_G n).trans Ideal.le_comap_map

private theorem csRest_comparison_val (U : ToricPresentation e R) (x : U.habiroEnvelope) (n : ℕ) :
    (envelopeComparison U x).val n = Ideal.quotientMap ((adamsSystem U).level n)
      (multiplication U).toRingEquiv.toRingHom (csRest_comparison_le U n) (x.val (3*n)) := by
  have hG : U.fractional.GSystem.level n ≤
      ((adamsSystem U).level n).comap (multiplication U).toRingEquiv.toRingHom := by
    rw [multiplication_level]
    exact Ideal.le_comap_map
  have hH : U.fractional.HSystem.level (3*n) ≤
      (U.fractional.GSystem.level n).comap (RingHom.id _) := U.fractional.H_three_le_G n
  change Ideal.quotientMap ((adamsSystem U).level n) (multiplication U).toRingEquiv.toRingHom hG
      (Ideal.quotientMap (U.fractional.GSystem.level n) (RingHom.id _) hH (x.val (3*n))) = _
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3*n))
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.id_apply]

private theorem csRest_comparison_commutes (U : ToricPresentation e R) (x : Habiro) :
    envelopeComparison U (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Habiro (adamsEnvelope U) x := by
  refine Subtype.ext (funext fun n => ?_)
  rw [csRest_comparison_val]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3*n))
  have hn : Ideal.Quotient.mk (habiroSystem.level n) b = x.val n := by
    rw [← habiroSystem.compat x (show n ≤ 3*n by omega), ← hb, Ideal.Quotient.factor_mk]
  have hH : habiroSystem.level (3*n) ≤ (U.fractional.HSystem.level (3*n)).comap
      ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])) := by
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H U.fractional (3*n)))
  change Ideal.quotientMap _ (multiplication U).toRingEquiv.toRingHom (csRest_comparison_le U n)
      (Ideal.quotientMap (U.fractional.HSystem.level (3*n))
        ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])) hH (x.val (3*n))) =
    Ideal.quotientMap ((adamsSystem U).level n)
      ((algebraMap P[e] (adamsFractions U)).comp (algebraMap S P[e])) (habiroLevel_le U n) (x.val n)
  rw [← hb, ← hn, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (Ideal.Quotient.mk _) ((multiplication U).commutes _)

private def csRest_envelopeArrow (U : ToricPresentation e R) :
    U.habiroEnvelope ⟶ adamsEnvelope U :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.habiroEnvelope : Type)) (Y := (adamsEnvelope U : Type))
    (show U.habiroEnvelope →ₐ[Habiro] adamsEnvelope U from
      { envelopeComparison U with commutes' := csRest_comparison_commutes U })

private theorem csRest_fracMap_coeff (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) : ToricPresentation.fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) x) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x, ToricPresentation.fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p) (Subtype.ext
    (IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p) (g.maps_denoms p) x))

private theorem csRest_multiplication_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (b : U.toAmbient.Bf U.J) :
    multiplication V (ToricPresentation.fractionalMap g b) =
      adamsFractionsMap g (multiplication U b) := by
  let f := (multiplication V).toRingEquiv.toRingHom.comp
    ((ToricPresentation.fractionalMap g).comp (multiplication U).symm.toRingEquiv.toRingHom)
  have hf : ∀ x : P[e], f (algebraMap P[e] (adamsFractions U) x) =
      algebraMap P[k] (adamsFractions V) (g.toRingHom x) := by
    intro x
    have hx : (multiplication U).symm (algebraMap P[e] (adamsFractions U) x) =
        algebraMap P[e] (U.toAmbient.Bf U.J) x := (multiplication U).symm.commutes x
    change multiplication V (ToricPresentation.fractionalMap g
      ((multiplication U).symm (algebraMap P[e] (adamsFractions U) x))) = _
    rw [hx, csRest_fracMap_coeff]
    exact (multiplication V).commutes _
  have he := (adamsFractionsMap_existsUnique g).unique hf (csRest_fracMap_algebraMap g)
  have hb := RingHom.congr_fun he (multiplication U b)
  change multiplication V (ToricPresentation.fractionalMap g
    ((multiplication U).symm (multiplication U b))) = _ at hb
  rwa [AlgEquiv.symm_apply_apply] at hb

private theorem csRest_envelopeArrow_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    ToricPresentation.habiroEnvelopeMap g ≫ csRest_envelopeArrow V =
      csRest_envelopeArrow U ≫ adamsEnvelopeMap g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun n => ?_))
  change (envelopeComparison V (ToricPresentation.habiroEnvelopeRingHom g x)).val n =
    (adamsEnvelopeRingHom g (envelopeComparison U x)).val n
  rw [csRest_comparison_val, csRest_envRingHom_val, csRest_comparison_val]
  have hH : U.fractional.HSystem.level (3*n) ≤
      (V.fractional.HSystem.level (3*n)).comap (ToricPresentation.fractionalMap g) :=
    ToricPresentation.fractionalMap_H g (3*n)
  change Ideal.quotientMap _ (multiplication V).toRingEquiv.toRingHom (csRest_comparison_le V n)
      (Ideal.quotientMap (V.fractional.HSystem.level (3*n)) (ToricPresentation.fractionalMap g) hH
        (x.val (3*n))) = _
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3*n))
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (csRest_multiplication_natural g b)

private def csRest_finiteArrow (U : ToricPresentation e R) :
    cech habiroData U ⟶ cech adamsData U where
  app a := csRest_envelopeArrow (U.blocks a.len)
  naturality _ _ f := csRest_envelopeArrow_natural (blockPresentationMap U f.toOrderHom)

private theorem csRest_presentation_ext
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have he : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun hfg)
      subst g
      rfl

open _root_.Masullo.ADII.Affine in
private theorem csRest_stage_square {A B : smoothRings.FullSubcategory} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    Hab.stageMap habiroData f V W hw ≫ csRest_finiteArrow (stage B W) =
      csRest_finiteArrow (stage A V) ≫ Hab.stageMap adamsData f V W hw := by
  apply NatTrans.ext
  funext a
  let v := labelMap f V W hw
  obtain ⟨g, hgJ, hg, eg⟩ := substitution_app adamsData (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  obtain ⟨p, hpJ, hp, ep⟩ := substitution_app habiroData (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  have he : p = g := csRest_presentation_ext (hp.trans hg.symm)
  subst p
  rw [NatTrans.comp_app, NatTrans.comp_app]
  unfold Hab.stageMap
  rw [ep, eg]
  exact csRest_envelopeArrow_natural g

open _root_.Masullo.ADII.Affine in
private def csRest_stagesArrow (A : smoothRings.FullSubcategory) :
    stages habiroData A ⟶ stages adamsData A where
  app V := csRest_finiteArrow (stage A V)
  naturality V W i := csRest_stage_square (𝟙 A) V W (fun _ hx => leOfHom i hx)

private theorem csRest_paste {C : Type*} [Category* C]
    {X Y X' Y' P Q P' Q' : C}
    {i : X ⟶ P} {j : Y ⟶ Q} {i' : X' ⟶ P'} {j' : Y' ⟶ Q'}
    {f : P ⟶ Q} {g : P' ⟶ Q'} {u : X ⟶ Y} {v : X' ⟶ Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (hi : i ≫ f = u ≫ j) (hi' : i' ≫ g = v ≫ j')
    (ha : i ≫ a = s ≫ i') (hb : j ≫ b = t ≫ j') (hs : u ≫ t = s ≫ v) :
    i ≫ f ≫ b = i ≫ a ≫ g := by
  rw [← Category.assoc, hi, Category.assoc, hb, ← Category.assoc, hs,
    Category.assoc, ← hi', ← Category.assoc, ← ha, Category.assoc]

open _root_.Masullo.ADII.Affine in
private def csRest_commonArrow : commonFunctor habiroData ⟶ commonFunctor adamsData where
  app A := colimMap (csRest_stagesArrow A)
  naturality A B f := by
    apply colimit.hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    exact csRest_paste (ι_commonMap habiroData f V W hw)
      (ι_commonMap adamsData f V W hw) (ι_colimMap (csRest_stagesArrow A) V)
      (ι_colimMap (csRest_stagesArrow B) W) (csRest_stage_square f V W hw)

private theorem csRest_commonArrow_isIso : IsIso csRest_commonArrow := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  have h : IsIso (csRest_stagesArrow A) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro V
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro a
    change IsIso (csRest_envelopeArrow ((Affine.stage A V).blocks a.len))
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (envelopeComparison_bijective ((Affine.stage A V).blocks a.len))
  exact (colim (J := Affine.generatingSets A.obj)).map_isIso (csRest_stagesArrow A)

end CsRestComparison

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The identification of completions commutes
with substitutions and with the maps of charts. It gives a unique isomorphism of cosimplicial
ℋ-algebras, natural in the smooth ring, with the given value for each generating set V. -/
theorem nerveComparison_existsUnique :
    ∃! η : commonFunctor habiroData ≅ commonFunctor adamsData,
      ∀ (A : Affine.smoothRings.FullSubcategory) (V : Affine.generatingSets A.obj)
        (a : SimplexCategory) (x : ((Affine.stage A V).blocks a.len).habiroEnvelope),
        ((η.hom.app A).app a).hom (((colimit.ι (stages habiroData A) V).app a).hom x) =
          ((colimit.ι (stages adamsData A) V).app a).hom
            (envelopeComparison ((Affine.stage A V).blocks a.len) x) := by
  let := csRest_commonArrow_isIso
  let η := asIso csRest_commonArrow
  have hη (A : Affine.smoothRings.FullSubcategory) (V : Affine.generatingSets A.obj)
      (a : SimplexCategory) (x : ((Affine.stage A V).blocks a.len).habiroEnvelope) :
      ((η.hom.app A).app a).hom (((colimit.ι (stages habiroData A) V).app a).hom x) =
        ((colimit.ι (stages adamsData A) V).app a).hom
          (envelopeComparison ((Affine.stage A V).blocks a.len) x) := by
    have he := congrArg (fun t => (t.app a).hom x) (ι_colimMap (csRest_stagesArrow A) V)
    simp only [NatTrans.comp_app, CommAlgCat.hom_comp] at he
    exact he
  refine ⟨η, hη, fun ξ hξ => ?_⟩
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply colimit.hom_ext
  intro V
  apply NatTrans.ext
  funext a
  exact CommAlgCat.hom_ext (AlgHom.ext fun x => (hξ A V a x).trans (hη A V a x).symm)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The natural isomorphism of common
cosimplicial algebras. -/
def nerveComparison : commonFunctor habiroData ≅ commonFunctor adamsData :=
  nerveComparison_existsUnique.exists.choose

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of `nerveComparison`. -/
theorem nerveComparison_def :
    nerveComparison = nerveComparison_existsUnique.exists.choose := by
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The complex C_(H_A)(R) = colim_V Tot D_V^• of the
prime-power fractions, functorial in the smooth ℤ-algebra R. No further completion is applied. -/
@[expose] def cyclotomicCohomology : Affine.smoothRings.FullSubcategory ⥤
    DerivedCategory (ModuleCat.{0} Habiro) :=
  derivedTotalFunctor adamsData

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The identification of the total complexes
in the derived category of ℋ-modules. -/
@[expose] def nerveComparisonDerived : derivedTotalFunctor habiroData ≅ cyclotomicCohomology :=
  Functor.isoWhiskerRight nerveComparison ((Functor.whiskeringRight SimplexCategory _ _).obj
    (modules Habiro) ⋙ AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro) ⋙
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro) ⋙ DerivedCategory.Q)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (proof). The colimit over V is equivalent to any
one of its terms and each term is derived complete for the ideals (h^r [r]_q!). Thus the final
completion in the definition of C_ℋ(R) changes nothing.
Forward proof: the independence of the presentation is Theorem I.1.6.3.1, in
`Masullo.PartI.Chapter1.TaylorModel.TangentNerve`. The completeness of one term is the argument of
Lemma II.1.6.2.1 for the ideals (h^r [r]_q!). After Taylor completion the statement is
`Masullo.ADII.Hab.isIso_habiroCohomologyUnit_taylor` in
`Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial`. -/
theorem isIso_habiroCohomologyUnit : IsIso habiroCohomologyUnit := by
  obtain ⟨_, _, _, _, _, _, _, _, hu, _⟩ :=
    Masullo.Complete.CrystallineSite.comparison_natural_mul
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have hi : IsIso (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro A
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ (habiroCohomologyComplexUnit.app A)).mpr (hu A)
  have : IsIso (habiroCohomologyUnit ≫ e.hom) := he.symm ▸ hi
  exact IsIso.of_isIso_comp_right habiroCohomologyUnit e.hom

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The equivalence C_(H_A)(R) ≃ C_ℋ(R), natural in
the smooth ℤ-algebra R. -/
def cyclotomicComparison : cyclotomicCohomology ≅ habiroCohomology :=
  nerveComparisonDerived.symm ≪≫ @asIso _ _ _ _ _ isIso_habiroCohomologyUnit

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of
`cyclotomicComparison`. -/
theorem cyclotomicComparison_def :
    cyclotomicComparison =
      nerveComparisonDerived.symm ≪≫ @asIso _ _ _ _ _ isIso_habiroCohomologyUnit := by
  rfl

end AdamsAlgebra

end Masullo.ADIV.CompletedSupplements
