module

public import Masullo.AppendixA.PresentationSites.AdmissibleSite
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Masullo.AppendixA.PresentationSites.ObstructionAndDescent_Imports

/-! Complete, Appendix A.

ADI v1, end of §5.2 and §5.3, pp. 58–59 (TeX lines 3961–4052): Example 5.2.1, rank-one
localizations, changes of the chosen list, and the completed structure sheaf.

Example 5.2.1 (graph equivalence at finite precision, with the completed quasi-isomorphism),
Definition 5.2.5 (`def:i46-rank-one-cover`) and Lemma 5.2.6 (`lem:i46-rank-one`); Lemma 5.3.1
(`lem:i46-constant-coefficient`) with its `2`-adic and completed versions, Proposition 5.3.2
(`prop:sitecoefficientobstruction`) with joint witnesses, and Definition 5.3.3
(`def:i46-completed-module`), the completed structure sheaf on `𝒯_R` with its inverse limit
topology and its `Ŝ`-module structure.

The toric line `S[Y]` is `P[1] = MvPolynomial (Fin 1) S` with `Y = X₀`; the toric plane
`S[Y₀, Y₁]` is `P[2]`. A "semilinear map extending substitution on polynomial coefficients" from
`𝒪_{q;a,b}(A, v)` to `𝒪_{q;a,b}(A', w)` along `ρ : A → A'` is a `ρ`-semilinear map sending the class
of the symbol `1` to the class of `1` (it then sends the class of `p · 1` to that of `ρ(p) · 1`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Shared helpers: the augmentation to `ℚ` and the class of `1` -/

section Sec5dShared

variable {A : Type} [CommRing A] [Algebra S A]

private theorem sec5d_exists_base :
    ∃ U₀ : SitePresentation S S, U₀.arity = 0 ∧ U₀.ε = AlgHom.id S S := by
  obtain ⟨V, hε, ha, hreg⟩ := Presentation.empty_witness
  exact ⟨V.toSite hreg, ha, hε⟩

/-- The augmentation followed by `q ↦ 1` and `ℤ → ℚ`. -/
private def sec5d_aug (U : SitePresentation A S) : A →+* ℚ :=
  ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom (1 : ℤ))).comp U.ε.toRingHom

private theorem sec5d_aug_apply (U : SitePresentation A S) (x : A) :
    sec5d_aug U x = (((U.ε x).eval 1 : ℤ) : ℚ) := rfl

private theorem sec5d_aug_algebraMap (U : SitePresentation A S) (s : S) :
    sec5d_aug U (algebraMap S A s) = ((s.eval 1 : ℤ) : ℚ) := by
  rw [sec5d_aug_apply, U.ε.commutes s, Algebra.algebraMap_self_apply]

private theorem sec5d_aug_denoms (U : SitePresentation A S) :
    ∀ y : scalarDenoms A, IsUnit (sec5d_aug U y) := by
  rintro ⟨y, hy⟩
  refine Submonoid.closure_induction (motive := fun y _ ↦ IsUnit (sec5d_aug U y)) ?_ ?_ ?_ hy
  · rintro _ ⟨n, rfl⟩
    rw [sec5d_aug_algebraMap, qInt_eval_one, Int.cast_natCast]
    exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  · rw [map_one]; exact isUnit_one
  · intro x y _ _ hx hy
    rw [map_mul]; exact hx.mul hy

/-- The extension of `sec5d_aug` to the scalar localization. -/
private def sec5d_chi (U : SitePresentation A S) : Localization (scalarDenoms A) →+* ℚ :=
  IsLocalization.lift (M := scalarDenoms A) (sec5d_aug_denoms U)

private theorem sec5d_chi_algebraMap (U : SitePresentation A S) (x : A) :
    sec5d_chi U (algebraMap A _ x) = sec5d_aug U x :=
  IsLocalization.lift_eq _ x

private theorem sec5d_chi_smul (U : SitePresentation A S) (c : A)
    (y : Localization (scalarDenoms A)) : sec5d_chi U (c • y) = sec5d_aug U c * sec5d_chi U y := by
  rw [Algebra.smul_def, map_mul, sec5d_chi_algebraMap]

private theorem sec5d_h_eval : (h.eval 1 : ℤ) = 0 := by
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem sec5d_chi_power (U : SitePresentation A S) {x : A} (hx : U.ε x = 0) :
    ∀ n, 0 < n → sec5d_chi U (U.power n x) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hrec := congrArg (sec5d_chi U) ((U.power_spec x).2 n hn)
    rw [map_mul, sec5d_chi_algebraMap, sec5d_aug_algebraMap, qInt_eval_one, Int.cast_natCast,
      map_sum] at hrec
    have hz : ∑ j ∈ Finset.Icc 1 n, sec5d_chi U (algebraMap A (Localization (scalarDenoms A))
        (algebraMap S A h ^ (j - 1) * U.lambda.lambda j x) * U.power (n - j) x) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
      rw [map_mul, sec5d_chi_algebraMap, map_mul, map_pow, sec5d_aug_algebraMap, sec5d_h_eval,
        Int.cast_zero]
      rcases Nat.lt_or_ge 1 j with h2 | h1
      · rw [zero_pow (by omega), zero_mul, zero_mul]
      · obtain rfl : j = 1 := by omega
        rw [U.lambda.lambda_one, sec5d_aug_apply, hx, Polynomial.eval_zero, Int.cast_zero,
          mul_zero, zero_mul]
    rw [hz] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

private theorem sec5d_equation_ker (U : SitePresentation A S) (i : Fin U.arity) :
    U.ε (U.equation i) = 0 := by
  have hm : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
    U.generates ▸ Ideal.subset_span ⟨i, rfl⟩
  exact RingHom.mem_ker.mp hm

private theorem sec5d_chi_mixed (U : SitePresentation A S) {ν : Fin U.arity → ℕ}
    (hν : 1 ≤ ∑ i, ν i) : sec5d_chi U (U.mixed ν) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < ν i := by
    by_contra hc
    have h0 : ∑ i, ν i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_not_pos fun hp ↦ hc ⟨i, hp⟩
    omega
  rw [SitePresentation.mixed, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (sec5d_chi_power U (sec5d_equation_ker U i) _ hi)

private theorem sec5d_mixed_zero (U : SitePresentation A S) : U.mixed (fun _ ↦ 0) = 1 := by
  rw [SitePresentation.mixed]
  exact Finset.prod_eq_one fun i _ ↦ (U.power_spec (U.equation i)).1

private theorem sec5d_chi_level (U : SitePresentation A S) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (y : U.mixedSpan) (hy : y ∈ U.level a b) :
    sec5d_chi U (y : Localization (scalarDenoms A)) = 0 := by
  have htail : ∀ t ∈ U.tail b, sec5d_chi U (t : Localization (scalarDenoms A)) = 0 := by
    intro t ht
    rw [SitePresentation.tail] at ht
    refine Submodule.span_induction (p := fun (t : U.mixedSpan) _ ↦
      sec5d_chi U (t : Localization (scalarDenoms A)) = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨ν, hν, rfl⟩
      exact sec5d_chi_mixed U (hb.trans hν)
    · rw [Submodule.coe_zero, map_zero]
    · intro x y _ _ hx hy
      rw [Submodule.coe_add, map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [Submodule.coe_smul, sec5d_chi_smul, hx, mul_zero]
  rw [SitePresentation.level] at hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨z₁, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₁
  obtain ⟨z₂, hz₂, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₂
  rw [Submodule.coe_add, map_add, Submodule.coe_smul, Submodule.coe_smul, sec5d_chi_smul,
    sec5d_chi_smul, htail z₂ hz₂, mul_zero, add_zero, map_pow, sec5d_aug_algebraMap,
    sec5d_h_eval, Int.cast_zero, zero_pow (by omega), zero_mul]

private theorem sec5d_structureOne_ne_zero (U : SitePresentation A S) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) : structureOne U a b ≠ 0 := by
  intro h0
  have hmem : U.generator (fun _ ↦ 0) ∈ U.level a b :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  have hchi := sec5d_chi_level U ha hb _ hmem
  rw [show ((U.generator fun _ ↦ 0 : U.mixedSpan) : Localization (scalarDenoms A)) =
    U.mixed (fun _ ↦ 0) from rfl, sec5d_mixed_zero, map_one] at hchi
  exact one_ne_zero hchi

end Sec5dShared

/-! ### Example 5.2.1: a graph equivalence at finite precision -/

section

private def sec5d_g_phi : S →+* Polynomial ℚ :=
  Polynomial.C.comp ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1))

private def sec5d_g_psi : P[1] →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom sec5d_g_phi (fun _ ↦ Polynomial.X)

private theorem sec5d_g_psi_alg (s : S) :
    sec5d_g_psi (algebraMap S P[1] s) = Polynomial.C ((s.eval 1 : ℤ) : ℚ) := by
  rw [MvPolynomial.algebraMap_eq]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem sec5d_g_psi_X : sec5d_g_psi (MvPolynomial.X 0) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem sec5d_g_psi_unit (y : scalarDenoms P[1]) : IsUnit (sec5d_g_psi y) := by
  have hle : scalarDenoms P[1] ≤ (IsUnit.submonoid (Polynomial ℚ)).comap sec5d_g_psi := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    change IsUnit (sec5d_g_psi (algebraMap S P[1] (qInt (n + 1))))
    rw [sec5d_g_psi_alg, Masullo.ADI.qInt_eval_one]
    refine Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ?_)
    exact_mod_cast Nat.succ_ne_zero n
  exact hle y.2

private def sec5d_g_chi : Localization (scalarDenoms P[1]) →+* Polynomial ℚ :=
  IsLocalization.lift (M := scalarDenoms P[1]) sec5d_g_psi_unit

private theorem sec5d_g_chi_alg (x : P[1]) :
    sec5d_g_chi (algebraMap P[1] (Localization (scalarDenoms P[1])) x) = sec5d_g_psi x :=
  IsLocalization.lift_eq _ x

private theorem sec5d_g_chi_power (U : SitePresentation P[1] S)
    (hl : U.lambda.IsLine (MvPolynomial.X 0)) :
    sec5d_g_chi (U.power 1 (MvPolynomial.X 0)) = Polynomial.X ∧
      ∀ n, Polynomial.X ^ n ∣ sec5d_g_chi (U.power n (MvPolynomial.X 0)) := by
  have hrec : ∀ n : ℕ, 0 < n → Polynomial.C (n : ℚ) * sec5d_g_chi (U.power n (MvPolynomial.X 0)) =
      Polynomial.X * sec5d_g_chi (U.power (n - 1) (MvPolynomial.X 0)) := by
    intro n hn
    have h1 := congrArg sec5d_g_chi ((U.power_spec (MvPolynomial.X 0)).2 n hn)
    rw [map_mul, map_sum, sec5d_g_chi_alg, sec5d_g_psi_alg, Masullo.ADI.qInt_eval_one,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)] at h1
    · rw [map_mul, sec5d_g_chi_alg, Nat.sub_self, pow_zero, one_mul, U.lambda.lambda_one,
        sec5d_g_psi_X] at h1
      rw [← h1]
      simp only [Int.cast_natCast]
    · intro j hj hj1
      have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [hl.lambda_eq_zero hj2, mul_zero, map_zero, zero_mul, map_zero]
  have hp0 : sec5d_g_chi (U.power 0 (MvPolynomial.X 0)) = 1 := by
    rw [(U.power_spec (MvPolynomial.X 0)).1, map_one]
  refine ⟨?_, fun n ↦ ?_⟩
  · have h1 := hrec 1 Nat.one_pos
    rw [Nat.sub_self, hp0, mul_one, Nat.cast_one, Polynomial.C_1, one_mul] at h1
    exact h1
  · induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have h1 := hrec (n + 1) n.succ_pos
      rw [Nat.add_sub_cancel] at h1
      have hu : IsUnit (Polynomial.C ((n + 1 : ℕ) : ℚ)) :=
        Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by exact_mod_cast Nat.succ_ne_zero n))
      refine (hu.dvd_mul_left).mp ?_
      rw [h1, pow_succ']
      exact mul_dvd_mul_left _ ih

private theorem sec5d_g_level (U : SitePresentation P[1] S)
    (hmix : ∀ ν : Fin U.arity → ℕ, 2 ≤ ∑ i, ν i →
      Polynomial.X ^ 2 ∣ sec5d_g_chi (U.mixed ν))
    (y : U.mixedSpan) (hy : y ∈ U.level 1 2) :
    Polynomial.X ^ 2 ∣ sec5d_g_chi (y : Localization (scalarDenoms P[1])) := by
  have hsm : ∀ (a : P[1]) (t : U.mixedSpan),
      sec5d_g_chi ((a • t : U.mixedSpan) : Localization (scalarDenoms P[1])) =
        sec5d_g_psi a * sec5d_g_chi (t : Localization (scalarDenoms P[1])) := by
    intro a t
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, sec5d_g_chi_alg]
  have htail : ∀ t ∈ U.tail 2,
      Polynomial.X ^ 2 ∣ sec5d_g_chi (t : Localization (scalarDenoms P[1])) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨ν, hν, rfl⟩ := ht
      exact hmix ν hν
    | zero => rw [Submodule.coe_zero, map_zero]; exact dvd_zero _
    | add a b _ _ ha hb => rw [Submodule.coe_add, map_add]; exact dvd_add ha hb
    | smul a t _ ht => rw [hsm]; exact Dvd.dvd.mul_left ht _
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t1, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy1
  obtain ⟨t2, ht2, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy2
  have hh : sec5d_g_psi (algebraMap S P[1] h) = 0 := by
    rw [sec5d_g_psi_alg]
    simp only [Masullo.ADII.h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, Int.cast_zero, Polynomial.C_0]
  rw [Submodule.coe_add, map_add, hsm, hsm, map_pow, hh, pow_one, zero_mul, zero_add]
  exact Dvd.dvd.mul_left (htail t2 ht2) _

end

/-- Paper: Complete Example A.5.2.5, p. 531. For `S[T]` augmented to `S` by `T ↦ 0` with chosen list `(T)`,
the coefficient map from the identity presentation of `S` (empty list) misses the divided power
basis element `T = P₁(T)` at `(a, b) = (1, 2)`: its class is not the class of any `s · 1`, `s ∈ S`
(the classical target imposes `2! F²` only in degrees at least two). -/
theorem graphEquivalence_misses (U : SitePresentation P[1] S)
    (hU : U.lambda.IsLine (MvPolynomial.X 0) ∧ U.ε (MvPolynomial.X 0) = 0 ∧
      List.ofFn U.equation = [MvPolynomial.X 0]) (s : S) :
    structureMk U 1 2 (U.generator fun _ ↦ 1) ≠
      structureMk U 1 2 (algebraMap S P[1] s • U.generator fun _ ↦ 0) := by
  intro heq
  obtain ⟨hl, -, hlist⟩ := hU
  have hlen : U.arity = 1 := by
    have := congrArg List.length hlist
    simpa only [List.length_ofFn, List.length_singleton] using this
  have heqn : ∀ i, U.equation i = MvPolynomial.X 0 := by
    intro i
    have hm : U.equation i ∈ List.ofFn U.equation := (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
    rw [hlist] at hm
    exact List.mem_singleton.mp hm
  obtain ⟨hp1, hpn⟩ := sec5d_g_chi_power U hl
  have hmixconst : ∀ k, U.mixed (fun _ ↦ k) = U.power k (MvPolynomial.X 0) := by
    intro k
    simp only [SitePresentation.mixed, heqn, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hlen, pow_one]
  have hmix : ∀ ν : Fin U.arity → ℕ, 2 ≤ ∑ i, ν i →
      Polynomial.X ^ 2 ∣ sec5d_g_chi (U.mixed ν) := by
    intro ν hν
    rw [SitePresentation.mixed, map_prod]
    refine dvd_trans (pow_dvd_pow _ hν) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ ↦ by rw [heqn i]; exact hpn (ν i))
  have hmem : U.generator (fun _ ↦ 1) - algebraMap S P[1] s • U.generator (fun _ ↦ 0) ∈
      U.level 1 2 := by
    rw [← Submodule.ker_mkQ (U.level 1 2), LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr heq
  have hd := sec5d_g_level U hmix _ hmem
  have hval : sec5d_g_chi ((U.generator (fun _ ↦ 1) -
      algebraMap S P[1] s • U.generator (fun _ ↦ 0) : U.mixedSpan) :
        Localization (scalarDenoms P[1])) =
      Polynomial.X - Polynomial.C ((s.eval 1 : ℤ) : ℚ) := by
    rw [Submodule.coe_sub, Submodule.coe_smul, Algebra.smul_def, map_sub, map_mul,
      sec5d_g_chi_alg, sec5d_g_psi_alg]
    change sec5d_g_chi (U.mixed fun _ ↦ 1) - _ * sec5d_g_chi (U.mixed fun _ ↦ 0) = _
    rw [hmixconst, hmixconst, hp1, (U.power_spec (MvPolynomial.X 0)).1, map_one, mul_one]
  rw [hval] at hd
  have hc := Polynomial.X_pow_dvd_iff.mp hd 1 (by norm_num)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C] at hc
  norm_num at hc

/-- Paper: Complete Example A.5.2.5, p. 531, ADI TeX lines 3961–3965 ("is a quasi-isomorphism of graph complexes").
The same inclusion `S → S[T]` (the graph of `0 : S → S`, Definition 3.2.1, over the zero-variable
polynomial ring) induces a quasi-isomorphism `iX` of completed graph complexes (Proposition 3.2.2),
although at finite precision it misses a coefficient (`graphEquivalence_misses`). -/
theorem graphComparison : QuasiIso (Graph.iX (fun _ : Fin 1 ↦ (0 : P[0]))) :=
  Graph.quasiIso_iX _

section

/-- A ring map between special λ-rings taking a set of line ring generators to line elements
commutes with the λ-operations. -/
private theorem sec5d_w_lambda_hom {A B : Type} [CommRing A] [CommRing B]
    (Λ : TauCeti.PreLambdaStructure A) (hΛ : Λ.IsSpecial) (Λ' : TauCeti.PreLambdaStructure B)
    (hΛ' : Λ'.IsSpecial) (f : A →+* B) (G : Set A) (hG : Subring.closure G = ⊤)
    (hl : ∀ g ∈ G, Λ.IsLine g) (hl' : ∀ g ∈ G, Λ'.IsLine (f g)) (k : ℕ) (x : A) :
    f (Λ.lambda k x) = Λ'.lambda k (f x) := by
  have hM : ∀ y ∈ Submonoid.closure G, Λ.IsLine y ∧ Λ'.IsLine (f y) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact ⟨hl y hy, hl' y hy⟩
    | one => exact ⟨hΛ.isLine_one, by rw [map_one]; exact hΛ'.isLine_one⟩
    | mul a b _ _ ha hb => exact ⟨ha.1.mul hΛ hb.1, by rw [map_mul]; exact ha.2.mul hΛ' hb.2⟩
  have hs : AddSubgroup.closure (Submonoid.closure G : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Subring.mem_closure_iff.mp (hG ▸ Subring.mem_top y)
  have key := Λ.map_totalSeries_eq_of_closure f hs (fun y hy ↦ by
    rw [(hM y hy).1.totalSeries_eq, (hM y hy).2.totalSeries_eq]
    simp only [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X]) x
  have hk := congrArg (PowerSeries.coeff k) key
  rwa [PowerSeries.coeff_map, Λ.coeff_totalSeries, Λ'.coeff_totalSeries] at hk

private theorem sec5d_w_closure_S : Subring.closure ({Polynomial.X} : Set S) = ⊤ := by
  rw [eq_top_iff]
  intro p hp
  clear hp
  induction p using Polynomial.induction_on with
  | C z =>
    have hz : (Polynomial.C z : S) = (z : S) := by simp
    rw [hz]
    exact intCast_mem _ z
  | add p q hp hq => exact add_mem hp hq
  | monomial k z ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem ih (Subring.subset_closure rfl)

private theorem sec5d_w_closure_mv (n : ℕ) :
    Subring.closure (insert (MvPolynomial.C Polynomial.X)
      (Set.range (MvPolynomial.X : Fin n → P[n]))) = ⊤ := by
  rw [eq_top_iff]
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C z =>
      have hz : (MvPolynomial.C (Polynomial.C z) : P[n]) = (z : P[n]) := by simp
      rw [hz]
      exact intCast_mem _ z
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial k z ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact mul_mem ih (Subring.subset_closure (Set.mem_insert _ _))
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- The toric ambient on `P[n]`. -/
private def sec5d_w_amb (n : ℕ) : Masullo.ADII.Ambient P[n] :=
  { lambda := (toric_polynomial (Fin n)).choose
    special := (toric_polynomial (Fin n)).choose_spec.1
    adams_q := fun _ hk ↦ (toric_polynomial (Fin n)).choose_spec.2.1.adams_eq_pow hk
    flat := inferInstance }

private theorem sec5d_w_amb_q (n : ℕ) :
    (sec5d_w_amb n).lambda.IsLine (MvPolynomial.C Polynomial.X) :=
  (toric_polynomial (Fin n)).choose_spec.2.1

private theorem sec5d_w_amb_X (n : ℕ) (i : Fin n) :
    (sec5d_w_amb n).lambda.IsLine (MvPolynomial.X i) :=
  (toric_polynomial (Fin n)).choose_spec.2.2 i

/-- Substitution of the variables is congruent to the identity modulo an ideal containing the
differences on the variables. -/
private theorem sec5d_w_sub_mem {n : ℕ} (I : Ideal P[n]) (φ : P[n] →ₐ[S] P[n])
    (hX : ∀ i, MvPolynomial.X i - φ (MvPolynomial.X i) ∈ I) (f : P[n]) : f - φ f ∈ I := by
  have he : Ideal.Quotient.mkₐ S I = (Ideal.Quotient.mkₐ S I).comp φ :=
    MvPolynomial.algHom_ext fun i ↦ (Ideal.Quotient.eq.mpr (hX i))
  have hf := AlgHom.congr_fun he f
  exact Ideal.Quotient.eq.mp hf

private theorem sec5d_w_gen {n : ℕ} (c : S) (I : Ideal P[n])
    (hI : I ≤ RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom)
    (hX : ∀ i : Fin n, MvPolynomial.X i - MvPolynomial.C c ∈ I) :
    I = RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom := by
  refine le_antisymm hI fun f hf ↦ ?_
  have hmem := sec5d_w_sub_mem I
    ((Algebra.ofId S P[n]).comp (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S))
    (fun i ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact hX i) f
  have hf0 : (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S) f = 0 := hf
  rwa [AlgHom.comp_apply, hf0, map_zero, sub_zero] at hmem

private theorem sec5d_w_regular {n m : ℕ} (c : S) (eq : Fin m → P[n])
    (hgen : Ideal.span (Set.range eq) =
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom)
    (hw : RingTheory.Sequence.IsWeaklyRegular P[n] (List.ofFn eq)) :
    RingTheory.Sequence.IsRegular P[n] (List.ofFn eq) := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨hw, fun ht ↦ ?_⟩
  have hl : Ideal.ofList (List.ofFn eq) = Ideal.span (Set.range eq) :=
    congrArg Ideal.span (Set.ext fun x ↦ List.mem_ofFn' eq x)
  rw [Ideal.smul_eq_mul, Ideal.mul_top, hl, hgen] at ht
  have h1 : (1 : P[n]) ∈
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom :=
    ht ▸ Submodule.mem_top
  exact one_ne_zero ((map_one _).symm.trans (RingHom.mem_ker.mp h1))

/-- The toric presentation `(P[n] ↠ S, Yᵢ ↦ c, eq)`. -/
private def sec5d_w_toric (n : ℕ) (c : S) (m : ℕ) (eq : Fin m → P[n])
    (hgen : Ideal.span (Set.range eq) =
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom)
    (hw : RingTheory.Sequence.IsWeaklyRegular P[n] (List.ofFn eq)) : SitePresentation P[n] S :=
  { toAmbient := sec5d_w_amb n
    ε := MvPolynomial.aeval (fun _ ↦ c)
    onto := fun s ↦ ⟨MvPolynomial.C s, by rw [MvPolynomial.aeval_C]; rfl⟩
    arity := m
    equation := eq
    generates := hgen
    regular := sec5d_w_regular c eq hgen hw }

private theorem sec5d_w_single_weak {n : ℕ} (r : P[n]) (hr : r ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular P[n] (List.ofFn (fun _ : Fin 1 ↦ r)) := by
  have hl : List.ofFn (fun _ : Fin 1 ↦ r) = [r] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
  rw [hl, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  exact fun a b hab ↦ mul_left_cancel₀ hr hab

private theorem sec5d_w_single_gen {n : ℕ} (c : S) (r : P[n])
    (hr : (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S) r = 0)
    (hX : ∀ i : Fin n, MvPolynomial.X i - MvPolynomial.C c ∈ Ideal.span {r}) :
    Ideal.span (Set.range (fun _ : Fin 1 ↦ r)) =
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin n ↦ c) : P[n] →ₐ[S] S).toRingHom := by
  rw [Set.range_const]
  refine sec5d_w_gen c _ ?_ hX
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hr

private theorem sec5d_w_X1_ne : (MvPolynomial.X 1 - MvPolynomial.C 2 : P[2]) ≠ 0 := by
  intro h0
  have h3 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (3 : S)) : P[2] →ₐ[S] S) h0
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_zero] at h3
  have h4 := congrArg (Polynomial.eval (1 : ℤ)) h3
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_sub, Polynomial.eval_ofNat,
    Polynomial.eval_zero] at h4
  omega

private theorem sec5d_w_X0_ne {n : ℕ} (i : Fin n) : (MvPolynomial.X i - MvPolynomial.C 2 : P[n]) ≠ 0 := by
  intro h0
  have h3 := congrArg (MvPolynomial.aeval (fun _ : Fin n ↦ (3 : S)) : P[n] →ₐ[S] S) h0
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_zero] at h3
  have h4 := congrArg (Polynomial.eval (1 : ℤ)) h3
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_sub, Polynomial.eval_ofNat,
    Polynomial.eval_zero] at h4
  omega

/-- The substitution `Y₀ ↦ 2`, `Y₁ ↦ Y₁` on the toric plane. -/
private def sec5d_w_phi : P[2] →ₐ[S] P[2] :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then MvPolynomial.C 2 else MvPolynomial.X 1)

private theorem sec5d_w_phi_X0 : sec5d_w_phi (MvPolynomial.X 0) = MvPolynomial.C 2 := by
  rw [sec5d_w_phi, MvPolynomial.aeval_X]
  simp only [↓reduceIte]

private theorem sec5d_w_phi_X1 : sec5d_w_phi (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  rw [sec5d_w_phi, MvPolynomial.aeval_X]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]

private theorem sec5d_w_phi_C (s : S) : sec5d_w_phi (MvPolynomial.C s) = MvPolynomial.C s := by
  rw [sec5d_w_phi, MvPolynomial.aeval_C]
  rfl

/-- A pair `(Y₀ − 2, r₂)` with `r₂ ≠ 0` at `Y₀ = 2` is weakly regular on the toric plane. -/
private theorem sec5d_w_pair_weak (r₂ : P[2]) (h2 : sec5d_w_phi r₂ ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular P[2]
      (List.ofFn (fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 - MvPolynomial.C 2 else r₂)) := by
  have hl : List.ofFn (fun i : Fin 2 ↦ if i = 0 then
      (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) else r₂) =
      [MvPolynomial.X 0 - MvPolynomial.C 2, r₂] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.isValue,
      ↓reduceIte, one_ne_zero]
  rw [hl, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨fun a b hab ↦ mul_left_cancel₀ (sec5d_w_X0_ne 0) hab, ?_⟩
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro m hm
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨g, _, hg⟩ := hm
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  have hφ := congrArg sec5d_w_phi hg
  rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_sub, sec5d_w_phi_X0, sec5d_w_phi_C,
    sub_self, zero_mul] at hφ
  have hf0 : sec5d_w_phi f = 0 := (mul_eq_zero.mp hφ.symm).resolve_left h2
  have hmem := sec5d_w_sub_mem (Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2])})
    sec5d_w_phi (fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [sec5d_w_phi_X0]
        exact Ideal.subset_span rfl
      · rw [sec5d_w_phi_X1, sub_self]
        exact zero_mem _) f
  rw [hf0, sub_zero, Ideal.mem_span_singleton'] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, Submodule.mem_top, by rw [smul_eq_mul, mul_comm]; exact ha⟩

private theorem sec5d_w_pair_gen (r₂ : P[2])
    (hr : (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S) r₂ = 0)
    (hX : MvPolynomial.X 1 - MvPolynomial.C 2 ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]), r₂}) :
    Ideal.span (Set.range
      (fun i : Fin 2 ↦ if i = 0 then (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) else r₂)) =
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S).toRingHom := by
  have h0 : (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) ∈ Ideal.span (Set.range
      (fun i : Fin 2 ↦ if i = 0 then (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) else r₂)) :=
    Ideal.subset_span ⟨0, by simp only [↓reduceIte]⟩
  have h1 : r₂ ∈ Ideal.span (Set.range
      (fun i : Fin 2 ↦ if i = 0 then (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) else r₂)) :=
    Ideal.subset_span ⟨1, by simp only [Fin.isValue, one_ne_zero, ↓reduceIte]⟩
  refine sec5d_w_gen 2 _ ?_ fun i ↦ ?_
  · rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    change (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S) _ = 0
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte]
      rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      exact sub_self _
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hr
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact h0
    · exact (Ideal.span_le.mpr (by
        rintro x (rfl | rfl)
        · exact h0
        · exact h1)) hX

/-- The toric plane at `Y₀, Y₁ ↦ 2` with list `(Y₀ − 2, r₂)`. -/
private def sec5d_w_plane (r₂ : P[2]) (h2 : sec5d_w_phi r₂ ≠ 0)
    (hr : (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S) r₂ = 0)
    (hX : MvPolynomial.X 1 - MvPolynomial.C 2 ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]), r₂}) : SitePresentation P[2] S :=
  sec5d_w_toric 2 2 2 _ (sec5d_w_pair_gen r₂ hr hX) (sec5d_w_pair_weak r₂ h2)

private theorem sec5d_w_plane_atTwo (r₂ : P[2]) (h2 : sec5d_w_phi r₂ ≠ 0)
    (hr : (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S) r₂ = 0)
    (hX : MvPolynomial.X 1 - MvPolynomial.C 2 ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]), r₂}) :
    IsAtTwo (sec5d_w_plane r₂ h2 hr hX) [MvPolynomial.X 0 - MvPolynomial.C 2, r₂] := by
  refine ⟨sec5d_w_amb_X 2, rfl, ?_⟩
  change List.ofFn (fun i : Fin 2 ↦ if i = 0 then
      (MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]) else r₂) = _
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.isValue,
    ↓reduceIte, one_ne_zero]

/-- The toric line at `Y ↦ c` with a one-element list. -/
private def sec5d_w_line (c : S) (r : P[1]) (hr0 : r ≠ 0)
    (hr : (MvPolynomial.aeval (fun _ : Fin 1 ↦ c) : P[1] →ₐ[S] S) r = 0)
    (hX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C c ∈ Ideal.span {r}) :
    SitePresentation P[1] S :=
  sec5d_w_toric 1 c 1 _ (sec5d_w_single_gen c r hr hX) (sec5d_w_single_weak r hr0)

private theorem sec5d_w_line_list (c : S) (r : P[1]) (hr0 : r ≠ 0)
    (hr : (MvPolynomial.aeval (fun _ : Fin 1 ↦ c) : P[1] →ₐ[S] S) r = 0)
    (hX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C c ∈ Ideal.span {r}) :
    List.ofFn (sec5d_w_line c r hr0 hr hX).equation = [r] := by
  change List.ofFn (fun _ : Fin 1 ↦ r) = _
  simp only [List.ofFn_succ, List.ofFn_zero]

private theorem sec5d_w_aeval_v {n : ℕ} (i : Fin n) :
    (MvPolynomial.aeval (fun _ : Fin n ↦ (2 : S)) : P[n] →ₐ[S] S)
      (MvPolynomial.X i - MvPolynomial.C 2) = 0 := by
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  exact sub_self _

private theorem sec5d_w_mixed_zero {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) : U.mixed (fun _ ↦ 0) = 1 := by
  rw [SitePresentation.mixed]
  exact Finset.prod_eq_one fun i _ ↦ (U.power_spec (U.equation i)).1

end

/-- Paper: Complete Example A.5.2.5, p. 531. Non-vacuity: the presentation `(S[T] → S, T ↦ 0, (T))` exists, its
list is regular, and the inclusion `S → S[T]` is an admissible map from the identity presentation
of `S` with empty list. -/
theorem graphEquivalence_witness :
    ∃ (U : SitePresentation P[1] S) (U₀ : SitePresentation S S),
      U.lambda.IsLine (MvPolynomial.X 0) ∧ U.ε (MvPolynomial.X 0) = 0 ∧
      List.ofFn U.equation = [MvPolynomial.X 0] ∧
      U₀.arity = 0 ∧ IsAdmissible U₀ U (Algebra.ofId S P[1]) := by
  obtain ⟨V, hVε, hV0, hVreg⟩ := Presentation.empty_witness
  have hX0 : (MvPolynomial.X 0 : P[1]) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hr : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : S)) : P[1] →ₐ[S] S) (MvPolynomial.X 0) = 0 :=
    MvPolynomial.aeval_X _ _
  have hX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C (0 : S) ∈
      Ideal.span {(MvPolynomial.X 0 : P[1])} := fun i ↦ by
    rw [Subsingleton.elim i 0, map_zero, sub_zero]
    exact Ideal.subset_span rfl
  refine ⟨sec5d_w_line 0 (MvPolynomial.X 0) hX0 hr hX, V.toSite hVreg, sec5d_w_amb_X 1 0, hr,
    sec5d_w_line_list 0 _ hX0 hr hX, hV0, ?_⟩
  refine isAdmissible_of_disjoint (fun k x ↦ ?_) ?_ (fun _ ↦ ∅)
    (fun i ↦ (Fin.cast hV0 i).elim0) (fun i ↦ (Fin.cast hV0 i).elim0)
  · exact sec5d_w_lambda_hom V.lambda V.special (sec5d_w_amb 1).lambda (sec5d_w_amb 1).special
      (Algebra.ofId S P[1]).toRingHom {Polynomial.X} sec5d_w_closure_S
      (fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact V.isLine_q)
      (fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact sec5d_w_amb_q 1) k x
  · refine AlgHom.ext fun x ↦ ?_
    change (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : S)) : P[1] →ₐ[S] S) (MvPolynomial.C x) = V.ε x
    rw [hVε, MvPolynomial.aeval_C]
    rfl

/-- Paper: Complete Lemma A.5.2.3, p. 531 (joint non-vacuity of `disjointOver`). For the toric plane at
`Y₀, Y₁ ↦ 2` with list `(Y₀ − 2, Y₁ − Y₀)` on both sides, the identity with `Tᵢ = {i}` satisfies all
hypotheses of the disjoint-sum criterion with pairwise disjoint index sets, is admissible, and the
target class of `1` at precision `(1, 2)` is nonzero. -/
theorem disjointNontrivial :
    ∃ (U : SitePresentation P[2] S) (V : SitePresentation P[2] S)
      (T : Fin U.arity → Finset (Fin V.arity)),
      IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.X 0] ∧
      IsAtTwo V [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.X 0] ∧
      (∀ n x, U.lambda.lambda n x = V.lambda.lambda n x) ∧
      V.ε = U.ε ∧ (Pairwise fun i j ↦ Disjoint (T i) (T j)) ∧
      (∀ i, U.equation i = ∑ k ∈ T i, V.equation k) ∧ (∀ i, (T i).Nonempty) ∧
      IsAdmissible U V (AlgHom.id S P[2]) ∧ structureOne V 1 2 ≠ 0 := by
  have h2 : sec5d_w_phi (MvPolynomial.X 1 - MvPolynomial.X 0) ≠ 0 := by
    rw [map_sub, sec5d_w_phi_X0, sec5d_w_phi_X1]
    exact sec5d_w_X1_ne
  have hr : (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S)
      (MvPolynomial.X 1 - MvPolynomial.X 0) = 0 := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact sub_self _
  have hX : MvPolynomial.X 1 - MvPolynomial.C 2 ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]),
        MvPolynomial.X 1 - MvPolynomial.X 0} := by
    have he : (MvPolynomial.X 1 - MvPolynomial.C 2 : P[2]) =
        (MvPolynomial.X 0 - MvPolynomial.C 2) + (MvPolynomial.X 1 - MvPolynomial.X 0) := by ring
    rw [he]
    exact add_mem (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let U := sec5d_w_plane _ h2 hr hX
  exact ⟨U, U, fun i ↦ {i}, sec5d_w_plane_atTwo _ h2 hr hX, sec5d_w_plane_atTwo _ h2 hr hX,
    fun _ _ ↦ rfl, rfl, fun i j hij ↦ Finset.disjoint_singleton.mpr hij,
    fun i ↦ (Finset.sum_singleton _ _).symm, fun i ↦ Finset.singleton_nonempty i,
    isAdmissible_id U, sec5d_structureOne_ne_zero U (le_refl 1) (by decide)⟩

/-! ### Definition 5.2.5 and Lemma 5.2.6: rank-one localizations -/

section RankOne

variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.2.6, p. 532. A finite family `d₁, …, d_k` of rank-one (line) elements of
`A` generating the unit ideal, each `f(dᵢ)` a unit of `R`. -/
@[expose] def IsRankOneFamily (U : SitePresentation A R) {k : ℕ} (dd : Fin k → A) : Prop :=
  (∀ i, U.lambda.IsLine (dd i)) ∧ Ideal.span (Set.range dd) = ⊤ ∧ ∀ i, IsUnit (U.ε (dd i))

variable (R) in
/-- Paper: Complete Definition A.5.2.6, p. 532. The presieve on `op X` in `𝒯_Rᵒᵖ` of the members of a
rank-one family: arrows `X → Y` of `𝒯_R` exhibiting `Y.A` as `A[1/dᵢ]` for some `i`, with the
localized list. -/
@[expose] def rankOnePresieve (X : MarkedObj R) {k : ℕ} (dd : Fin k → X.A) :
    Presieve (Opposite.op X) :=
  fun Y f ↦ ∃ i, @IsLocalization.Away _ _ (dd i) Y.unop.A _ (MarkedObj.ring f.unop).toRingHom.toAlgebra ∧
    List.ofFn Y.unop.U.equation = (List.ofFn X.U.equation).map (MarkedObj.ring f.unop)

variable (R) in
/-- Paper: Complete Definition A.5.2.6, p. 532. The topology on `𝒯_Rᵒᵖ` (before inverting arrows) generated by
the rank-one families: the smallest topology in which each generates a covering sieve. -/
@[expose] def rankOneTopology : GrothendieckTopology (MarkedObj R)ᵒᵖ :=
  sInf {J | ∀ (X : MarkedObj R) (k : ℕ) (dd : Fin k → X.A), IsRankOneFamily X.U dd →
    Sieve.generate (rankOnePresieve R X dd) ∈ J (Opposite.op X)}

/-- Paper: Complete Lemma A.5.2.7, proof, p. 532. Each member of a rank-one family carries the localized
presentation: the `Λ`-structure extends to `A[1/dᵢ]` (as `Ψⁿ(dᵢ) = dᵢⁿ`), the quotient remains
`R`, the localized list is regular, the localization map is admissible, and it identifies the ordinary
localization of every finite structure module with the localized structure module, `A`-linearly
(the localized module is an `A`-module through `A → A[1/dᵢ]`). -/
theorem rankOne_localized (U : SitePresentation A R) {k : ℕ}
    (dd : Fin k → A) (hd : IsRankOneFamily U dd) (i : Fin k) :
    ∃ (V : SitePresentation (Localization.Away (dd i)) R) (hV : IsAdmissible U V
        (IsScalarTower.toAlgHom S A (Localization.Away (dd i)))),
      List.ofFn V.equation = (List.ofFn U.equation).map (algebraMap A _) ∧
      ∀ a b, letI := Module.compHom (structureModule V a b) (algebraMap A (Localization.Away (dd i)))
        ∃ e : LocalizedModule (Submonoid.powers (dd i)) (structureModule U a b) ≃ₗ[A]
            structureModule V a b,
          ∀ x, e (LocalizedModule.mk x 1) = hV.inducedMap a b x := by
  sorry

/-- Paper: Complete Lemma A.5.2.7, p. 532. For `x ∣ z`, the restriction `M_x → M_z` of localizations is
defined, since `x` acts invertibly on `M_z`. -/
theorem locRestrict_units (M : Type) [AddCommGroup M] [Module A M] {x z : A} (hxz : x ∣ z)
    (s : Submonoid.powers x) :
    IsUnit (algebraMap A (Module.End A (LocalizedModule (Submonoid.powers z) M)) s) := by
  obtain ⟨_, n, rfl⟩ := s
  obtain ⟨c, rfl⟩ := hxz
  have hu : IsUnit (algebraMap A (Module.End A (LocalizedModule (Submonoid.powers (x * c)) M))
      ((x * c) ^ n)) :=
    IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers (x * c)) M)
      (⟨(x * c) ^ n, n, rfl⟩ : Submonoid.powers (x * c))
  have hu' : IsUnit (algebraMap A (Module.End A (LocalizedModule (Submonoid.powers (x * c)) M))
      (x ^ n) * algebraMap A _ (c ^ n)) := by
    rw [← map_mul, ← mul_pow]
    exact hu
  exact ((Algebra.commute_algebraMap_left (x ^ n) _).isUnit_mul_iff.mp hu').1

/-- Paper: Complete Lemma A.5.2.7, p. 532, `eq:i46-localization-descent`. The restriction map
`M_x → M_z` for `x ∣ z` (here `z = dᵢ dⱼ`). -/
def locRestrict (M : Type) [AddCommGroup M] [Module A M] {x z : A} (hxz : x ∣ z) :
    LocalizedModule (Submonoid.powers x) M →ₗ[A] LocalizedModule (Submonoid.powers z) M :=
  IsLocalizedModule.lift (Submonoid.powers x) (LocalizedModule.mkLinearMap (Submonoid.powers x) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers z) M) (locRestrict_units M hxz)

section

variable {A : Type} [CommRing A] [Algebra S A]

private theorem sec5d_r_locRestrict_mk (M : Type) [AddCommGroup M] [Module A M] {x z : A}
    (hxz : x ∣ z) (a : M) (s : Submonoid.powers x) :
    (s : A) • locRestrict M hxz (LocalizedModule.mk a s) =
      (LocalizedModule.mk a 1 : LocalizedModule (Submonoid.powers z) M) := by
  rw [← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
  exact IsLocalizedModule.lift_apply (Submonoid.powers x)
    (LocalizedModule.mkLinearMap (Submonoid.powers x) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers z) M) (locRestrict_units M hxz) a

private theorem sec5d_r_pair (M : Type) [AddCommGroup M] [Module A M] (e d : A) (a b : M)
    (s : Submonoid.powers d) (t : Submonoid.powers e)
    (hc : locRestrict M (dvd_mul_left d e) (LocalizedModule.mk a s) -
      locRestrict M (dvd_mul_right e d) (LocalizedModule.mk b t) = 0) :
    ∃ K : ℕ, ∀ N, K ≤ N →
      ((s : A) * d ^ N) • (LocalizedModule.mk b t : LocalizedModule (Submonoid.powers e) M) =
        LocalizedModule.mk (d ^ N • a) 1 := by
  have h1 := sec5d_r_locRestrict_mk M (dvd_mul_left d e) a s
  have h2 := sec5d_r_locRestrict_mk M (dvd_mul_right e d) b t
  have h3 : (LocalizedModule.mk ((t : A) • a) 1 :
      LocalizedModule (Submonoid.powers (e * d)) M) = LocalizedModule.mk ((s : A) • b) 1 := by
    have e1 : (LocalizedModule.mk ((t : A) • a) 1 :
        LocalizedModule (Submonoid.powers (e * d)) M) = (t : A) • LocalizedModule.mk a 1 :=
      (LocalizedModule.smul'_mk _ _ _).symm
    have e2 : (LocalizedModule.mk ((s : A) • b) 1 :
        LocalizedModule (Submonoid.powers (e * d)) M) = (s : A) • LocalizedModule.mk b 1 :=
      (LocalizedModule.smul'_mk _ _ _).symm
    rw [e1, e2, ← h1, ← h2, sub_eq_zero.mp hc]
    exact smul_comm _ _ _
  obtain ⟨⟨_, K, rfl⟩, hu⟩ := LocalizedModule.mk_eq.mp h3
  simp only [one_smul, Submonoid.smul_def] at hu
  refine ⟨K, fun N hN ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  refine ⟨⟨e ^ K, K, rfl⟩, ?_⟩
  simp only [one_smul, Submonoid.smul_def]
  have l1 : e ^ K • ((s : A) * d ^ (K + r)) • b = d ^ r • ((e * d) ^ K • (s : A) • b) := by
    simp only [smul_smul]
    congr 1
    ring
  have l2 : e ^ K • (t : A) • d ^ (K + r) • a = d ^ r • ((e * d) ^ K • (t : A) • a) := by
    simp only [smul_smul]
    congr 1
    ring
  rw [l1, l2, hu]

private theorem sec5d_r_rep {T : Submonoid A} (M : Type) [AddCommGroup M] [Module A M]
    (y : LocalizedModule T M) : ∃ p : M × T, y = LocalizedModule.mk p.1 p.2 :=
  LocalizedModule.induction_on (β := fun y ↦ ∃ p : M × T, y = LocalizedModule.mk p.1 p.2)
    (fun a s ↦ ⟨(a, s), rfl⟩) y

private theorem sec5d_r_descent (M : Type) [AddCommGroup M] [Module A M] {k : ℕ}
    (dd : Fin k → A) (hd : Ideal.span (Set.range dd) = ⊤) :
    Function.Injective (fun m : M ↦
        fun i ↦ (LocalizedModule.mk m 1 : LocalizedModule (Submonoid.powers (dd i)) M)) ∧
      ∀ m : ∀ i, LocalizedModule (Submonoid.powers (dd i)) M,
        (∀ i j, locRestrict M (dvd_mul_left (dd j) (dd i)) (m j) -
            locRestrict M (dvd_mul_right (dd i) (dd j)) (m i) = 0) →
        ∃ x : M, ∀ i, m i = LocalizedModule.mk x 1 := by
  refine ⟨fun m m' hmm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [← sub_eq_zero]
    refine (Submodule.mem_bot A).mp (Submodule.mem_of_span_eq_top_of_smul_pow_mem
      (⊥ : Submodule A M) (Set.range dd) hd (m - m') ?_)
    rintro ⟨_, i, rfl⟩
    obtain ⟨⟨_, n, rfl⟩, hu⟩ := LocalizedModule.mk_eq.mp (congrFun hmm i)
    simp only [one_smul, Submonoid.smul_def] at hu
    exact ⟨n, (Submodule.mem_bot A).mpr (by rw [smul_sub, hu, sub_self])⟩
  · let I : Ideal A :=
      { carrier := {c | ∃ y : M, ∀ i, c • m i =
          LocalizedModule.mkLinearMap (Submonoid.powers (dd i)) M y}
        add_mem' := by
          rintro c c' ⟨y, hy⟩ ⟨y', hy'⟩
          exact ⟨y + y', fun i ↦ by rw [add_smul, hy i, hy' i, map_add]⟩
        zero_mem' := ⟨0, fun i ↦ by rw [zero_smul, map_zero]⟩
        smul_mem' := by
          rintro c c' ⟨y, hy⟩
          exact ⟨c • y, fun i ↦ by rw [smul_eq_mul, mul_smul, hy i, map_smul]⟩ }
    have h1 : (1 : A) ∈ I := by
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem I (Set.range dd) hd 1 ?_
      rintro ⟨_, j, rfl⟩
      obtain ⟨⟨a, s⟩, ha⟩ := sec5d_r_rep M (m j)
      choose bt hbt using fun i ↦ sec5d_r_rep M (m i)
      choose K hK using fun i ↦ sec5d_r_pair M (dd i) (dd j) a (bt i).1 s (bt i).2
        (by rw [← ha, ← hbt i]; exact hm i j)
      obtain ⟨_, p, rfl⟩ := s
      refine ⟨p + Finset.univ.sup K, dd j ^ Finset.univ.sup K • a, fun i ↦ ?_⟩
      rw [smul_eq_mul, mul_one, pow_add, hbt i]
      exact hK i _ (Finset.le_sup (Finset.mem_univ i))
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, fun i ↦ by rw [← LocalizedModule.mkLinearMap_apply, ← hy i, one_smul]⟩

end

/-- Paper: Complete Lemma A.5.2.7, p. 532, `lem:i46-rank-one`, display `eq:i46-localization-descent`. For
`M = 𝒪_{q;a,b}(A, v)` and a rank-one family, the sequence
`0 → M → ∏ᵢ M_{dᵢ} → ∏_{i,j} M_{dᵢdⱼ}`, `(mᵢ) ↦ (mⱼ − mᵢ)_{ij}` (differences after restriction to
the intersection) is exact. -/
theorem rankOne_descent (U : SitePresentation A R) {k : ℕ} (dd : Fin k → A)
    (hd : IsRankOneFamily U dd) (a b : ℕ) :
    Function.Injective (fun m : structureModule U a b ↦
        fun i ↦ (LocalizedModule.mk m 1 : LocalizedModule (Submonoid.powers (dd i)) _)) ∧
      ∀ m : ∀ i, LocalizedModule (Submonoid.powers (dd i)) (structureModule U a b),
        (∀ i j, locRestrict _ (dvd_mul_left (dd j) (dd i)) (m j) -
            locRestrict _ (dvd_mul_right (dd i) (dd j)) (m i) = 0) →
        ∃ x : structureModule U a b, ∀ i, m i = LocalizedModule.mk x 1 := by
  exact sec5d_r_descent (structureModule U a b) dd hd.2.1

/-- Paper: Complete Lemma A.5.2.7, p. 532, last sentence of the proof. Each structure sheaf at finite precision
is a sheaf for the topology generated by the rank-one families. -/
theorem rankOne_isSheaf (a b : ℕ) :
    Presheaf.IsSheaf (rankOneTopology R) (unopUnop (MarkedObj R) ⋙ structureFunctor R a b) := by
  sorry

section

private theorem sec5d_l_locRestrict_ne_zero {A : Type} [CommRing A] [Algebra S A] (M : Type)
    [AddCommGroup M] [Module A M] (m : M) (hm : m ≠ 0) {x z : A} (hxz : x ∣ z) (hz : z = 1) :
    locRestrict M hxz ≠ 0 := by
  intro h0
  have h1 : locRestrict M hxz (LocalizedModule.mkLinearMap (Submonoid.powers x) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers z) M m := by
    rw [locRestrict]
    exact IsLocalizedModule.lift_apply _ _ _ _ m
  rw [h0, LinearMap.zero_apply, LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk 1,
    LocalizedModule.mk_eq] at h1
  obtain ⟨⟨u, n, hn⟩, hu⟩ := h1
  subst hz
  have hu1 : u = 1 := hn.symm.trans (one_pow n)
  subst hu1
  apply hm
  have hu' : ((1 : Submonoid.powers (1 : A)) • (1 : Submonoid.powers (1 : A)) • m) =
      (1 : Submonoid.powers (1 : A)) • (1 : Submonoid.powers (1 : A)) • (0 : M) := hu.symm
  rw [one_smul, one_smul, one_smul, one_smul] at hu'
  exact hu'

end

/-- Paper: Complete Definition A.5.2.6 and Lemma A.5.2.7, p. 532. Joint non-vacuity: there is an object of `𝒯_S`
with a rank-one family consisting of the single line element `1` (which generates the unit ideal;
a single non-unit such as `x` in `S[x]` would not, even if its image is a unit), its presieve
generates a covering sieve of the rank-one topology, the structure module at `(1, 1)` and the value
of the inverted structure functor are nonzero, and the restriction `M_{d} → M_{d·d}` is nonzero. -/
theorem localizationWitness :
    ∃ (X : MarkedObj S) (dd : Fin 1 → X.A) (i : Fin 1),
      dd i = 1 ∧ IsRankOneFamily X.U dd ∧
      Sieve.generate (rankOnePresieve S X dd) ∈ rankOneTopology S (Opposite.op X) ∧
      Nontrivial (structureModule X.U 1 1) ∧
      Nontrivial ((invertedStructureFunctor S 1 1).obj ((precisionIsos S).Q.obj X)) ∧
      locRestrict (structureModule X.U 1 1) (dvd_mul_left (dd i) (dd i)) ≠ 0 := by
  obtain ⟨U₀, -, -⟩ := sec5d_exists_base
  let X : MarkedObj S := ⟨CommAlgCat.of S S, U₀⟩
  let dd : Fin 1 → X.A := fun _ ↦ 1
  have hne : structureOne X.U 1 1 ≠ 0 := sec5d_structureOne_ne_zero X.U le_rfl le_rfl
  have hnt : Nontrivial (structureModule X.U 1 1) := ⟨⟨_, _, hne⟩⟩
  have hrank : IsRankOneFamily X.U dd :=
    ⟨fun _ ↦ X.U.special.isLine_one,
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one,
      fun _ ↦ by rw [map_one]; exact isUnit_one⟩
  refine ⟨X, dd, 0, rfl, hrank, ?_, hnt, ?_, ?_⟩
  · exact (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ X 1 dd hrank
  · have e := Functor.congr_obj (Localization.Construction.fac (structureFunctor S 1 1)
      (structureFunctor_inverts S 1 1)) X
    have hnt' : Nontrivial ((structureFunctor S 1 1).obj X) := hnt
    rw [← e] at hnt'
    exact hnt'
  · exact sec5d_l_locRestrict_ne_zero _ _ hne _ (mul_one 1)

end RankOne

/-! ### Lemma 5.3.1: the constant coefficient at `Y ↦ 2` -/

section Constant

local notation "L₁" => Localization (scalarDenoms P[1])

/-- Paper: Complete Lemma A.5.3.1, p. 532. The second corrected power `s₂ = P₂(v)` of `v = Y − 2` in the scalar
localization `𝒮_q⁻¹ S[Y]`. -/
@[expose] def sTwo (U : SitePresentation P[1] S) : L₁ :=
  U.power 2 (MvPolynomial.X 0 - MvPolynomial.C 2)

section

/-- The three-term recurrence satisfied by a sequence with exponential series of a line element
minus two, in the form obtained from `eq:rec`. -/
private theorem oad315_rec {B : Type} [CommRing B] (η v : B) (l s t : ℕ → B)
    (h0 : l 0 = 0) (h1 : l 1 = v) (h2 : l 2 + 2 * η * l 1 = -η)
    (h3 : ∀ n, l (n + 3) + 2 * η * l (n + 2) + η ^ 2 * l (n + 1) = 0)
    (ht : ∀ n, t n = ∑ p ∈ Finset.antidiagonal n, l p.1 * s p.2) (n : ℕ) :
    t (n + 2) + 2 * η * t (n + 1) + η ^ 2 * t n = v * s (n + 1) - η * s n := by
  have hT : PowerSeries.mk t = PowerSeries.mk l * PowerSeries.mk s := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ht]
    simp only [PowerSeries.coeff_mk]
  have hq : ∀ (w : ℕ → B) (m : ℕ), PowerSeries.coeff (m + 2) (PowerSeries.mk w +
      PowerSeries.C (2 * η) * (PowerSeries.mk w * PowerSeries.X) +
      PowerSeries.C (η ^ 2) * (PowerSeries.mk w * PowerSeries.X ^ 2)) =
      w (m + 2) + 2 * η * w (m + 1) + η ^ 2 * w m := by
    intro w m
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hL : PowerSeries.mk l + PowerSeries.C (2 * η) * (PowerSeries.mk l * PowerSeries.X) +
      PowerSeries.C (η ^ 2) * (PowerSeries.mk l * PowerSeries.X ^ 2) =
      PowerSeries.C v * PowerSeries.X - PowerSeries.C η * PowerSeries.X ^ 2 := by
    ext m
    match m with
    | 0 =>
      simp [h0]
    | 1 =>
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_one_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h0, h1]
      simp
    | 2 =>
      rw [hq l 0, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X, h0]
      simp only [Nat.reduceEqDiff, ite_false, ite_true, zero_add]
      linear_combination h2
    | m + 3 =>
      rw [hq l (m + 1), map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X, ite_eq_right (by omega), ite_eq_right (by omega)]
      linear_combination h3 m
  have hS : PowerSeries.mk t + PowerSeries.C (2 * η) * (PowerSeries.mk t * PowerSeries.X) +
      PowerSeries.C (η ^ 2) * (PowerSeries.mk t * PowerSeries.X ^ 2) =
      PowerSeries.C v * (PowerSeries.mk s * PowerSeries.X) -
        PowerSeries.C η * (PowerSeries.mk s * PowerSeries.X ^ 2) := by
    rw [hT]
    linear_combination PowerSeries.mk s * hL
  have hc := congrArg (PowerSeries.coeff (n + 2)) hS
  rw [hq t n, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk] at hc
  exact hc

/-- The exterior powers of `Y − 2` for a line element `Y`. -/
private theorem oad315_lambda {A : Type} [CommRing A] (Λ : TauCeti.PreLambdaStructure A)
    (hΛ : Λ.IsSpecial) {Y v : A} (hY : Λ.IsLine Y) (hv : Y = v + 1 + 1) (n : ℕ) :
    Λ.lambda (n + 2) v + 2 * Λ.lambda (n + 1) v + Λ.lambda n v = 0 := by
  have hs : ∀ (x : A) (m : ℕ), Λ.lambda (m + 1) (x + 1) = Λ.lambda (m + 1) x + Λ.lambda m x := by
    intro x m
    rw [← Λ.coeff_totalSeries, Λ.totalSeries_add, hΛ.isLine_one.totalSeries_eq, map_one, one_mul,
      mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X, Λ.coeff_totalSeries,
      Λ.coeff_totalSeries]
  have h0 := hY.lambda_eq_zero (show 2 ≤ n + 2 by omega)
  rw [hv, hs, hs, hs] at h0
  linear_combination h0

/-- Table of the moments `p₀(vʲ sₙ)` modulo `h³`: they vanish for `n ≥ 3`, and `p₀(vʲ s₂)` is `h²`
for `j = 2` and zero otherwise. -/
private theorem oad315_table {K : Type} [CommRing K] (η : K) (hη : η ^ 3 = 0) (e : ℕ → K)
    (he : ∀ n, 0 < n → IsUnit (e n)) (he0 : e 0 = 0) (he1 : e 1 = 1) (he2 : e 2 = 2 + η)
    (M : ℕ → ℕ → K) (m0 : M 0 0 = 1) (m1 : M 0 1 = 0) (m2 : M 0 2 = η) (m3 : M 0 3 = 2 * η ^ 2)
    (m4 : M 0 4 = 3 * η ^ 2) (m5 : ∀ j, M 0 (j + 5) = 0) (hM1 : ∀ j, M 1 j = M 0 (j + 1))
    (hM : ∀ n j, e (n + 2) * M (n + 2) j = M (n + 1) (j + 1) - 2 * η * e (n + 1) * M (n + 1) j -
      η * (1 + η * e n) * M n j) :
    (∀ n, 3 ≤ n → ∀ j, M n j = 0) ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = η ^ 2 ∧
      ∀ j, M 2 (j + 3) = 0 := by
  have u2 := he 2 (by decide)
  have u3 := he 3 (by decide)
  have u4 := he 4 (by decide)
  have r2 : ∀ j, e 2 * M 2 j = M 0 (j + 2) - 2 * η * M 0 (j + 1) - η * M 0 j := by
    intro j
    have := hM 0 j
    rw [zero_add, zero_add, he1, he0, hM1, hM1] at this
    linear_combination this
  have a0 : M 2 0 = 0 := by
    refine u2.mul_right_eq_zero.mp ?_
    rw [r2, zero_add, zero_add, m0, m1, m2]; ring
  have a1 : M 2 1 = 0 := by
    refine u2.mul_right_eq_zero.mp ?_
    rw [r2, m1, m2, m3]; ring
  have a2 : M 2 2 = η ^ 2 := by
    refine u2.mul_left_cancel ?_
    rw [r2, m2, m3, m4, he2]
    linear_combination (-5 : K) * hη
  have a3 : ∀ j, M 2 (j + 3) = 0 := by
    intro j
    refine u2.mul_right_eq_zero.mp ?_
    rw [r2]
    match j with
    | 0 => rw [zero_add, m3, m4, m5 0]; linear_combination (-8 : K) * hη
    | 1 => rw [m4, m5 1, m5 0]; linear_combination (-3 : K) * hη
    | j + 2 => rw [m5 (j + 2), m5 (j + 1), m5 j]; ring
  have r3 : ∀ j, e 3 * M 3 j = M 2 (j + 1) - 2 * η * (2 + η) * M 2 j -
      η * (1 + η) * M 0 (j + 1) := by
    intro j
    have := hM 1 j
    rw [he1, hM1] at this
    rw [← he2]
    linear_combination this
  have b : ∀ j, M 3 j = 0 := by
    intro j
    refine u3.mul_right_eq_zero.mp ?_
    rw [r3]
    match j with
    | 0 => rw [zero_add, a1, a0, m1]; ring
    | 1 => rw [a2, a1, m2]; linear_combination (-1 : K) * hη
    | 2 => rw [a3 0, a2, m3]; linear_combination (-6 - 4 * η : K) * hη
    | 3 => rw [a3 1, a3 0, m4]; linear_combination (-3 - 3 * η : K) * hη
    | j + 4 => rw [a3 (j + 2), a3 (j + 1), m5 j]; ring
  have c : ∀ j, M 4 j = 0 := by
    intro j
    refine u4.mul_right_eq_zero.mp ?_
    have := hM 2 j
    rw [this, b, b, he2]
    match j with
    | 0 => rw [a0]; ring
    | 1 => rw [a1]; ring
    | 2 => rw [a2]; linear_combination (-(1 + η * (2 + η)) : K) * hη
    | j + 3 => rw [a3]; ring
  have d : ∀ n, (∀ j, M (n + 3) j = 0) ∧ ∀ j, M (n + 4) j = 0 := by
    intro n
    induction n with
    | zero => exact ⟨b, c⟩
    | succ n ih =>
      refine ⟨ih.2, fun j ↦ (he (n + 5) (by omega)).mul_right_eq_zero.mp ?_⟩
      have := hM (n + 3) j
      rw [ih.1, ih.2, ih.2] at this
      rw [this]; ring
  refine ⟨fun n hn j ↦ ?_, a0, a1, a2, a3⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (d k).1 j

end

section

variable {K : Type} [CommRing K]

/-- Substitution `q ↦ θ(q)`, `Y ↦ 2 + X` on `S[Y]`; it sends `v = Y − 2` to `X`. -/
private def oad315_psi (θ : S →+* K) : P[1] →+* Polynomial K :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp θ) (fun _ ↦ Polynomial.X + 2)

private theorem oad315_psi_C (θ : S →+* K) (s : S) :
    oad315_psi θ (algebraMap S P[1] s) = Polynomial.C (θ s) := by
  rw [MvPolynomial.algebraMap_eq]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem oad315_psi_X (θ : S →+* K) (i : Fin 1) :
    oad315_psi θ (MvPolynomial.X i) = Polynomial.X + 2 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem oad315_psi_v (θ : S →+* K) :
    oad315_psi θ (MvPolynomial.X 0 - MvPolynomial.C 2) = Polynomial.X := by
  rw [map_sub, oad315_psi_X, ← MvPolynomial.algebraMap_eq, oad315_psi_C, map_ofNat, map_ofNat]
  ring

private theorem oad315_denoms (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n)))
    (y : scalarDenoms P[1]) : ∃ s : S, (y : P[1]) = algebraMap S P[1] s ∧ IsUnit (θ s) := by
  obtain ⟨y, hy⟩ := y
  refine Submonoid.closure_induction
    (motive := fun y _ ↦ ∃ s : S, y = algebraMap S P[1] s ∧ IsUnit (θ s)) ?_ ?_ ?_ hy
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl, hθ _ n.succ_pos⟩
  · exact ⟨1, (map_one _).symm, by rw [map_one]; exact isUnit_one⟩
  · rintro _ _ _ _ ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
    exact ⟨s * t, (map_mul _ _ _).symm, by rw [map_mul]; exact hs.mul ht⟩

private theorem oad315_psi_unit (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n)))
    (y : scalarDenoms P[1]) : IsUnit (oad315_psi θ y) := by
  obtain ⟨s, hs, hu⟩ := oad315_denoms θ hθ y
  rw [hs, oad315_psi_C]
  exact hu.map Polynomial.C

/-- The extension of `oad315_psi` to the scalar localization. -/
private def oad315_chi (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n))) :
    Localization (scalarDenoms P[1]) →+* Polynomial K :=
  IsLocalization.lift (M := scalarDenoms P[1]) (oad315_psi_unit θ hθ)

private theorem oad315_chi_smul (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n))) (f : P[1])
    (y : Localization (scalarDenoms P[1])) :
    oad315_chi θ hθ (f • y) = oad315_psi θ f * oad315_chi θ hθ y := by
  rw [Algebra.smul_def, map_mul]
  exact congrArg (· * _) (IsLocalization.lift_eq _ f)

/-- The coefficient of `s₀ = 1` modulo `h³`, in terms of the coefficients of powers of `v`. -/
private def oad315_F (η : K) : Polynomial K →ₗ[K] K :=
  Polynomial.lcoeff K 0 + η • Polynomial.lcoeff K 2 + (2 * η ^ 2) • Polynomial.lcoeff K 3 +
    (3 * η ^ 2) • Polynomial.lcoeff K 4

private theorem oad315_F_apply (η : K) (p : Polynomial K) : oad315_F η p =
    p.coeff 0 + η * p.coeff 2 + 2 * η ^ 2 * p.coeff 3 + 3 * η ^ 2 * p.coeff 4 := rfl

private theorem oad315_F_C (η c : K) (p : Polynomial K) :
    oad315_F η (Polynomial.C c * p) = c * oad315_F η p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The recurrence for the corrected powers of `v = Y − 2` after `oad315_chi`. -/
private theorem oad315_sigma (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n)))
    (U : SitePresentation P[1] S) (hU : U.lambda.IsLine (MvPolynomial.X 0)) :
    let σ := fun n ↦ oad315_chi θ hθ (U.power n (MvPolynomial.X 0 - MvPolynomial.C 2))
    σ 0 = 1 ∧ σ 1 = Polynomial.X ∧ ∀ n, Polynomial.C (θ (qInt (n + 2))) * σ (n + 2) =
      Polynomial.X * σ (n + 1) -
        Polynomial.C (2 * θ h * θ (qInt (n + 1))) * σ (n + 1) -
          Polynomial.C (θ h * (1 + θ h * θ (qInt n))) * σ n := by
  intro σ
  have q0 : qInt 0 = 0 := by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_zero]
  have q1 : qInt 1 = 1 := by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
  have hspec := U.power_spec (MvPolynomial.X 0 - MvPolynomial.C 2)
  have s0 : σ 0 = 1 := by
    change oad315_chi θ hθ _ = 1
    rw [hspec.1, map_one]
  let l : ℕ → Polynomial K := fun j ↦ if j = 0 then 0 else Polynomial.C (θ h) ^ (j - 1) *
    oad315_psi θ (U.lambda.lambda j (MvPolynomial.X 0 - MvPolynomial.C 2))
  have hlam : ∀ n, l (n + 1) = Polynomial.C (θ h) ^ n *
      oad315_psi θ (U.lambda.lambda (n + 1) (MvPolynomial.X 0 - MvPolynomial.C 2)) := fun n ↦
    ite_eq_right n.succ_ne_zero
  have hrel : ∀ n, oad315_psi θ (U.lambda.lambda (n + 2) (MvPolynomial.X 0 - MvPolynomial.C 2)) +
      2 * oad315_psi θ (U.lambda.lambda (n + 1) (MvPolynomial.X 0 - MvPolynomial.C 2)) +
        oad315_psi θ (U.lambda.lambda n (MvPolynomial.X 0 - MvPolynomial.C 2)) = 0 := by
    intro n
    have hY : (MvPolynomial.X 0 : P[1]) = (MvPolynomial.X 0 - MvPolynomial.C 2) + 1 + 1 := by
      rw [map_ofNat]; ring
    have := congrArg (oad315_psi θ) (oad315_lambda U.lambda U.special hU hY n)
    rwa [map_add, map_add, map_mul, map_zero,
      show oad315_psi θ (2 : P[1]) = 2 from map_ofNat _ 2] at this
  have hl1 : l 1 = Polynomial.X := by
    rw [hlam 0, pow_zero, one_mul, zero_add, U.lambda.lambda_one, oad315_psi_v]
  have ht : ∀ n, Polynomial.C (θ (qInt n)) * σ n =
      ∑ p ∈ Finset.antidiagonal n, l p.1 * σ p.2 := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ l i * σ j),
      Finset.sum_range_succ']
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [q0, map_zero, zero_mul, Finset.range_zero, Finset.sum_empty, l, ite_true, add_zero]
    have hr := congrArg (oad315_chi θ hθ) (hspec.2 n hn)
    rw [← Algebra.smul_def, oad315_chi_smul, oad315_psi_C, map_sum, Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun j ↦ l j * σ (n - j)) 0 n 1] at *
    rw [hr, show l 0 = 0 from ite_eq_left rfl, zero_mul, add_zero]
    refine Finset.sum_congr (by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) ?_
    intro j hj
    obtain ⟨hj1, -⟩ := Finset.mem_Ico.mp hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [← Algebra.smul_def, oad315_chi_smul, map_mul, map_pow, oad315_psi_C, hlam]
    rfl
  refine ⟨s0, ?_, fun n ↦ ?_⟩
  · have := ht 1
    rw [q1, map_one, map_one, one_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons] at this
    simpa [hl1, s0, show l 0 = 0 from ite_eq_left rfl] using this
  · have key := oad315_rec (Polynomial.C (θ h)) Polynomial.X l σ
      (fun n ↦ Polynomial.C (θ (qInt n)) * σ n) (ite_eq_left rfl) hl1
      (by
        rw [hl1, hlam 1, pow_one]
        have := hrel 0
        rw [zero_add, U.lambda.lambda_one, U.lambda.lambda_zero, oad315_psi_v, map_one] at this
        linear_combination Polynomial.C (θ h) * this)
      (fun n ↦ by
        rw [hlam, hlam, hlam]
        linear_combination Polynomial.C (θ h) ^ (n + 2) * hrel (n + 1)) ht n
    simp only [map_mul, map_add, map_one, map_ofNat]
    linear_combination key

/-- Passage from the moments `p₀(vʲ σ)` to all polynomial multiples of `σ`. -/
private theorem oad315_mem (θ : S →+* K) (η : K) (T : AddSubgroup K)
    (hT : ∀ s, ∀ x ∈ T, θ s * x ∈ T) (σ : Polynomial K)
    (hσ : ∀ j, oad315_F η (Polynomial.X ^ j * σ) ∈ T) (f : P[1]) :
    ∀ j, oad315_F η (oad315_psi θ f * (Polynomial.X ^ j * σ)) ∈ T := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro j
    rw [← MvPolynomial.algebraMap_eq, oad315_psi_C, oad315_F_C]
    exact hT a _ (hσ j)
  | add p q hp hq =>
    intro j
    rw [map_add, add_mul, map_add]
    exact add_mem (hp j) (hq j)
  | mul_X p i hp =>
    intro j
    have he : oad315_psi θ (p * MvPolynomial.X i) * (Polynomial.X ^ j * σ) =
        oad315_psi θ p * (Polynomial.X ^ (j + 1) * σ) +
          (oad315_psi θ p * (Polynomial.X ^ j * σ) + oad315_psi θ p * (Polynomial.X ^ j * σ)) := by
      rw [map_mul, oad315_psi_X]; ring
    rw [he, map_add, map_add]
    exact add_mem (hp (j + 1)) (add_mem (hp j) (hp j))

/-- The functional `p₀` modulo `h³` on the structure module, its integrality and the value of
`[2]_q s₂²`. -/
private theorem oad315_functional (θ : S →+* K) (hθ : ∀ n, 0 < n → IsUnit (θ (qInt n)))
    (hη : θ h ^ 3 = 0) (T : Subring K) (hT : ∀ s, θ s ∈ T) (U : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∃ g : structureModule U a b →+ K,
      (∀ (s : S) n, g (algebraMap S P[1] s • n) = θ s * g n) ∧ (∀ n, g n ∈ T) ∧
      ∀ (c : S) (y : U.mixedSpan),
        (y : Localization (scalarDenoms P[1])) = algebraMap S P[1] c • sTwo U ^ 2 →
          θ (qInt 2) * g (structureMk U a b y) = θ c * θ h ^ 2 := by
  obtain ⟨hl, -, hlist⟩ := hU
  have hlen : U.arity = 1 := by
    have := congrArg List.length hlist
    simpa only [List.length_ofFn, List.length_singleton] using this
  have heqn : ∀ i, U.equation i = MvPolynomial.X 0 - MvPolynomial.C 2 := by
    intro i
    have hm : U.equation i ∈ List.ofFn U.equation := (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
    rw [hlist] at hm
    exact List.mem_singleton.mp hm
  let σ := fun n ↦ oad315_chi θ hθ (U.power n (MvPolynomial.X 0 - MvPolynomial.C 2))
  have s0 : σ 0 = 1 := (oad315_sigma θ hθ U (hl 0)).1
  have s1 : σ 1 = Polynomial.X := (oad315_sigma θ hθ U (hl 0)).2.1
  have hrec : ∀ n, Polynomial.C (θ (qInt (n + 2))) * σ (n + 2) = Polynomial.X * σ (n + 1) -
      Polynomial.C (2 * θ h * θ (qInt (n + 1))) * σ (n + 1) -
        Polynomial.C (θ h * (1 + θ h * θ (qInt n))) * σ n := (oad315_sigma θ hθ U (hl 0)).2.2
  have hmix : ∀ ν : Fin U.arity → ℕ, oad315_chi θ hθ (U.mixed ν) = σ (∑ i, ν i) := by
    intro ν
    let _ : Unique (Fin U.arity) :=
      ⟨⟨Fin.cast hlen.symm 0⟩, fun x ↦ Fin.ext (by
        have := x.2
        have := (Fin.cast hlen.symm 0).2
        omega)⟩
    rw [SitePresentation.mixed, Fintype.prod_unique, Fintype.sum_unique, heqn]
  have q0 : qInt 0 = 0 := by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_zero]
  have q1 : qInt 1 = 1 := by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
  have q2 : qInt 2 = 2 + h := by
    rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      Masullo.ADII.h]
    ring
  have hFX : ∀ j, oad315_F (θ h) (Polynomial.X ^ j * σ 0) =
      (if 0 = j then 1 else 0) + θ h * (if 2 = j then 1 else 0) +
        2 * θ h ^ 2 * (if 3 = j then 1 else 0) + 3 * θ h ^ 2 * (if 4 = j then 1 else 0) := by
    intro j
    rw [s0, mul_one, oad315_F_apply]
    simp only [Polynomial.coeff_X_pow]
  obtain ⟨t3, t0, t1, t2, t2'⟩ := oad315_table (θ h) hη (fun n ↦ θ (qInt n)) hθ
    (by rw [q0, map_zero]) (by rw [q1, map_one]) (by rw [q2, map_add, map_ofNat])
    (fun n j ↦ oad315_F (θ h) (Polynomial.X ^ j * σ n))
    (by rw [hFX]; simp) (by rw [hFX]; simp) (by rw [hFX]; simp) (by rw [hFX]; simp)
    (by rw [hFX]; simp) (fun j ↦ by
      rw [hFX, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring)
    (fun j ↦ by
      rw [s0, s1, mul_one, pow_succ])
    (fun n j ↦ by
      rw [← oad315_F_C, ← oad315_F_C, ← oad315_F_C, ← map_sub, ← map_sub]
      refine congrArg _ ?_
      linear_combination Polynomial.X ^ j * hrec n)
  have hmem : ∀ n j, oad315_F (θ h) (Polynomial.X ^ j * σ n) ∈ T := by
    intro n j
    have hηT := hT h
    match n with
    | 0 =>
      rw [hFX]
      have hi : ∀ i, (if i = j then 1 else 0 : K) ∈ T := fun i ↦ by
        split
        · exact one_mem T
        · exact zero_mem T
      exact add_mem (add_mem (add_mem (hi 0) (mul_mem hηT (hi 2)))
        (mul_mem (mul_mem (ofNat_mem T 2) (pow_mem hηT 2)) (hi 3)))
        (mul_mem (mul_mem (ofNat_mem T 3) (pow_mem hηT 2)) (hi 4))
    | 1 =>
      have e1 : Polynomial.X ^ j * σ 1 = Polynomial.X ^ (j + 1) * σ 0 := by
        rw [s0, s1, mul_one, pow_succ]
      rw [e1, hFX]
      have hi : ∀ i, (if i = j + 1 then 1 else 0 : K) ∈ T := fun i ↦ by
        split
        · exact one_mem T
        · exact zero_mem T
      exact add_mem (add_mem (add_mem (hi 0) (mul_mem hηT (hi 2)))
        (mul_mem (mul_mem (ofNat_mem T 2) (pow_mem hηT 2)) (hi 3)))
        (mul_mem (mul_mem (ofNat_mem T 3) (pow_mem hηT 2)) (hi 4))
    | 2 =>
      match j with
      | 0 => rw [t0]; exact zero_mem T
      | 1 => rw [t1]; exact zero_mem T
      | 2 => rw [t2]; exact pow_mem hηT 2
      | j + 3 => rw [t2']; exact zero_mem T
    | n + 3 => rw [t3 (n + 3) (by omega) j]; exact zero_mem T
  have hfT : ∀ (y : U.mixedSpan),
      oad315_F (θ h) (oad315_chi θ hθ (y : Localization (scalarDenoms P[1]))) ∈ T := by
    rintro ⟨y, hy⟩
    change oad315_F (θ h) (oad315_chi θ hθ y) ∈ T
    suffices H : ∀ f : P[1], oad315_F (θ h) (oad315_psi θ f * oad315_chi θ hθ y) ∈ T by
      have := H 1
      rwa [map_one, one_mul] at this
    rw [SitePresentation.mixedSpan] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, rfl⟩ := hy
      intro f
      have := oad315_mem θ (θ h) T.toAddSubgroup (fun s x hx ↦ T.mul_mem (hT s) hx) (σ (∑ i, ν i))
        (hmem _) f 0
      rwa [pow_zero, one_mul, ← hmix] at this
    | zero => intro f; rw [map_zero, mul_zero, map_zero]; exact zero_mem T
    | add x y _ _ hx hy =>
      intro f
      rw [map_add, mul_add, map_add]
      exact add_mem (hx f) (hy f)
    | smul c x _ hx =>
      intro f
      rw [oad315_chi_smul, ← mul_assoc, ← map_mul]
      exact hx (f * c)
  have htail : ∀ t ∈ U.tail b,
      oad315_F (θ h) (oad315_chi θ hθ (t : Localization (scalarDenoms P[1]))) = 0 := by
    intro t ht
    suffices H : ∀ f : P[1], oad315_F (θ h) (oad315_psi θ f *
        oad315_chi θ hθ (t : Localization (scalarDenoms P[1]))) = 0 by
      have := H 1
      rwa [map_one, one_mul] at this
    rw [SitePresentation.tail] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨ν, hν, rfl⟩ := ht
      intro f
      have h1 := oad315_mem θ (θ h) ⊥ (fun s x hx ↦ by
        rw [AddSubgroup.mem_bot.mp hx, mul_zero]; exact zero_mem _) (σ (∑ i, ν i))
        (fun j ↦ AddSubgroup.mem_bot.mpr (t3 _ (hb.trans hν) j)) f 0
      rw [pow_zero, one_mul, ← hmix] at h1
      exact AddSubgroup.mem_bot.mp h1
    | zero => intro f; rw [Submodule.coe_zero, map_zero, mul_zero, map_zero]
    | add x y _ _ hx hy =>
      intro f
      rw [Submodule.coe_add, map_add, mul_add, map_add, hx f, hy f, add_zero]
    | smul c x _ hx =>
      intro f
      rw [Submodule.coe_smul, oad315_chi_smul, ← mul_assoc, ← map_mul]
      exact hx (f * c)
  have hsm : ∀ (s : S) (y : Localization (scalarDenoms P[1])),
      oad315_F (θ h) (oad315_chi θ hθ (algebraMap S P[1] s • y)) =
        θ s * oad315_F (θ h) (oad315_chi θ hθ y) := by
    intro s y
    rw [oad315_chi_smul, oad315_psi_C, oad315_F_C]
  let f : U.mixedSpan →+ K := (oad315_F (θ h)).toAddMonoidHom.comp
    ((oad315_chi θ hθ).toAddMonoidHom.comp U.mixedSpan.subtype.toAddMonoidHom)
  have hf : ∀ y : U.mixedSpan,
      f y = oad315_F (θ h) (oad315_chi θ hθ (y : Localization (scalarDenoms P[1]))) := fun _ ↦ rfl
  have hker : ∀ y ∈ U.level a b, f y = 0 := by
    intro y hy
    rw [SitePresentation.level] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z₁, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₁
    obtain ⟨z₂, hz₂, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy₂
    rw [map_add, hf, hf, Submodule.coe_smul, Submodule.coe_smul, ← map_pow, hsm, hsm,
      htail z₂ hz₂, mul_zero, add_zero, map_pow, pow_eq_zero_of_le ha hη, zero_mul]
  obtain ⟨g, hg⟩ : ∃ g : structureModule U a b →+ K, ∀ y, g (structureMk U a b y) = f y :=
    ⟨QuotientAddGroup.lift (U.level a b).toAddSubgroup f hker, fun _ ↦ rfl⟩
  have hsurj : ∀ n : structureModule U a b, ∃ y, structureMk U a b y = n :=
    Submodule.Quotient.mk_surjective _
  refine ⟨g, fun s n ↦ ?_, fun n ↦ ?_, fun c y hy ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj n
    rw [← map_smul, hg, hg, hf, hf, Submodule.coe_smul, hsm]
  · obtain ⟨y, rfl⟩ := hsurj n
    rw [hg, hf]
    exact hfT y
  · have e2 : Polynomial.C (θ (qInt 2)) * (σ 2 * σ 2) = Polynomial.X ^ 2 * σ 2 -
        Polynomial.C (2 * θ h) * (Polynomial.X ^ 1 * σ 2) -
          Polynomial.C (θ h) * (Polynomial.X ^ 0 * σ 2) := by
      have h2 := hrec 0
      rw [zero_add, zero_add, s0, s1, q0, q1, map_zero, map_one, mul_zero, add_zero, mul_one,
        mul_one, mul_one] at h2
      linear_combination σ 2 * h2
    have e3 := congrArg (oad315_F (θ h)) e2
    rw [map_sub, map_sub, oad315_F_C, oad315_F_C, oad315_F_C] at e3
    rw [hg, hf, hy, hsm, sTwo, pow_two, map_mul, mul_left_comm]
    refine congrArg _ (e3.trans ?_)
    rw [t2, t1, t0]
    ring

end

section

/-- The ring `ℚ₂[h]/h³`. -/
private def oad315_K : Type :=
  PowerSeries ℚ_[2] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℚ_[2]) ^ 3}

private instance oad315_commRing : CommRing oad315_K :=
  inferInstanceAs (CommRing (PowerSeries ℚ_[2] ⧸
    Ideal.span {(PowerSeries.X : PowerSeries ℚ_[2]) ^ 3}))

private def oad315_mk : PowerSeries ℚ_[2] →+* oad315_K :=
  Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℚ_[2]) ^ 3})

private theorem oad315_mk_eq {x y : PowerSeries ℚ_[2]} :
    oad315_mk x = oad315_mk y ↔ PowerSeries.X ^ 3 ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private def oad315_theta0 : S →+* PowerSeries ℤ_[2] :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + PowerSeries.X)

private def oad315_int : PowerSeries ℤ_[2] →+* oad315_K :=
  oad315_mk.comp (PowerSeries.map PadicInt.Coe.ringHom)

private theorem oad315_theta0_h : oad315_theta0 h = PowerSeries.X := by
  rw [Masullo.ADII.h, map_sub, map_one, oad315_theta0, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]
  ring

private theorem oad315_theta0_unit (n : ℕ) (hn : 0 < n) :
    IsUnit (oad315_int.comp oad315_theta0 (qInt n)) := by
  refine IsUnit.map oad315_mk (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
  have : PowerSeries.constantCoeff (PowerSeries.map PadicInt.Coe.ringHom
      (oad315_theta0 (qInt n))) = (n : ℚ_[2]) := by
    rw [Masullo.ADII.qInt_eq_sum, map_sum, map_sum, map_sum]
    simp [oad315_theta0]
  rw [this]
  exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn.ne')

/-- `(2 + h) w = h²` has no solution in `ℤ₂[h]/h³`: the last coefficient gives `2c₂ = 1`. -/
private theorem oad315_contra (w : PowerSeries ℤ_[2])
    (hw : oad315_int ((2 + PowerSeries.X) * w) = oad315_int (PowerSeries.X ^ 2)) : False := by
  have hd := oad315_mk_eq.mp hw
  rw [← map_sub, PowerSeries.X_pow_dvd_iff] at hd
  have hd' : ∀ m < 3, PowerSeries.coeff m ((2 + PowerSeries.X) * w - PowerSeries.X ^ 2) = 0 := by
    intro m hm
    have := hd m hm
    rw [PowerSeries.coeff_map] at this
    exact Subtype.ext this
  have hm : (2 + PowerSeries.X) * w - PowerSeries.X ^ 2 =
      PowerSeries.C 2 * w + w * PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [map_ofNat]; ring
  rw [hm] at hd'
  have c0 := hd' 0 (by decide)
  have c1 := hd' 1 (by decide)
  have c2 := hd' 2 (by decide)
  rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at c0 c1 c2
  rw [PowerSeries.coeff_zero_mul_X, ite_eq_right (by decide)] at c0
  rw [PowerSeries.coeff_succ_mul_X, ite_eq_right (by decide)] at c1
  rw [PowerSeries.coeff_succ_mul_X, ite_eq_left rfl] at c2
  have two : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  have w0 : PowerSeries.coeff 0 w = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left two
    linear_combination c0
  have w1 : PowerSeries.coeff 1 w = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left two
    linear_combination c1 - w0
  have hu : IsUnit (2 : ℤ_[2]) := IsUnit.of_mul_eq_one (PowerSeries.coeff 2 w) (by
    linear_combination c2 - w1)
  exact (PadicInt.prime_p (p := 2)).not_isUnit (by exact_mod_cast hu)

/-- The obstruction after base change to `ℤ₂`. -/
private theorem oad315_twoAdic (U : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (c : scalarDenoms P[1]) (y : U.mixedSpan)
    (hy : (y : Localization (scalarDenoms P[1])) = (c : P[1]) • sTwo U ^ 2)
    (z : structureModule U a b ⊗[ℤ] ℤ_[2]) (u : scalarDenoms P[1])
    (hz : (u : P[1]) • (c : P[1]) • z =
      (u : P[1]) • (structureMk U a b y ⊗ₜ[ℤ] (1 : ℤ_[2]))) : False := by
  have hθh : oad315_int.comp oad315_theta0 h = oad315_int PowerSeries.X :=
    congrArg oad315_int oad315_theta0_h
  have hη : oad315_int.comp oad315_theta0 h ^ 3 = 0 := by
    rw [hθh, ← map_pow]
    change oad315_mk (PowerSeries.map _ _) = 0
    rw [map_pow, PowerSeries.map_X, ← map_zero oad315_mk, oad315_mk_eq, sub_zero]
  obtain ⟨g, hg1, hg2, hg3⟩ := oad315_functional (oad315_int.comp oad315_theta0)
    oad315_theta0_unit hη oad315_int.range (fun s ↦ ⟨_, rfl⟩) U hU ha hb
  let G : structureModule U a b ⊗[ℤ] ℤ_[2] →ₗ[ℤ] oad315_K :=
    TensorProduct.lift (LinearMap.mk₂ ℤ
      (fun n (r : ℤ_[2]) ↦ g n * oad315_int (PowerSeries.C r))
      (fun m n r ↦ by rw [map_add, add_mul])
      (fun k m r ↦ by rw [map_zsmul, smul_mul_assoc])
      (fun m r s ↦ by rw [map_add, map_add, mul_add])
      (fun k m r ↦ by rw [map_zsmul, map_zsmul, mul_smul_comm]))
  have hG : ∀ n (r : ℤ_[2]), G (n ⊗ₜ r) = g n * oad315_int (PowerSeries.C r) := fun n r ↦
    TensorProduct.lift.tmul _ _
  have hGs : ∀ (s : S) t, G (algebraMap S P[1] s • t) =
      oad315_int.comp oad315_theta0 s * G t := by
    intro s t
    induction t using TensorProduct.inductionOn with
    | tmul n r => rw [TensorProduct.smul_tmul', hG, hG, hg1, mul_assoc]
    | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', mul_add]
  have hGT : ∀ t, G t ∈ oad315_int.range := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul n r => rw [hG]; exact mul_mem (hg2 n) ⟨_, rfl⟩
    | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'
  obtain ⟨cs, hc, hcu⟩ := oad315_denoms _ oad315_theta0_unit c
  obtain ⟨us, hu, huu⟩ := oad315_denoms _ oad315_theta0_unit u
  rw [hc] at hy hz
  rw [hu] at hz
  have h1 := congrArg G hz
  rw [hGs, hGs, hGs, hG, map_one, map_one, mul_one] at h1
  have h2 := huu.mul_left_cancel h1
  have h3 := hg3 cs y hy
  rw [← h2, mul_left_comm] at h3
  have h4 := hcu.mul_left_cancel h3
  obtain ⟨w, hw⟩ := hGT z
  refine oad315_contra w ?_
  have q2 : oad315_theta0 (qInt 2) = 2 + PowerSeries.X := by
    rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      ← oad315_theta0_h, Masullo.ADII.h, map_add, map_sub, map_one]
    ring
  rw [map_mul, hw, ← q2, map_pow, ← hθh]
  exact h4

end

/-- Paper: Complete Lemma A.5.3.1, p. 532, `lem:i46-constant-coefficient`, ADI TeX lines 3992–4018. Let
`A = S[Y]` be toric, augmented by `Y ↦ 2`, with chosen generator `v = Y − 2`, and
`N = 𝒪_{q;a,b}(A, (v))` with `a, b ≥ 3`. The image of `s₂² · 1` after scalar localization (the
element `y/c` of `𝒮_q⁻¹N`, where `y ∈ D_{(v)}` represents `c s₂²` for some `c ∈ 𝒮_q`) has no preimage
in `N`: it is not of the form `z/1`. -/
theorem constantCoefficient (U : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (c : scalarDenoms P[1]) (y : U.mixedSpan) (hy : (y : L₁) = (c : P[1]) • sTwo U ^ 2) :
    ¬ ∃ z : structureModule U a b,
      (LocalizedModule.mk z 1 : LocalizedModule (scalarDenoms P[1]) _) =
        LocalizedModule.mk (structureMk U a b y) c := by
  rintro ⟨z, hz⟩
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hz
  refine oad315_twoAdic U hU ha hb c y hy (z ⊗ₜ 1) u ?_
  rw [one_smul] at hu
  exact congrArg (fun n ↦ n ⊗ₜ[ℤ] (1 : ℤ_[2])) hu

/-- Paper: Complete §A.5.3, ADI TeX lines 4040 ("The same obstruction survives over `ℤ₂`"). After base change
to the `2`-adic integers the image of `s₂² · 1` still has no preimage: there is no
`z ∈ N ⊗_ℤ ℤ₂` and `u ∈ 𝒮_q` with `u c z = u (y ⊗ 1)` (reducing modulo `h³` would give `2c₂ = 1` in
`ℤ₂`). -/
theorem constantCoefficient_twoAdic (U : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (c : scalarDenoms P[1]) (y : U.mixedSpan) (hy : (y : L₁) = (c : P[1]) • sTwo U ^ 2) :
    ¬ ∃ (z : structureModule U a b ⊗[ℤ] ℤ_[2]) (u : scalarDenoms P[1]),
      (u : P[1]) • (c : P[1]) • z = (u : P[1]) • (structureMk U a b y ⊗ₜ[ℤ] (1 : ℤ_[2])) := by
  rintro ⟨z, u, hz⟩
  exact oad315_twoAdic U hU ha hb c y hy z u hz

/-- Paper: Complete Lemma A.5.3.1, p. 532. Joint non-vacuity: the toric presentation `(S[Y] ↠ S, Y ↦ 2, (Y − 2))`
exists, `c s₂²` lies in `D_{(v)}` for some `c ∈ 𝒮_q` (so the image of `s₂² · 1` in `𝒮_q⁻¹N` is
defined), and that image is nonzero at `(a, b) = (3, 3)`. -/
theorem constantCoefficient_witness :
    ∃ U : SitePresentation P[1] S, IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2] ∧
      ∃ (c : scalarDenoms P[1]) (y : U.mixedSpan), (y : L₁) = (c : P[1]) • sTwo U ^ 2 ∧
        (LocalizedModule.mk (structureMk U 3 3 y) c :
          LocalizedModule (scalarDenoms P[1]) (structureModule U 3 3)) ≠ 0 := by
  have hv0 : (MvPolynomial.X 0 - MvPolynomial.C 2 : P[1]) ≠ 0 := sec5d_w_X0_ne 0
  have hvX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C (2 : S) ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[1])} := fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact Ideal.subset_span rfl
  let U := sec5d_w_line 2 _ hv0 (sec5d_w_aeval_v 0) hvX
  have hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2] :=
    ⟨sec5d_w_amb_X 1, rfl, sec5d_w_line_list 2 _ hv0 (sec5d_w_aeval_v 0) hvX⟩
  obtain ⟨⟨p, c⟩, hpc⟩ := IsLocalization.surj (scalarDenoms P[1]) (sTwo U ^ 2)
  dsimp only at hpc
  have hy : ((p • U.generator (fun _ ↦ 0) : U.mixedSpan) : L₁) = (c : P[1]) • sTwo U ^ 2 := by
    rw [Submodule.coe_smul]
    change p • U.mixed (fun _ ↦ 0) = _
    rw [sec5d_w_mixed_zero, Algebra.smul_def, Algebra.smul_def, mul_one, ← hpc, mul_comm]
  refine ⟨U, hU, c, p • U.generator (fun _ ↦ 0), hy, fun h0 ↦ ?_⟩
  exact constantCoefficient U hU (le_refl 3) (le_refl 3) c _ hy
    ⟨0, by rw [h0]; exact LocalizedModule.zero_mk 1⟩

end Constant

/-! ### Proposition 5.3.2: obstructions to substitution on the coefficients -/

section Obstruction

section Sec5dSign

local notation "L₁" => Localization (scalarDenoms P[1])

/-- A presentation with chosen equations of `S` by `P[1]` is a presentation of §2.3. -/
private theorem sec5d_n_exists_pres (U : SitePresentation P[1] S) :
    ∃ V : Presentation P[1] S, V.lambda = U.lambda ∧ V.ε = U.ε ∧
      ∀ (n : ℕ) (x : P[1]), x ∈ RingHom.ker U.ε.toRingHom →
        U.power n x = V.power n (algebraMap P[1] L₁ x) := by
  obtain ⟨V₀, -, -, -⟩ := Presentation.empty_witness
  let V : Presentation P[1] S :=
    { toAmbient := U.toAmbient
      finiteType := inferInstance
      smooth := V₀.smooth
      ε := U.ε
      onto := U.onto
      arity := U.arity
      equation := U.equation
      generates := U.generates }
  exact ⟨V, rfl, rfl, fun n x hx ↦ Presentation.toSite_power V U.regular x hx n⟩

private theorem sec5d_n_isLine_q (U : SitePresentation P[1] S) :
    U.lambda.IsLine (MvPolynomial.C Polynomial.X) := by
  obtain ⟨V, hV, -, -⟩ := sec5d_n_exists_pres U
  have hq := V.isLine_q
  rw [hV, MvPolynomial.algebraMap_eq] at hq
  exact hq

/-- Two toric structures on `P[1]` have the same exterior powers. -/
private theorem sec5d_n_lambda_eq (U U' : SitePresentation P[1] S)
    (hU : ∀ j, U.lambda.IsLine (MvPolynomial.X j)) (hU' : ∀ j, U'.lambda.IsLine (MvPolynomial.X j))
    (k : ℕ) (x : P[1]) : U.lambda.lambda k x = U'.lambda.lambda k x :=
  sec5d_w_lambda_hom U.lambda U.special U'.lambda U'.special (RingHom.id P[1]) _
    (sec5d_w_closure_mv 1)
    (fun g hg ↦ by
      rcases hg with rfl | ⟨j, rfl⟩
      · exact sec5d_n_isLine_q U
      · exact hU j)
    (fun g hg ↦ by
      rcases hg with rfl | ⟨j, rfl⟩
      · exact sec5d_n_isLine_q U'
      · exact hU' j) k x

private theorem sec5d_n_power_congr (U U' : SitePresentation P[1] S)
    (hl : ∀ k x, U.lambda.lambda k x = U'.lambda.lambda k x) (n : ℕ) (x : P[1]) :
    U.power n x = U'.power n x := by
  have hspec := U.power_spec x
  simp only [hl] at hspec
  exact congrFun ((sitePower U' x).unique (y₁ := fun n ↦ U.power n x)
    (y₂ := fun n ↦ U'.power n x) hspec (U'.power_spec x)) n

private theorem sec5d_n_power_zero_arg (U : SitePresentation P[1] S) {k : ℕ} (hk : 0 < k) :
    U.power k 0 = 0 := by
  have hrec := (U.power_spec 0).2 k hk
  have hz : ∑ j ∈ Finset.Icc 1 k, algebraMap P[1] L₁
      ((algebraMap S P[1] h) ^ (j - 1) * U.lambda.lambda j 0) * U.power (k - j) 0 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [U.lambda.lambda_apply_zero_of_ne_zero
        (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero, map_zero, zero_mul]
  rw [hz] at hrec
  have hu : IsUnit (algebraMap P[1] L₁ (algebraMap S P[1] (qInt k))) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact IsLocalization.map_units (M := scalarDenoms P[1]) _
      ⟨_, Submonoid.subset_closure ⟨m, rfl⟩⟩
  exact hu.mul_right_eq_zero.mp hrec

private theorem sec5d_n_power_add (U : SitePresentation P[1] S) (x y : P[1])
    (hx : x ∈ RingHom.ker U.ε.toRingHom) (hy : y ∈ RingHom.ker U.ε.toRingHom) (k : ℕ) :
    U.power k (x + y) = ∑ i ∈ Finset.range (k + 1), U.power i x * U.power (k - i) y := by
  obtain ⟨V, -, hε, hV⟩ := sec5d_n_exists_pres U
  have hadd := V.power_add x y (by rw [hε]; exact hx) (by rw [hε]; exact hy) k
  rw [hV k _ (add_mem hx hy), hadd]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hV i x hx, hV (k - i) y hy]

private theorem sec5d_n_power_one (U : SitePresentation P[1] S) (x : P[1])
    (hx : x ∈ RingHom.ker U.ε.toRingHom) : U.power 1 x = algebraMap P[1] L₁ x := by
  obtain ⟨V, -, -, hV⟩ := sec5d_n_exists_pres U
  rw [hV 1 x hx, V.power_one]

/-- The fourth coefficient of the inverse of a series with constant term one. -/
private theorem sec5d_n_inverse {B : Type} [CommRing B] (s t : ℕ → B) (hs : s 0 = 1)
    (ht : t 0 = 1)
    (hst : ∀ k, 0 < k → k ≤ 4 → ∑ i ∈ Finset.range (k + 1), s i * t (k - i) = 0) :
    t 4 = s 1 ^ 4 - 3 * s 1 ^ 2 * s 2 + 2 * s 1 * s 3 + s 2 ^ 2 - s 4 := by
  have E1 := hst 1 (by norm_num) (by norm_num)
  have E2 := hst 2 (by norm_num) (by norm_num)
  have E3 := hst 3 (by norm_num) (by norm_num)
  have E4 := hst 4 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, hs, ht, one_mul, mul_one] at E1 E2 E3 E4
  linear_combination E4 - s 1 * E3 - (s 2 - s 1 ^ 2) * E2 -
    (s 3 - 2 * s 1 * s 2 + s 1 ^ 3) * E1

private theorem sec5d_n_gen_coe (U : SitePresentation P[1] S) {x : P[1]}
    (hl : List.ofFn U.equation = [x]) (n : ℕ) :
    ((U.generator fun _ ↦ n : U.mixedSpan) : L₁) = U.power n x := by
  have hlen : U.arity = 1 := by
    have := congrArg List.length hl
    simpa only [List.length_ofFn, List.length_singleton] using this
  have heqn : ∀ i, U.equation i = x := fun i ↦ by
    have hm : U.equation i ∈ List.ofFn U.equation := (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
    rw [hl] at hm
    exact List.mem_singleton.mp hm
  change U.mixed (fun _ ↦ n) = U.power n x
  simp only [SitePresentation.mixed, heqn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hlen, pow_one]

/-- Paper: Complete Proposition A.5.3.2, p. 533, proof. A linear map from the structure module for the list
`(-v)` to the one for `(v)` taking `1` to `1` produces a preimage of `s₂² · 1` after scalar
localization, through `P₄(-v) = v⁴ − 3v²s₂ + 2vs₃ + s₂² − s₄`. -/
private theorem sec5d_n_core (U U' : SitePresentation P[1] S) (v : P[1])
    (hl : ∀ j, U.lambda.IsLine (MvPolynomial.X j))
    (hl' : ∀ j, U'.lambda.IsLine (MvPolynomial.X j))
    (hv : v ∈ RingHom.ker U'.ε.toRingHom)
    (hlist : List.ofFn U.equation = [-v]) (hlist' : List.ofFn U'.equation = [v]) {a b : ℕ}
    (F : structureModule U a b →ₛₗ[RingHom.id P[1]] structureModule U' a b)
    (hF : F (structureOne U a b) = structureOne U' a b) :
    ∃ (c : scalarDenoms P[1]) (y : U'.mixedSpan) (z : structureModule U' a b),
      (y : L₁) = (c : P[1]) • U'.power 2 v ^ 2 ∧ (c : P[1]) • z = structureMk U' a b y := by
  have hnv : -v ∈ RingHom.ker U'.ε.toRingHom := neg_mem hv
  have ht : ∀ n, U.power n (-v) = U'.power n (-v) :=
    fun n ↦ sec5d_n_power_congr U U' (sec5d_n_lambda_eq U U' hl hl') n _
  have h4 : U'.power 4 (-v) = algebraMap P[1] L₁ v ^ 4 -
      3 * algebraMap P[1] L₁ v ^ 2 * U'.power 2 v + 2 * algebraMap P[1] L₁ v * U'.power 3 v +
        U'.power 2 v ^ 2 - U'.power 4 v := by
    have h := sec5d_n_inverse (fun n ↦ U'.power n v) (fun n ↦ U'.power n (-v))
      (U'.power_spec v).1 (U'.power_spec (-v)).1 (fun k hk _ ↦ by
        rw [← sec5d_n_power_add U' v (-v) hv hnv k, add_neg_cancel,
          sec5d_n_power_zero_arg U' hk])
    simpa only [sec5d_n_power_one U' v hv] using h
  obtain ⟨⟨p, c⟩, hpc⟩ := IsLocalization.surj (scalarDenoms P[1]) (U.power 4 (-v))
  dsimp only at hpc
  obtain ⟨w, hw⟩ : ∃ w : U'.mixedSpan, (w : L₁) = algebraMap P[1] L₁ v ^ 4 -
      3 * algebraMap P[1] L₁ v ^ 2 * U'.power 2 v + 2 * algebraMap P[1] L₁ v * U'.power 3 v -
        U'.power 4 v :=
    ⟨v ^ 4 • U'.generator (fun _ ↦ 0) - (3 * v ^ 2) • U'.generator (fun _ ↦ 2) +
      (2 * v) • U'.generator (fun _ ↦ 3) - U'.generator (fun _ ↦ 4), by
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
        sec5d_n_gen_coe U' hlist', Algebra.smul_def, map_mul, map_pow, map_ofNat,
        (U'.power_spec v).1, mul_one]⟩
  have hgen : (c : P[1]) • U.generator (fun _ ↦ 4) = p • U.generator (fun _ ↦ 0) := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, sec5d_n_gen_coe U hlist, (U.power_spec (-v)).1,
      Algebra.smul_def, mul_one]
    rw [← hpc, mul_comm]
  have h1 : (c : P[1]) • F (structureMk U a b (U.generator fun _ ↦ 4)) =
      p • structureMk U' a b (U'.generator fun _ ↦ 0) := by
    calc (c : P[1]) • F (structureMk U a b (U.generator fun _ ↦ 4))
        = F (structureMk U a b ((c : P[1]) • U.generator fun _ ↦ 4)) := by
          rw [map_smul, map_smul]
      _ = F (structureMk U a b (p • U.generator fun _ ↦ 0)) := by rw [hgen]
      _ = p • F (structureOne U a b) := by rw [map_smul, map_smul]; rfl
      _ = p • structureMk U' a b (U'.generator fun _ ↦ 0) := by rw [hF]; rfl
  refine ⟨c, p • U'.generator (fun _ ↦ 0) - (c : P[1]) • w,
    F (structureMk U a b (U.generator fun _ ↦ 4)) - structureMk U' a b w, ?_, ?_⟩
  · simp only [Submodule.coe_sub, Submodule.coe_smul, sec5d_n_gen_coe U' hlist',
      (U'.power_spec v).1, hw, Algebra.smul_def, mul_one]
    rw [← hpc, ht 4, h4]
    ring
  · rw [smul_sub, h1, map_sub, map_smul, map_smul]

end Sec5dSign

/-- Paper: Complete Proposition A.5.3.2, p. 533, `prop:sitecoefficientobstruction`, first assertion. For
`R = S = ℤ[q]` and `A = S[Y]` toric augmented by `Y ↦ 2`, the identity of `A` from the source list
`(−v)` to the target list `(v)`, `v = Y − 2`, induces no restriction of `𝒪_{q;a,b}` by substitution
at any precision with `a, b ≥ 3` (in particular `(3, 3)` and `(5, 5)`): there is no `A`-linear map
`𝒪_{q;a,b}(A, (−v)) → 𝒪_{q;a,b}(A, (v))` taking `1` to `1` (it would have to evaluate
`P₄(−v) = v⁴ − 3v²s₂ + 2vs₃ + s₂² − s₄`). -/
theorem signObstruction (U U' : SitePresentation P[1] S)
    (hU : IsAtTwo U [-(MvPolynomial.X 0 - MvPolynomial.C 2)])
    (hU' : IsAtTwo U' [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ¬ ∃ F : structureModule U a b →ₛₗ[RingHom.id P[1]] structureModule U' a b,
      F (structureOne U a b) = structureOne U' a b := by
  rintro ⟨F, hF⟩
  have hv : (MvPolynomial.X 0 - MvPolynomial.C 2 : P[1]) ∈ RingHom.ker U'.ε.toRingHom := by
    rw [RingHom.mem_ker]
    change U'.ε (MvPolynomial.X 0 - MvPolynomial.C 2) = 0
    rw [hU'.2.1, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self_apply, sub_self]
  obtain ⟨c, y, z, hy, hz⟩ := sec5d_n_core U U' _ hU.1 hU'.1 hv hU.2.2 hU'.2.2 F hF
  refine constantCoefficient U' hU' ha hb c y hy ⟨z, LocalizedModule.mk_eq.mpr ⟨1, ?_⟩⟩
  simp only [one_smul]
  exact hz

section

private theorem sec5d_f_isLine_q {n : ℕ} (U : SitePresentation P[n] S) :
    U.lambda.IsLine (MvPolynomial.C Polynomial.X) := by
  let V : Presentation P[n] S :=
    { toAmbient := U.toAmbient
      finiteType := inferInstance
      smooth := inferInstance
      ε := U.ε
      onto := U.onto
      arity := U.arity
      equation := U.equation
      generates := U.generates }
  exact V.isLine_q

private theorem sec5d_f_qInt_one : qInt 1 = 1 := by
  rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]

private theorem sec5d_f_power_one {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (W : SitePresentation A R) (x : A) :
    W.power 1 x = algebraMap A (Localization (scalarDenoms A)) x := by
  have h1 := (W.power_spec x).2 1 Nat.one_pos
  rw [sec5d_f_qInt_one, map_one, map_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, one_mul, W.lambda.lambda_one, (W.power_spec x).1, mul_one] at h1
  exact h1

private theorem sec5d_f_power_two {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (W : SitePresentation A R) (x : A) :
    algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt 2)) * W.power 2 x =
      algebraMap A (Localization (scalarDenoms A))
        (x ^ 2 + algebraMap S A h * W.lambda.lambda 2 x) := by
  have h2 := (W.power_spec x).2 2 (by decide)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_pair (by decide)] at h2
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_one_sub_one, pow_one,
    W.lambda.lambda_one, (W.power_spec x).1, sec5d_f_power_one, mul_one] at h2
  rw [h2, map_add, map_pow, pow_two]

private theorem sec5d_f_mixed_const {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (W : SitePresentation A R) (k : ℕ) :
    W.mixed (fun _ ↦ k) = ((List.ofFn W.equation).map (W.power k)).prod := by
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private theorem sec5d_f_core {A A' R R' : Type} [CommRing A] [Algebra S A] [CommRing A']
    [Algebra S A'] [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (U : SitePresentation A R) (U' : SitePresentation A' R') (ρ : A →ₐ[S] A')
    (hlam : ∀ x, ρ (U.lambda.lambda 2 x) = U'.lambda.lambda 2 (ρ x))
    (v₀ v₁ : A) (v : A') (hl : List.ofFn U.equation = [v₀, v₁]) (h0 : ρ v₀ = v) (h1 : ρ v₁ = v)
    {a b : ℕ} (F : structureModule U a b →ₛₗ[ρ.toRingHom] structureModule U' a b)
    (hF : F (structureOne U a b) = structureOne U' a b) :
    ∃ (c : scalarDenoms A') (y : U'.mixedSpan) (z : structureModule U' a b),
      (y : Localization (scalarDenoms A')) = (c : A') • (U'.power 2 v) ^ 2 ∧
        (c : A') • z = structureMk U' a b y := by
  have hp : ∀ w : A, ρ w = v → ρ (w ^ 2 + algebraMap S A h * U.lambda.lambda 2 w) =
      v ^ 2 + algebraMap S A' h * U'.lambda.lambda 2 v := by
    intro w hw
    rw [map_add, map_pow, map_mul, ρ.commutes, hlam, hw]
  have hmem : (algebraMap S A' (qInt 2)) ^ 2 ∈ scalarDenoms A' :=
    pow_mem (show algebraMap S A' (qInt 2) ∈ scalarDenoms A' from
      Submonoid.subset_closure ⟨1, rfl⟩) 2
  have key : (algebraMap S A (qInt 2) ^ 2) • U.generator (fun _ ↦ 2) =
      ((v₀ ^ 2 + algebraMap S A h * U.lambda.lambda 2 v₀) *
        (v₁ ^ 2 + algebraMap S A h * U.lambda.lambda 2 v₁)) • U.generator (fun _ ↦ 0) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, Submodule.coe_smul]
    change _ • U.mixed (fun _ ↦ 2) = _ • U.mixed (fun _ ↦ 0)
    rw [sec5d_f_mixed_const, hl, sec5d_w_mixed_zero, Algebra.smul_def, Algebra.smul_def,
      List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
      map_mul, ← sec5d_f_power_two U v₀, ← sec5d_f_power_two U v₁, map_pow]
    ring
  refine ⟨⟨_, hmem⟩, (v ^ 2 + algebraMap S A' h * U'.lambda.lambda 2 v) ^ 2 •
    U'.generator (fun _ ↦ 0), F (structureMk U a b (U.generator fun _ ↦ 2)), ?_, ?_⟩
  · rw [Submodule.coe_smul]
    change _ • U'.mixed (fun _ ↦ 0) = _
    rw [sec5d_w_mixed_zero, Algebra.smul_def, Algebra.smul_def, mul_one, map_pow,
      ← sec5d_f_power_two U' v, map_pow]
    ring
  · have hq : ρ.toRingHom (algebraMap S A (qInt 2) ^ 2) = algebraMap S A' (qInt 2) ^ 2 := by
      rw [map_pow]
      exact congrArg (· ^ 2) (ρ.commutes _)
    have e1 := F.map_smulₛₗ (algebraMap S A (qInt 2) ^ 2)
      (structureMk U a b (U.generator fun _ ↦ 2))
    rw [hq, ← map_smul, key, map_smul, F.map_smulₛₗ] at e1
    change _ • F (structureOne U a b) = _ at e1
    rw [hF] at e1
    have hr : ρ.toRingHom ((v₀ ^ 2 + algebraMap S A h * U.lambda.lambda 2 v₀) *
        (v₁ ^ 2 + algebraMap S A h * U.lambda.lambda 2 v₁)) =
        (v ^ 2 + algebraMap S A' h * U'.lambda.lambda 2 v) ^ 2 := by
      rw [map_mul]
      exact (congrArg₂ (· * ·) (hp v₀ h0) (hp v₁ h1)).trans (pow_two _).symm
    rw [hr] at e1
    rw [map_smul]
    exact e1.symm

end

/-- Paper: Complete Proposition A.5.3.2, p. 533, second assertion. For `S[Y₀, Y₁]` augmented to `S` by
`Y₀, Y₁ ↦ 2` with list `(Y₀ − 2, Y₁ − 2)`, the fold `Y₀, Y₁ ↦ Y` to `(S[Y] ↠ S, Y ↦ 2, (Y − 2))`
(a `Λ`-map commuting with the augmentations) induces no restriction of `𝒪_{q;a,b}` by
substitution for `a, b ≥ 3`: there is no fold-semilinear map taking `1` to `1` (it would take
`P₂(Y₀ − 2) P₂(Y₁ − 2)` to `s₂² · 1`). -/
theorem foldObstruction (U : SitePresentation P[2] S) (U' : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.C 2])
    (hU' : IsAtTwo U' [MvPolynomial.X 0 - MvPolynomial.C 2]) {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ¬ ∃ F : structureModule U a b →ₛₗ[(MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 :
        P[2] →ₐ[S] P[1]).toRingHom] structureModule U' a b,
      F (structureOne U a b) = structureOne U' a b := by
  rintro ⟨F, hF⟩
  have hlam : ∀ x, (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1])
      (U.lambda.lambda 2 x) = U'.lambda.lambda 2
        ((MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) x) := by
    intro x
    refine sec5d_w_lambda_hom U.lambda U.special U'.lambda U'.special
      (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom _
      (sec5d_w_closure_mv 2) (fun g hg ↦ ?_) (fun g hg ↦ ?_) 2 x
    · rcases hg with rfl | ⟨i, rfl⟩
      · exact sec5d_f_isLine_q U
      · exact hU.1 i
    · rcases hg with rfl | ⟨i, rfl⟩
      · have he : (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom
            (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
          MvPolynomial.aeval_C _ _
        rw [he]
        exact sec5d_f_isLine_q U'
      · have he : (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom
            (MvPolynomial.X i) = MvPolynomial.X 0 :=
          MvPolynomial.aeval_X _ _
        rw [he]
        exact hU'.1 0
  have hv : ∀ i : Fin 2, (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1])
      (MvPolynomial.X i - MvPolynomial.C 2) = MvPolynomial.X 0 - MvPolynomial.C 2 := by
    intro i
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rfl
  obtain ⟨c, y, z, hy, hz⟩ := sec5d_f_core U U'
    (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) hlam _ _ _ hU.2.2
    (hv 0) (hv 1) F hF
  refine constantCoefficient U' hU' ha hb c y hy ⟨z, ?_⟩
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  rw [one_smul, one_smul, one_smul]
  exact hz

/-- Paper: Complete Proposition A.5.3.2, p. 533. Joint non-vacuity and sharpness: all three presentations of
the proposition exist; the fold is a `Λ`-map commuting with the augmentations but is not
admissible (consistently with Lemma 5.2.3); the target modules are nonzero at `(3, 3)` and
`(5, 5)`; and with equal source and target lists the identity is a map taking `1` to `1` (so the
obstruction is caused by the change of list). -/
theorem siteObstruction_witness :
    ∃ (Um Up : SitePresentation P[1] S) (U₂ : SitePresentation P[2] S),
      IsAtTwo Um [-(MvPolynomial.X 0 - MvPolynomial.C 2)] ∧
      IsAtTwo Up [MvPolynomial.X 0 - MvPolynomial.C 2] ∧
      IsAtTwo U₂ [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.C 2] ∧
      (∀ n x, (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1])
          (U₂.lambda.lambda n x) =
        Up.lambda.lambda n ((MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) x)) ∧
      Up.ε.comp (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) = U₂.ε ∧
      ¬ IsAdmissible U₂ Up (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0) ∧
      structureOne Up 3 3 ≠ 0 ∧ structureOne Up 5 5 ≠ 0 ∧
      ∃ F : structureModule Up 3 3 →ₛₗ[RingHom.id P[1]] structureModule Up 3 3,
        F (structureOne Up 3 3) = structureOne Up 3 3 := by
  -- the line presentations
  have hv0 : (MvPolynomial.X 0 - MvPolynomial.C 2 : P[1]) ≠ 0 := sec5d_w_X0_ne 0
  have hvX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C (2 : S) ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[1])} := fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact Ideal.subset_span rfl
  have hmr : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (2 : S)) : P[1] →ₐ[S] S)
      (-(MvPolynomial.X 0 - MvPolynomial.C 2)) = 0 := by
    rw [map_neg, sec5d_w_aeval_v, neg_zero]
  have hmX : ∀ i : Fin 1, MvPolynomial.X i - MvPolynomial.C (2 : S) ∈
      Ideal.span {(-(MvPolynomial.X 0 - MvPolynomial.C 2) : P[1])} := fun i ↦ by
    rw [Subsingleton.elim i 0, Ideal.span_singleton_neg]
    exact Ideal.subset_span rfl
  -- the plane presentation
  have h2 : sec5d_w_phi (MvPolynomial.X 1 - MvPolynomial.C 2) ≠ 0 := by
    rw [map_sub, sec5d_w_phi_X1, sec5d_w_phi_C]
    exact sec5d_w_X1_ne
  have hX : MvPolynomial.X 1 - MvPolynomial.C 2 ∈
      Ideal.span {(MvPolynomial.X 0 - MvPolynomial.C 2 : P[2]),
        MvPolynomial.X 1 - MvPolynomial.C 2} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let Um := sec5d_w_line 2 _ (neg_ne_zero.mpr hv0) hmr hmX
  let Up := sec5d_w_line 2 _ hv0 (sec5d_w_aeval_v 0) hvX
  let U₂ := sec5d_w_plane _ h2 (sec5d_w_aeval_v 1) hX
  have hUp : IsAtTwo Up [MvPolynomial.X 0 - MvPolynomial.C 2] :=
    ⟨sec5d_w_amb_X 1, rfl, sec5d_w_line_list 2 _ hv0 (sec5d_w_aeval_v 0) hvX⟩
  have hU₂ : IsAtTwo U₂ [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.C 2] :=
    sec5d_w_plane_atTwo _ h2 (sec5d_w_aeval_v 1) hX
  refine ⟨Um, Up, U₂, ⟨sec5d_w_amb_X 1, rfl, sec5d_w_line_list 2 _ (neg_ne_zero.mpr hv0) hmr hmX⟩,
    hUp, hU₂, fun k x ↦ ?_, ?_, fun hρ ↦ ?_, sec5d_structureOne_ne_zero Up (by decide) (by decide),
    sec5d_structureOne_ne_zero Up (by decide) (by decide), LinearMap.id, rfl⟩
  · refine sec5d_w_lambda_hom (sec5d_w_amb 2).lambda (sec5d_w_amb 2).special (sec5d_w_amb 1).lambda
      (sec5d_w_amb 1).special
      (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom _
      (sec5d_w_closure_mv 2) (fun g hg ↦ ?_) (fun g hg ↦ ?_) k x
    · rcases hg with rfl | ⟨i, rfl⟩
      · exact sec5d_w_amb_q 2
      · exact sec5d_w_amb_X 2 i
    · rcases hg with rfl | ⟨i, rfl⟩
      · have he : (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom
            (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
          MvPolynomial.aeval_C _ _
        rw [he]
        exact sec5d_w_amb_q 1
      · have he : (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]).toRingHom
            (MvPolynomial.X i) = MvPolynomial.X 0 :=
          MvPolynomial.aeval_X _ _
        rw [he]
        exact sec5d_w_amb_X 1 0
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    change (MvPolynomial.aeval (fun _ : Fin 1 ↦ (2 : S)) : P[1] →ₐ[S] S)
      ((MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) (MvPolynomial.X i)) =
      (MvPolynomial.aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  · have hρ' : IsAdmissibleOver U₂ Up (AlgHom.id S S)
        (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 : P[2] →ₐ[S] P[1]) := hρ
    refine foldObstruction U₂ Up hU₂ hUp (le_refl 3) (le_refl 3) ⟨hρ'.inducedMap 3 3, ?_⟩
    rw [structureOne, structureOne, hρ'.inducedMap_mk]
    refine congrArg (structureMk Up 3 3) (Subtype.ext ?_)
    change locMap _ (U₂.mixed fun _ ↦ 0) = Up.mixed fun _ ↦ 0
    rw [sec5d_w_mixed_zero, sec5d_w_mixed_zero, map_one]

end Obstruction

/-! ### Definition 5.3.3: the completed structure module -/

section Completed

variable (R : Type) [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.3.3, p. 534. The quotient maps between the structure sheaves along the
diagonal `(n + 2, n + 2) → (n + 1, n + 1)` are natural for admissible substitutions. -/
theorem structureStep_naturality (n : ℕ) {X Y : MarkedObj R} (f : X ⟶ Y) :
    (structureFunctor R (n + 2) (n + 2)).map f ≫
        ModuleCat.ofHom ((transition Y.U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1))).restrictScalars S) =
      ModuleCat.ofHom ((transition X.U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1))).restrictScalars S) ≫
        (structureFunctor R (n + 1) (n + 1)).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact f.2.inducedMap_transition (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1)) x

/-- Paper: Complete Definition A.5.3.3, p. 534. The diagonal step of the inverse system of structure sheaves. -/
@[expose] def structureStep (n : ℕ) :
    structureFunctor R (n + 2) (n + 2) ⟶ structureFunctor R (n + 1) (n + 1) where
  app X := ModuleCat.ofHom ((transition X.U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1))).restrictScalars S)
  naturality _ _ f := structureStep_naturality R n f

/-- Paper: Complete Definition A.5.3.3, p. 534. The inverse system of structure sheaves along the positive
diagonal `n ↦ 𝒪_{q;n+1,n+1}`, which is cofinal in the two precisions (`Presentation.completedModule`,
`Sec3c`). -/
@[expose] def structureTower : ℕᵒᵖ ⥤ (MarkedObj R ⥤ ModuleCat.{0} S) :=
  Functor.ofOpSequence (X := fun n ↦ structureFunctor R (n + 1) (n + 1)) (structureStep R)

/-- Paper: Complete Definition A.5.3.3, p. 534, `def:i46-completed-module`, `eq:i46-completed-structure`.
The completed structure sheaf `𝒪_q = lim_{m,N} 𝒪_{q;m,N}`, the limit of the inverse system of
sheaves taken object by object (limits in the functor category are computed objectwise).

Deviation: the limit is taken along the cofinal diagonal `(n + 1, n + 1)` of the two precisions,
as in Definition 3.3.1 (`Presentation.completedModule`); `completedStructure_obj` identifies the
value with the doubly completed module. -/
@[expose] def completedStructure : MarkedObj R ⥤ ModuleCat.{0} S :=
  limit (structureTower R)

section CHelpers

variable (R : Type) [CommRing R] [Algebra S R]

/-- The evaluated tower at `X`. -/
private def sec5d_c_diag (X : MarkedObj R) : ℕᵒᵖ ⥤ ModuleCat.{0} S :=
  structureTower R ⋙ (evaluation _ _).obj X

/-- The `n`-th projection of the module of compatible residues. -/
private def sec5d_c_proj (X : MarkedObj R) (n : ℕ) :
    X.U.completedModule →ₗ[S] structureModule X.U (n + 1) (n + 1) where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sec5d_c_diag_map (X : MarkedObj R) (n : ℕ) :
    (sec5d_c_diag R X).map (homOfLE (n.le_add_right 1)).op =
      ModuleCat.ofHom ((transition X.U (Nat.le_succ (n + 1))
        (Nat.le_succ (n + 1))).restrictScalars S) := by
  have h1 : (structureTower R).map (homOfLE (n.le_add_right 1)).op = structureStep R n :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun n ↦ structureFunctor R (n + 1) (n + 1))
      (structureStep R) n
  change ((structureTower R).map (homOfLE (n.le_add_right 1)).op).app X = _
  rw [h1]
  rfl

/-- The cone of compatible residues over the evaluated tower. -/
private def sec5d_c_cone (X : MarkedObj R) : Cone (sec5d_c_diag R X) where
  pt := ModuleCat.of S X.U.completedModule
  π := NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (ModuleCat.of S X.U.completedModule))
    (G := sec5d_c_diag R X) (fun n ↦ ModuleCat.ofHom (sec5d_c_proj R X n)) (fun n ↦ by
      rw [sec5d_c_diag_map]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      exact (x.2 n).symm)

private theorem sec5d_c_cone_π (X : MarkedObj R) (n : ℕ) (x : X.U.completedModule) :
    ((sec5d_c_cone R X).π.app (Opposite.op n)).hom x = x.val n := rfl

private theorem sec5d_c_compat (X : MarkedObj R) (s : Cone (sec5d_c_diag R X)) (x : s.pt) (n : ℕ) :
    transition X.U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1))
      ((s.π.app (Opposite.op (n + 1))).hom x) = (s.π.app (Opposite.op n)).hom x := by
  have hw := s.w (homOfLE (n.le_add_right 1)).op
  rw [sec5d_c_diag_map] at hw
  exact congrArg (fun g ↦ g.hom x) hw

/-- The lift of a cone into the module of compatible residues. -/
private def sec5d_c_lift (X : MarkedObj R) (s : Cone (sec5d_c_diag R X)) :
    s.pt →ₗ[S] X.U.completedModule where
  toFun x := ⟨fun n ↦ (s.π.app (Opposite.op n)).hom x, fun n ↦ sec5d_c_compat R X s x n⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (s.π.app (Opposite.op n)).hom x y)
  map_smul' c x := Subtype.ext (funext fun n ↦ map_smul (s.π.app (Opposite.op n)).hom c x)

private def sec5d_c_isLimit (X : MarkedObj R) : IsLimit (sec5d_c_cone R X) where
  lift s := ModuleCat.ofHom (sec5d_c_lift R X s)
  fac s j := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    rfl
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_))
    exact congrArg (fun g ↦ g.hom x) (hm (Opposite.op n))

end CHelpers

/-- Paper: Complete Definition A.5.3.3, p. 534, `eq:i46-completed-structure`. The value of the completed
structure sheaf at `(A, v)` is the doubly completed module `𝒪_q(A, v)` of Definition 3.3.1, with
the limit projection to `𝒪_{q;n+1,n+1}` the reduction of compatible residues. -/
theorem completedStructure_obj (X : MarkedObj R) :
    ∃ e : (completedStructure R).obj X ≅ ModuleCat.of S X.U.completedModule,
      ∀ n (x : (completedStructure R).obj X),
        ((limit.π (structureTower R) (Opposite.op n)).app X).hom x =
          (show structureModule X.U (n + 1) (n + 1) from
            (X.U.completedModule.subtype (e.hom.hom x)) n) := by
  let e₁ : (completedStructure R).obj X ≅ limit (sec5d_c_diag R X) :=
    limitObjIsoLimitCompEvaluation (structureTower R) X
  let e₂ : limit (sec5d_c_diag R X) ≅ ModuleCat.of S X.U.completedModule :=
    (limit.isLimit (sec5d_c_diag R X)).conePointUniqueUpToIso (sec5d_c_isLimit R X)
  refine ⟨e₁ ≪≫ e₂, fun n x ↦ ?_⟩
  have h1 : e₁.hom ≫ limit.π (sec5d_c_diag R X) (Opposite.op n) =
      (limit.π (structureTower R) (Opposite.op n)).app X :=
    limitObjIsoLimitCompEvaluation_hom_π (structureTower R) (Opposite.op n) X
  have h2 : e₂.hom ≫ (sec5d_c_cone R X).π.app (Opposite.op n) =
      limit.π (sec5d_c_diag R X) (Opposite.op n) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  have h3 : (e₁ ≪≫ e₂).hom ≫ (sec5d_c_cone R X).π.app (Opposite.op n) =
      (limit.π (structureTower R) (Opposite.op n)).app X :=
    (Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·) h2).trans h1)
  exact (congrArg (fun g ↦ g.hom x) h3).symm

section CHelpers3

variable (R : Type) [CommRing R] [Algebra S R]

private theorem sec5d_c_proj_surjective (X : MarkedObj R) (n : ℕ) :
    Function.Surjective ((limit.π (structureTower R) (Opposite.op n)).app X).hom := by
  obtain ⟨e, he⟩ := completedStructure_obj R X
  intro y
  obtain ⟨v, rfl⟩ := structureMk_surjective X.U (n + 1) (n + 1) y
  have hz : e.hom.hom (e.inv.hom (X.U.toCompleted v)) = X.U.toCompleted v :=
    congrArg (fun g ↦ g.hom (X.U.toCompleted v)) e.inv_hom_id
  refine ⟨e.inv.hom (X.U.toCompleted v), ?_⟩
  rw [he n, hz]
  rfl

end CHelpers3

/-- Paper: Complete Definition A.5.3.3, p. 534. Non-vacuity: for the toric line at `Y ↦ 2` the completed structure sheaf has a nonzero value, and
every projection to finite precision is surjective. -/
theorem completedStructure_witness :
    ∃ X : MarkedObj S, Nontrivial ((completedStructure S).obj X) ∧
      ∀ n, Function.Surjective ((limit.π (structureTower S) (Opposite.op n)).app X).hom := by
  obtain ⟨U₀, -, -⟩ := sec5d_exists_base
  let X : MarkedObj S := ⟨CommAlgCat.of S S, U₀⟩
  refine ⟨X, ?_, fun n ↦ sec5d_c_proj_surjective S X n⟩
  have hN : Nontrivial (structureModule X.U (0 + 1) (0 + 1)) :=
    ⟨⟨structureOne X.U 1 1, 0, sec5d_structureOne_ne_zero X.U le_rfl le_rfl⟩⟩
  exact @Function.Surjective.nontrivial _ _ hN _ (sec5d_c_proj_surjective S X 0)

/-- Paper: Complete Definition A.5.3.3, p. 534 ("Its neighborhoods of zero are the kernels of the projections to
the discrete modules `𝒪_{q;m,N}(A, v)`"). The inverse limit topology on `𝒪_q(A, v)`: the coarsest
topology making every projection to the discrete module `𝒪_{q;n+1,n+1}(A, v)` continuous. -/
@[instance_reducible] def completedTopology (X : MarkedObj R) :
    TopologicalSpace ((completedStructure R).obj X) :=
  ⨅ n : ℕ, TopologicalSpace.induced
    ((limit.π (structureTower R) (Opposite.op n)).app X).hom ⊥

section CHelpers2

variable (R : Type) [CommRing R] [Algebra S R]

private theorem sec5d_c_ker_anti (X : MarkedObj R) (n : ℕ)
    (x : (completedStructure R).obj X)
    (hx : ((limit.π (structureTower R) (Opposite.op (n + 1))).app X).hom x = 0) :
    ((limit.π (structureTower R) (Opposite.op n)).app X).hom x = 0 := by
  have hw := limit.w (structureTower R) (homOfLE (n.le_add_right 1)).op
  have hw' := congrArg (fun g ↦ (g.app X).hom x) hw
  refine hw'.symm.trans ?_
  change (((structureTower R).map (homOfLE (n.le_add_right 1)).op).app X).hom
    (((limit.π (structureTower R) (Opposite.op (n + 1))).app X).hom x) = 0
  rw [hx, map_zero]

private theorem sec5d_c_basis {M : Type} [Zero M] {N : ℕ → Type} [∀ n, Zero (N n)]
    (f : ∀ n, M → N n) (hf : ∀ n, f n 0 = 0) (hanti : ∀ n x, f (n + 1) x = 0 → f n x = 0) :
    (@nhds M (⨅ n : ℕ, TopologicalSpace.induced (f n) ⊥) 0).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x | f n x = 0}) := by
  have hn : @nhds M (⨅ n : ℕ, TopologicalSpace.induced (f n) ⊥) 0 =
      ⨅ n : ℕ, Filter.principal {x | f n x = 0} := by
    rw [nhds_iInf]
    refine iInf_congr fun n ↦ ?_
    rw [@nhds_induced _ _ ⊥ (f n) 0, @nhds_discrete (N n) ⊥ (@DiscreteTopology.mk (N n) ⊥ rfl), Filter.comap_pure, hf]
    rfl
  rw [hn]
  refine Filter.hasBasis_iInf_principal (Antitone.directed_ge ?_)
  exact antitone_nat_of_succ_le fun n x hx ↦ hanti n x hx

end CHelpers2

/-- Paper: Complete Definition A.5.3.3, p. 534. The kernels of the projections form a basis of neighborhoods of
zero for the inverse limit topology (the diagonal `(n + 1, n + 1)` is cofinal: `n + 1 ≥ max(m, N)`
eventually). -/
theorem completedBasis (X : MarkedObj R) :
    letI := completedTopology R X
    (nhds (0 : (completedStructure R).obj X)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x | ((limit.π (structureTower R) (Opposite.op n)).app X).hom x = 0}) := by
  exact sec5d_c_basis (M := (completedStructure R).obj X)
    (fun n ↦ ((limit.π (structureTower R) (Opposite.op n)).app X).hom)
    (fun n ↦ map_zero ((limit.π (structureTower R) (Opposite.op n)).app X).hom)
    (fun n x hx ↦ sec5d_c_ker_anti R X n x hx)

section

open scoped Pointwise

private theorem sec5d_t_denoms_le : scalarDenoms S ≤ nonZeroDivisors S := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero fun hz ↦ ?_
  have h1 := Masullo.ADI.qInt_eval_one (k + 1)
  have hz' : qInt (k + 1) = 0 := hz
  rw [hz', Polynomial.eval_zero] at h1
  push_cast at h1
  omega

private theorem sec5d_t_h_mul_ne_one (a : S) : h * a ≠ 1 := by
  intro hc
  have h1 := congrArg (Polynomial.eval 1) hc
  simp only [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, zero_mul] at h1
  exact zero_ne_one h1

private theorem sec5d_t_h_ne_zero : (h : S) ≠ 0 := by
  intro hz
  have h1 := congrArg (Polynomial.eval 0) hz
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_zero] at h1
  omega

private theorem sec5d_t_mixed (U : SitePresentation S S) (hU : U.arity = 0)
    (ν : Fin U.arity → ℕ) : U.mixed ν = 1 := by
  have : IsEmpty (Fin U.arity) := by rw [hU]; infer_instance
  exact Finset.prod_of_isEmpty _

private theorem sec5d_t_coe (U : SitePresentation S S) (hU : U.arity = 0) (y : U.mixedSpan) :
    ∃ a : S, (y : Localization (scalarDenoms S)) = algebraMap S _ a := by
  have hle : U.mixedSpan ≤ Submodule.span S {(1 : Localization (scalarDenoms S))} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ν, rfl⟩
    rw [sec5d_t_mixed U hU ν]
    exact Submodule.mem_span_singleton_self 1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle y.2)
  exact ⟨a, by rw [← ha, Algebra.smul_def, mul_one]⟩

private theorem sec5d_t_not_mem (U : SitePresentation S S) (hU : U.arity = 0) (n : ℕ) :
    (h ^ (n + 1) : S) • U.generator (fun _ ↦ 0) ∉ U.level (n + 2) (n + 2) := by
  intro hmem
  have : IsEmpty (Fin U.arity) := by rw [hU]; infer_instance
  have htail : U.tail (n + 2) = ⊥ := by
    have hempty : {ν : Fin U.arity → ℕ | n + 2 ≤ ∑ i, ν i} = ∅ := by
      ext ν
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Finset.univ_eq_empty,
        Finset.sum_empty]
      omega
    change Submodule.span S (U.generator '' {ν | n + 2 ≤ ∑ i, ν i}) = ⊥
    rw [hempty, Set.image_empty, Submodule.span_empty]
  have hlev : U.level (n + 2) (n + 2) =
      (algebraMap S S h ^ (n + 2)) • (⊤ : Submodule S U.mixedSpan) := by
    change _ ⊔ _ • U.tail (n + 2) = _
    rw [htail, Submodule.smul_bot', sup_bot_eq]
  rw [hlev] at hmem
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  obtain ⟨a, ha⟩ := sec5d_t_coe U hU y
  have h1 := congrArg Subtype.val hy
  have hg : ((U.generator fun _ ↦ 0 : U.mixedSpan) : Localization (scalarDenoms S)) = 1 :=
    sec5d_t_mixed U hU _
  rw [Submodule.coe_smul, Submodule.coe_smul, ha, hg, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.smul_def, Algebra.smul_def, mul_one, ← map_mul] at h1
  have h2 := IsLocalization.injective (Localization (scalarDenoms S)) sec5d_t_denoms_le h1
  have h3 : h ^ (n + 1) * (h * a) = h ^ (n + 1) * 1 := by
    rw [mul_one]
    exact (by ring : h ^ (n + 1) * (h * a) = h ^ (n + 2) * a).trans h2
  exact sec5d_t_h_mul_ne_one a (mul_left_cancel₀ (pow_ne_zero _ sec5d_t_h_ne_zero) h3)

private theorem sec5d_t_mem (U : SitePresentation S S) (n : ℕ) :
    (h ^ (n + 1) : S) • U.generator (fun _ ↦ 0) ∈ U.level (n + 1) (n + 1) :=
  (le_sup_left : (algebraMap S S h ^ (n + 1)) • (⊤ : Submodule S U.mixedSpan) ≤ _)
    (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)

end

/-- Paper: Complete Definition A.5.3.3, p. 534 (non-vacuity of the topology). For the identity presentation of
`S` with empty list, the completed value (`Ŝ`) is not discrete: every basic neighborhood contains
the nonzero `hⁿŜ`. -/
theorem completedTopology_witness :
    ∃ X : MarkedObj S, X.U.arity = 0 ∧
      letI := completedTopology S X
      ¬ DiscreteTopology ((completedStructure S).obj X) := by
  obtain ⟨U₀, h0, -⟩ := sec5d_exists_base
  refine ⟨⟨CommAlgCat.of S S, U₀⟩, h0, ?_⟩
  intro hdisc
  let : TopologicalSpace ((completedStructure S).obj ⟨CommAlgCat.of S S, U₀⟩) :=
    completedTopology S ⟨CommAlgCat.of S S, U₀⟩
  have hb := completedBasis S ⟨CommAlgCat.of S S, U₀⟩
  have hmem : ({0} : Set ((completedStructure S).obj ⟨CommAlgCat.of S S, U₀⟩)) ∈ nhds 0 := by
    rw [nhds_discrete]; exact Set.mem_singleton 0
  obtain ⟨n, -, hn⟩ := hb.mem_iff.mp hmem
  obtain ⟨e, he⟩ := completedStructure_obj S ⟨CommAlgCat.of S S, U₀⟩
  let y : U₀.mixedSpan := (h ^ (n + 1) : S) • U₀.generator (fun _ ↦ 0)
  let z : U₀.completedModule := U₀.toCompleted y
  have hx : e.hom.hom (e.inv.hom z) = z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) z
  have hyn : y ∈ U₀.level (n + 1) (n + 1) := sec5d_t_mem U₀ n
  have hker : e.inv.hom z ∈ ({0} : Set ((completedStructure S).obj ⟨CommAlgCat.of S S, U₀⟩)) := by
    apply hn
    change _ = 0
    rw [he n, hx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hyn
  have hz : z = 0 := by
    rw [← hx, Set.mem_singleton_iff.mp hker, map_zero]
  have hz1 : (z : ∀ k : ℕ, U₀.mixedSpan ⧸ U₀.level (k + 1) (k + 1)) (n + 1) = 0 := by
    rw [hz]; rfl
  exact sec5d_t_not_mem U₀ h0 n ((Submodule.Quotient.mk_eq_zero _).mp hz1)

/-- Paper: Complete Definition A.5.2.4, p. 531 ("At precision `(a, b)` the scalar action ... factors through
`Ŝ/(hᵃ) = S/(hᵃ)`") and Definition 5.3.3, p. 59. A diagram `F` of `S`-modules on `𝒯_R` is naturally
a diagram of `Ŝ`-modules: the canonical map `M → M^∧_h` to the `h`-adic completion is a natural
isomorphism of `S`-modules. -/
@[expose] def scalarComparison (F : MarkedObj R ⥤ ModuleCat.{0} S) : Prop :=
  let H := Masullo.ADII.ToricPresentation.hCompletion
  ∃ e : F ≅ F ⋙ H ⋙ ModuleCat.restrictScalars (algebraMap S Sh), ∀ X x,
    e.hom.app X x = AdicCompletion.of (Ideal.span (Set.singleton h)) (F.obj X) x

section

private theorem sec5d_s_mem_pow {A₀ M : Type} [CommRing A₀] [AddCommGroup M] [Module A₀ M]
    (t : A₀) {n : ℕ} {x : M}
    (hx : x ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule A₀ M)) : ∃ y : M, x = t ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨y, rfl⟩

private theorem sec5d_s_pow_smul_mem {A₀ M : Type} [CommRing A₀] [AddCommGroup M] [Module A₀ M]
    (t : A₀) (n : ℕ) (y : M) : t ^ n • y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule A₀ M) :=
  Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n)
    Submodule.mem_top

/-- A module killed by a power of `t` is `t`-adically complete. -/
private theorem sec5d_s_complete_of_torsion {A₀ M : Type} [CommRing A₀] [AddCommGroup M]
    [Module A₀ M] (t : A₀) (a : ℕ) (ht : ∀ x : M, t ^ a • x = 0) :
    IsAdicComplete (Ideal.span {t}) M := by
  have hz : ∀ x : M, x ∈ ((Ideal.span {t}) ^ a • ⊤ : Submodule A₀ M) → x = 0 := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := sec5d_s_mem_pow t hx
    exact ht y
  refine { toIsHausdorff := ⟨fun x hx ↦ hz x ?_⟩, toIsPrecomplete := ⟨fun f hf ↦ ⟨f a, fun n ↦ ?_⟩⟩ }
  · exact SModEq.zero.mp (hx a)
  · rcases le_total n a with hna | han
    · exact hf hna
    · have hfa : f a = f n := sub_eq_zero.mp (hz _ (SModEq.sub_mem.mp (hf han)))
      rw [hfa]

/-- An inverse limit of a tower whose `n`-th stage is killed by `t ^ (n + 1)` is `t`-adically
complete: infinite sums `∑ tᵏ yₖ` are finite in every stage. -/
private theorem sec5d_s_complete_of_tower {A₀ M : Type} [CommRing A₀] [AddCommGroup M]
    [Module A₀ M] (t : A₀) (N : ℕ → Type) [∀ n, AddCommGroup (N n)] [∀ n, Module A₀ (N n)]
    (π : ∀ n, M →ₗ[A₀] N n) (τ : ∀ n, N (n + 1) → N n)
    (hτ : ∀ n x, τ n (π (n + 1) x) = π n x)
    (hinj : ∀ x : M, (∀ n, π n x = 0) → x = 0)
    (hglue : ∀ c : ∀ n, N n, (∀ n, τ n (c (n + 1)) = c n) → ∃ x : M, ∀ n, π n x = c n)
    (ht : ∀ n (y : N n), t ^ (n + 1) • y = 0) : IsAdicComplete (Ideal.span {t}) M := by
  have hG : ∀ (n : ℕ) (a b : M),
      a ≡ b [SMOD ((Ideal.span {t}) ^ (n + 1) • ⊤ : Submodule A₀ M)] → π n a = π n b :=
    fun n a b hab ↦ by
      obtain ⟨y, hy⟩ := sec5d_s_mem_pow t (SModEq.sub_mem.mp hab)
      rw [← sub_eq_zero, ← map_sub, hy, map_smul, ht]
  refine { toIsHausdorff := ⟨fun x hx ↦ hinj x fun n ↦ ?_⟩, toIsPrecomplete := ⟨fun f hf ↦ ?_⟩ }
  · rw [hG n x 0 (hx (n + 1)), map_zero]
  · choose y hy using fun k ↦ sec5d_s_mem_pow t (SModEq.sub_mem.mp (hf (Nat.le_succ k)).symm)
    obtain ⟨L, hL⟩ := hglue (fun n ↦ π n (f (n + 1))) fun n ↦ by
      rw [hτ]
      exact (hG n _ _ (hf (Nat.le_succ (n + 1)))).symm
    refine ⟨L, fun m ↦ ?_⟩
    have hsum : ∀ n, t ^ m • ∑ k ∈ Finset.range n, t ^ k • y (m + k) = f (m + n) - f m :=
      fun n ↦ by
        have hs := Finset.sum_range_sub (fun k ↦ f (m + k)) n
        simp only [add_zero] at hs
        rw [Finset.smul_sum, ← hs]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, ← pow_add]
        exact (hy (m + k)).symm
    obtain ⟨z, hz⟩ := hglue (fun n ↦ π n (∑ k ∈ Finset.range (n + 1), t ^ k • y (m + k)))
      fun n ↦ by
        rw [hτ, Finset.sum_range_succ _ (n + 1), map_add, map_smul, ht, add_zero]
    have hLz : L - f m = t ^ m • z := by
      rw [← sub_eq_zero]
      refine hinj _ fun n ↦ ?_
      rw [map_sub, map_sub, map_smul, hL, hz, ← (π n).map_smul, hsum, map_sub,
        sub_sub_sub_cancel_right, sub_eq_zero]
      exact hG n _ _ (hf (by omega))
    exact (SModEq.sub_mem.mpr (hLz ▸ sec5d_s_pow_smul_mem t m z)).symm

/-- The canonical map to the `h`-adic completion, as a map of `S`-modules. -/
private def sec5d_s_unit (M : ModuleCat.{0} S) :
    M ⟶ (ModuleCat.restrictScalars (algebraMap S Sh)).obj
      (Masullo.ADII.ToricPresentation.hCompletion.obj M) :=
  ModuleCat.ofHom (X := M)
    (Y := (ModuleCat.restrictScalars (algebraMap S Sh)).obj
      (Masullo.ADII.ToricPresentation.hCompletion.obj M))
    { toFun := AdicCompletion.of (Ideal.span (Set.singleton h)) M
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change AdicCompletion.of (Ideal.span (Set.singleton h)) M (r • x) =
          (algebraMap S Sh r) • AdicCompletion.of (Ideal.span (Set.singleton h)) M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

private theorem sec5d_s_unit_comm {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    sec5d_s_unit M ≫ (ModuleCat.restrictScalars (algebraMap S Sh)).map
        (Masullo.ADII.ToricPresentation.hCompletion.map f) = f ≫ sec5d_s_unit N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact AdicCompletion.map_of (Ideal.span (Set.singleton h)) f.hom x

private theorem sec5d_s_comparison (R : Type) [CommRing R] [Algebra S R]
    (F : MarkedObj R ⥤ ModuleCat.{0} S)
    (hF : ∀ X, IsAdicComplete (Ideal.span (Set.singleton h)) (F.obj X)) :
    scalarComparison R F := by
  have hiso : ∀ X, IsIso (sec5d_s_unit (F.obj X)) := fun X ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (AdicCompletion.of_bijective_iff (I := Ideal.span (Set.singleton h))
      (M := F.obj X)).2 (hF X)
  change ∃ e : F ≅ F ⋙ Masullo.ADII.ToricPresentation.hCompletion ⋙
      ModuleCat.restrictScalars (algebraMap S Sh), ∀ X x,
    e.hom.app X x = AdicCompletion.of (Ideal.span (Set.singleton h)) (F.obj X) x
  exact ⟨NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (sec5d_s_unit (F.obj X)) (hiso X))
    (fun f ↦ (sec5d_s_unit_comm (F.map f)).symm), fun X x ↦ rfl⟩

end

/-- Paper: Complete Definition A.5.2.4, p. 531, and Definition 5.3.3, p. 59. The structure sheaves at every
finite precision and the completed structure sheaf carry their natural `Ŝ`-module structures (the
finite ones are killed by a power of `h`, the completed one is `h`-adically complete). -/
theorem scalarComparisons :
    (∀ m N, scalarComparison R (structureFunctor R m N)) ∧
      scalarComparison R (completedStructure R) := by
  refine ⟨fun m N ↦ sec5d_s_comparison R _ fun X ↦ ?_, sec5d_s_comparison R _ fun X ↦ ?_⟩
  · exact sec5d_s_complete_of_torsion h m (structureModule_torsion R X m N)
  · obtain ⟨e, he⟩ := completedStructure_obj R X
    refine sec5d_s_complete_of_tower h (fun n ↦ structureModule X.U (n + 1) (n + 1))
      (fun n ↦ ((limit.π (structureTower R) (Opposite.op n)).app X).hom)
      (fun n ↦ transition X.U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1)))
      (fun n x ↦ ?_) (fun x hx ↦ ?_) (fun c hc ↦ ?_)
      (fun n y ↦ structureModule_torsion R X (n + 1) (n + 1) y)
    · exact (congrArg _ (he (n + 1) x)).trans (((e.hom.hom x).2 n).trans (he n x).symm)
    · have h0 : e.toLinearEquiv x = 0 :=
        Subtype.ext (funext fun n ↦ (he n x).symm.trans (hx n))
      exact e.toLinearEquiv.map_eq_zero_iff.mp h0
    · refine ⟨e.toLinearEquiv.symm ⟨c, hc⟩, fun n ↦ ?_⟩
      exact (he n _).trans (congrArg (fun w : X.U.completedModule ↦ w.1 n)
        (e.toLinearEquiv.apply_symm_apply ⟨c, hc⟩))

/-- Paper: Complete Definition A.5.3.3, p. 534, and the following paragraph ("we take derived sections in the
category of abelian sheaves of modules"). The completed structure sheaf as a diagram of
`Ŝ`-modules; by `scalarComparisons` its underlying `S`-diagram is `completedStructure R`. -/
@[expose] def completedStructureSh : MarkedObj R ⥤ ModuleCat.{0} Sh :=
  completedStructure R ⋙ Masullo.ADII.ToricPresentation.hCompletion

/-- Paper: Complete Definition A.5.3.3, p. 534 (non-vacuity of the `Ŝ`-diagram). Some value of the completed
structure sheaf, as an `Ŝ`-module, is nonzero. -/
theorem completedStructureSh_witness :
    ∃ X : MarkedObj S, Nontrivial ((completedStructureSh S).obj X) := by
  obtain ⟨X, hX, -⟩ := completedStructure_witness
  obtain ⟨e, he⟩ := (scalarComparisons S).2
  have hinj : Function.Injective
      (AdicCompletion.of (Ideal.span (Set.singleton h)) ((completedStructure S).obj X)) :=
    fun x y hxy ↦ (e.app X).toLinearEquiv.injective ((he X x).trans (hxy.trans (he X y).symm))
  exact ⟨X, hinj.nontrivial⟩

end Completed

/-! ### The completed obstruction -/

section CompletedObstruction

local notation "L₁" => Localization (scalarDenoms P[1])

/-- Paper: Complete §A.5.3, ADI TeX lines 4040–4041 ("neither completion ... supplies a multiplication
extending the one in the scalar localization"). The finite obstruction of Lemma 5.3.1 also holds for
the double completion: no compatible family of residues has component at precision `(3, 3)` whose
image in the scalar localization is that of `s₂² · 1`. -/
theorem noProduct (U : SitePresentation P[1] S)
    (hU : IsAtTwo U [MvPolynomial.X 0 - MvPolynomial.C 2])
    (c : scalarDenoms P[1]) (y : U.mixedSpan)
    (hy : (y : L₁) = (c : P[1]) • sTwo U ^ 2) :
    ¬ ∃ z : U.completedModule,
      (LocalizedModule.mk (show structureModule U 3 3 from z.val 2) 1 :
        LocalizedModule (scalarDenoms P[1]) _) =
        LocalizedModule.mk (structureMk U 3 3 y) c := by
  rintro ⟨z, hz⟩
  exact constantCoefficient U hU (le_refl 3) (le_refl 3) c y hy ⟨z.val 2, hz⟩

end CompletedObstruction

end Masullo.ADI.Globalization
