module

public import Masullo.PartIII.Chapter3.AnalyticGroups.WeberObstruction
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

public section

namespace Masullo.ADIII

open NumberField Filter
open scoped Topology

section

private theorem sw339_23_exists_contracting_unit {F : Type*} [Field F] [NumberField F]
    (hrank : 0 < Units.rank F) (σ : F →+* ℂ) :
    ∃ u : (𝓞 F)ˣ, ‖σ ((u : 𝓞 F) : F)‖ < 1 := by
  obtain ⟨v, hv⟩ : ∃ v : InfinitePlace F, v ≠ InfinitePlace.mk σ := by
    by_contra h
    push Not at h
    have hc := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    rw [Units.rank] at hrank
    omega
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit F v
  have h := hu _ hv.symm
  rw [InfinitePlace.apply] at h
  have hu0 : σ ((u : 𝓞 F) : F) ≠ 0 := by
    rw [map_ne_zero]
    exact fun he ↦ u.ne_zero (RingOfIntegers.coe_eq_zero_iff.mp he)
  exact ⟨u, (Real.log_neg_iff (norm_pos_iff.mpr hu0)).mp h⟩

/-- Interpolate the real powers of the monomial norms on the finite set of monomial values. -/
private theorem sw339_23_eval_norm_rpow {ι : Type*} [Fintype ι] (γ : ι → ℂ)
    (p : MvPolynomial ι ℂ) (hp : ∀ n : ℕ, MvPolynomial.eval (fun i ↦ γ i ^ n) p = 0)
    (s : ℝ) : MvPolynomial.eval (fun i ↦ ((‖γ i‖ ^ s : ℝ) : ℂ)) p = 0 := by
  classical
  let g (m : ι →₀ ℕ) := ∏ i, γ i ^ m i
  let q := Lagrange.interpolate (p.support.image g) id (fun v ↦ ((‖v‖ ^ s : ℝ) : ℂ))
  have hpow (n : ℕ) : ∑ m ∈ p.support, p.coeff m * g m ^ n = 0 := by
    rw [← hp n, MvPolynomial.eval_eq']
    simp only [g, ← Finset.prod_pow, ← pow_mul, mul_comm n]
  calc
    _ = ∑ m ∈ p.support, p.coeff m * q.eval (g m) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hq := Lagrange.eval_interpolate_at_node (r := fun v : ℂ ↦ ((‖v‖ ^ s : ℝ) : ℂ))
        (v := id) (fun _ _ _ _ he ↦ he) (Finset.mem_image_of_mem g hm)
      rw [show q.eval (g m) = ((‖g m‖ ^ s : ℝ) : ℂ) from hq]
      congr 1
      simp only [g, norm_prod, norm_pow]
      rw [← Real.finsetProd_rpow _ _ (fun i _ ↦ pow_nonneg (norm_nonneg _) _)]
      push_cast
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Real.rpow_pow_comm (norm_nonneg _), Complex.ofReal_pow]
    _ = 0 := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      calc
        _ = q.coeff n * ∑ m ∈ p.support, p.coeff m * g m ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = 0 := by rw [hpow, mul_zero]

/-- The germ identity extends to the intersection of the chart and its diagonal preimage. -/
private theorem sw339_23_cross_mul_on_ball {ι : Type*} [Fintype ι]
    (f : MeromorphicQuotient (ι → ℂ)) {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ Metric.ball (0 : ι → ℂ) r,
      AnalyticAt ℂ f.num z ∧ AnalyticAt ℂ f.den z)
    (t : ι → ℂ)
    (ht : ∀ᶠ z in 𝓝 (0 : ι → ℂ),
      f.num (t * z) * f.den z = f.den (t * z) * f.num z)
    {z : ι → ℂ} (hz : z ∈ Metric.ball 0 r) (htz : t * z ∈ Metric.ball 0 r) :
    f.num (t * z) * f.den z = f.den (t * z) * f.num z := by
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ t i • ContinuousLinearMap.proj i
  have hL (w : ι → ℂ) : L w = t * w := by
    ext i
    simp only [L, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
  let B := Metric.ball (0 : ι → ℂ) r
  let U := B ∩ L ⁻¹' B
  have hB : Convex ℝ B := convex_ball _ _
  have hU : Convex ℝ U := hB.inter (hB.linear_preimage (L.restrictScalars ℝ).toLinearMap)
  have hc : IsPreconnected U := hU.isPreconnected
  have h0 : (0 : ι → ℂ) ∈ U := ⟨Metric.mem_ball_self hr, by
    simpa only [Set.mem_preimage, map_zero] using Metric.mem_ball_self (x := (0 : ι → ℂ)) hr⟩
  have hnum : AnalyticOnNhd ℂ (fun w ↦ f.num (L w) * f.den w) U := fun w hw ↦
    ((ha _ hw.2).1.comp (L.analyticAt w)).mul (ha _ hw.1).2
  have hden : AnalyticOnNhd ℂ (fun w ↦ f.den (L w) * f.num w) U := fun w hw ↦
    ((ha _ hw.2).2.comp (L.analyticAt w)).mul (ha _ hw.1).1
  have he := hnum.eqOn_of_preconnected_of_eventuallyEq hden hc h0
    (ht.mono fun w hw ↦ by simpa only [hL] using hw) (x := z) ⟨hz, by
      simpa only [Set.mem_preimage, hL] using htz⟩
  simpa only [hL] using he

/-- A contracting unit supplies a real curve in the diagonal closure through the identity. -/
private theorem sw339_23_unit_closure_curve {F H : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (hrank : 0 < Units.rank F) :
    ∃ (τ₀ : H →+* ℂ) (t : ℝ → (H →+* ℂ) → ℂˣ),
      (∀ s, t s ∈ unitClosure F H) ∧ Continuous (fun s τ ↦ (t s τ : ℂ)) ∧
      (fun τ ↦ (t 0 τ : ℂ)) = 1 ∧ Function.Injective (fun s ↦ (t s τ₀ : ℂ)) := by
  classical
  let τ₀ : H →+* ℂ := (IsAlgClosed.lift : H →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u, hu⟩ := sw339_23_exists_contracting_unit hrank (τ₀.comp (algebraMap F H))
  let γ : (H →+* ℂ) → ℂ := fullUnitAct F H u 1
  have hγ0 (τ : H →+* ℂ) : γ τ ≠ 0 := by
    simpa only [γ, fullUnitAct, Pi.one_apply, mul_one, map_ne_zero] using
      (fun he ↦ u.ne_zero (RingOfIntegers.coe_eq_zero_iff.mp he) : ((u : 𝓞 F) : F) ≠ 0)
  let t (s : ℝ) (τ : H →+* ℂ) : ℂˣ :=
    Units.mk0 ((‖γ τ‖ ^ s : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hγ0 τ)) _).ne')
  let x (s : ℝ) : (H →+* ℂ) → ℂ := fun τ ↦ (t s τ : ℂ)
  have ht (s : ℝ) : t s ∈ unitClosure F H := by
    refine (mem_unitClosure_iff F H _).mpr fun p hp ↦ sw339_23_eval_norm_rpow γ p ?_ s
    intro n
    have he : (fun τ ↦ γ τ ^ n) = fun τ ↦ τ (algebraMap F H (((u ^ n : (𝓞 F)ˣ) : 𝓞 F) : F)) := by
      funext τ
      simp only [γ, fullUnitAct, Pi.one_apply, mul_one, Units.val_pow_eq_pow_val, map_pow]
    rw [he]
    exact hp (u ^ n)
  have hx : Continuous x := continuous_pi fun τ ↦ Complex.continuous_ofReal.comp
    (Real.continuous_const_rpow (norm_ne_zero_iff.mpr (hγ0 τ)))
  have hx0 : x 0 = 1 := by
    funext τ
    simp only [x, t, Units.val_mk0, Real.rpow_zero, Complex.ofReal_one, Pi.one_apply]
  have hγlt : ‖γ τ₀‖ < 1 := by
    simpa only [γ, fullUnitAct, Pi.one_apply, mul_one, RingHom.comp_apply] using hu
  refine ⟨τ₀, t, ht, hx, hx0, ?_⟩
  exact
    Complex.ofReal_injective.comp
      (Real.strictAnti_rpow_of_base_lt_one (norm_pos_iff.mpr (hγ0 τ₀)) hγlt).injective

end

/-- Paper: Complete Lemma III.3.2.1.24, p. 293. Clause c2 concerns a finite tuple of
unit-invariant meromorphic germs on the full product of embeddings in logarithm coordinates.
If the unit rank is positive, every sufficiently small point with all coordinates nonzero
where the tuple is defined has points arbitrarily close in its fibre outside its unit orbit. -/
theorem fullUnitOrbits_not_separated_at_generalPoint
    {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (_g : Ground F H) (hrank : 0 < Units.rank F) {k : ℕ}
    (f : Fin k → MeromorphicQuotient ((H →+* ℂ) → ℂ))
    (hf : ∀ i, (f i).IsInvariant (fullUnitAct F H)) :
    ∀ᶠ z in 𝓝 (0 : (H →+* ℂ) → ℂ),
      (∀ τ, z τ ≠ 0) → (∀ i, (f i).den z ≠ 0) →
        ∃ᶠ w in 𝓝 z, (∀ i, (f i).den w ≠ 0) ∧
          (∀ i, (f i).num w / (f i).den w = (f i).num z / (f i).den z) ∧
          (∀ u : (𝓞 F)ˣ, w ≠ fullUnitAct F H u z) := by
  classical
  obtain ⟨τ₀, t, ht, hx, hx0, hinj⟩ := sw339_23_unit_closure_curve (H := H) hrank
  let x (s : ℝ) : (H →+* ℂ) → ℂ := fun τ ↦ (t s τ : ℂ)
  have hcF : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
  have hcU : Countable (𝓞 F)ˣ := Function.Injective.countable
    (f := fun v : (𝓞 F)ˣ ↦ ((v : 𝓞 F) : F)) fun _ _ he ↦ Units.ext (RingOfIntegers.ext he)
  let S := Set.range fun v : (𝓞 F)ˣ ↦ fullUnitAct F H v 1 τ₀
  have hdense : Dense ((fun s ↦ x s τ₀) ⁻¹' S)ᶜ :=
    ((Set.countable_range _ : S.Countable).preimage hinj).dense_compl ℝ
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_all.mpr fun i ↦
      (f i).num_analyticAt.eventually_analyticAt.and (f i).den_analyticAt.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds (0 : (H →+* ℂ) → ℂ) hr] with z hz
  intro hz0 hden
  have hT : Tendsto (fun s ↦ x s * z) (𝓝 0) (𝓝 z) := by
    have hcont : Continuous (fun s ↦ x s * z) := hx.mul continuous_const
    have hzero : x 0 * z = z := (congrArg (· * z) hx0).trans (one_mul z)
    have hlim : Tendsto (fun s ↦ x s * z) (𝓝 0) (𝓝 (x 0 * z)) := hcont.tendsto 0
    rwa [hzero] at hlim
  have hgood : ∀ᶠ s in 𝓝 0, x s * z ∈ Metric.ball 0 r ∧
      ∀ i, (f i).den (x s * z) ≠ 0 :=
    hT.eventually (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hz)
      (eventually_all.mpr fun i ↦ ((ha _ hz i).2.continuousAt.eventually_ne (hden i))))
  refine hT.frequently (((mem_closure_iff_frequently.mp (hdense 0)).and_eventually hgood).mono ?_)
  rintro s ⟨hs, hsz, hsden⟩
  refine ⟨hsden, fun i ↦ (div_eq_div_iff (hsden i) (hden i)).mpr ?_, fun v hv ↦ hs ?_⟩
  · exact (sw339_23_cross_mul_on_ball (f i) hr (fun w hw ↦ ha w hw i) (x s)
      (invariant_of_mem_unitClosure (f i) (hf i) (ht s)) hz hsz).trans (mul_comm _ _)
  · have he := congrFun hv τ₀
    simp only [fullUnitAct, Pi.mul_apply] at he
    exact ⟨v, by simpa only [fullUnitAct, Pi.one_apply, mul_one] using
      (mul_right_cancel₀ (hz0 τ₀) he).symm⟩

section

/-- The identity extension carries the ordinary Hilbert class field data when the class number is one. -/
private noncomputable def sw339_23_self_ground {K : Type*} [Field K] [NumberField K]
    (hK : classNumber K = 1) : Ground K K := by
  have hGal : Subsingleton (K ≃ₐ[K] K) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      (σ.commutes x).trans (τ.commutes x).symm⟩
  have hClass : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp hK.le
  refine
    { abelian := { is_comm.comm := fun _ _ ↦ Subsingleton.elim _ _ }
      unramified := ?_
      infinitePlaces := IsUnramifiedAtInfinitePlaces.id K
      artin :=
        { toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ (mul_one 1).symm }
      arithmetic := ?_ }
  · intro w
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ f₁ f₂ _ ↦ ?_
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext w.asIdeal.primeCompl ?_
    ext x
    exact (f₁.commutes x).trans (f₂.commutes x).symm
  · intro _ w _ x
    have hφ : (RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[K] K)).toAlgHom x = x := rfl
    change (RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[K] K)).toAlgHom x -
      x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
    rw [hφ, show w.asIdeal.under (𝓞 K) = w.asIdeal from Ideal.comap_id _]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let := Ideal.Quotient.field w.asIdeal
    let := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]

end

/-- Paper: Complete Example III.3.2.1.22, p. 293. The mixed invariant over `ℚ(√2)` with its
ordinary Hilbert class field witnesses the positive rank and invariance hypotheses together.
The unit action moves the point with all coordinates one. -/
theorem fullUnitOrbits_generalPoint_witness :
    ∃ (F H : Type) (_ : Field F) (_ : NumberField F) (_ : Field H) (_ : NumberField H)
      (_ : Algebra F H) (_ : Ground F H) (s : F)
      (f : Fin 1 → MeromorphicQuotient ((H →+* ℂ) → ℂ)),
      s ^ 2 = 2 ∧ Module.finrank ℚ F = 2 ∧ classNumber F = 1 ∧ Units.rank F = 1 ∧
      (∀ i, (f i).IsInvariant (fullUnitAct F H)) ∧
      (∀ z, (f 0).den z = 1 ∧ (f 0).num z = (∏ τ, z τ) ^ 2) ∧
      (∃ u : (𝓞 F)ˣ, fullUnitAct F H u 1 ≠ 1) := by
  classical
  let : Fact (¬ IsSquare (((2 : ℤ) : ℚ))) :=
    ⟨not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)⟩
  let F := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
  let : NumberField F :=
    inferInstanceAs (NumberField (QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0))
  let s : F := QuadraticAlgebra.omega
  have hs : s ^ 2 = algebraMap ℚ F (2 : ℚ) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    rfl
  have hd : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let : IsTotallyReal F := isTotallyReal_of_sq_ratCast_of_nonneg hs
    QuadraticAlgebra.adjoin_omega_eq_top (by norm_num)
  have hclass : classNumber F = 1 := by
    let : Algebra.IsQuadraticExtension ℚ F := ⟨hd⟩
    have hs_int : s ^ 2 = ((2 : ℤ) : F) :=
      hs.trans ((map_ofNat (algebraMap ℚ F) 2).trans (Int.cast_ofNat 2).symm)
    have hgen : s ∉ Set.range (algebraMap ℚ F) := by
      rintro ⟨q, hq⟩
      exact zero_ne_one (congrArg QuadraticAlgebra.im hq : (0 : ℚ) = 1)
    obtain ⟨y, hmin, hy⟩ := exists_gen_of_sq_eq_intCast hs_int hgen
    have hD := discr_eq_four_mul_of_mod_four_ne_one hmin hy Int.prime_two.squarefree (by decide)
    apply classNumber_eq_one_iff.mpr
    apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, hD, hd]
    norm_num [Nat.factorial]
  have hrank : Units.rank F = 1 := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank, hd]
  let g := sw339_23_self_ground hclass
  let f : MeromorphicQuotient ((F →+* ℂ) → ℂ) :=
    { num := fun z ↦ (∏ τ, z τ) ^ 2
      den := fun _ ↦ 1
      num_analyticAt := (Finset.univ.analyticAt_fun_prod fun τ _ ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F →+* ℂ ↦ ℂ) τ).analyticAt _).pow 2
      den_analyticAt := analyticAt_const
      den_frequently_ne := Frequently.of_forall fun _ ↦ one_ne_zero }
  refine ⟨F, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, s, fun _ ↦ f, hs.trans (map_ofNat _ _), hd, hclass, hrank, ?_, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  · intro i
    refine (MeromorphicQuotient.isInvariant_iff _ _).mpr fun u ↦ Eventually.of_forall fun z ↦ ?_
    simpa only [f, mul_one, one_mul] using realQuadratic_mixedInvariant g hd hclass u z
  · let τ : F →+* ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨u, hu⟩ := sw339_23_exists_contracting_unit (F := F) (by rw [hrank]; decide) τ
    refine ⟨u, fun he ↦ ?_⟩
    have hτ := congrFun he τ
    simp only [fullUnitAct, Pi.one_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_one] at hτ
    rw [hτ, norm_one] at hu
    exact (lt_irrefl 1) hu

end Masullo.ADIII
