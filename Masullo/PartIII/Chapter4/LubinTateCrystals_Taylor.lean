module

public import Masullo.PartIII.Chapter4.RamifiedDividedPowers
import Masullo.PartIII.Chapter4.LubinTateCrystals_Taylor_Imports

/-! Complete III.4.3.5.1, p. 334. Evaluate the special fibre of the Adams
envelope by Taylor expansion at a smooth lift. The free divided polynomial
calculation is adapted from the level helpers in RamifiedDividedPowers.
Here we start with P/h, retain the map on the whole Adams envelope, and
test the defining divided relations before passing to the filtered quotient. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Taylor

open NumberField IsDedekindDomain
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem scalarFactorial_map_ne_zero (M : IntegralModel c) (n : ℕ) :
    algebraMap (𝓞 H) H (scalarFactorial M n) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).2 (scalarFactorial_ne_zero M n)

variable {M : IntegralModel c} {R ι T : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing T] [Algebra (𝓞 H) T]
local notation "B" => 𝓞 H
local notation "P" => MvPolynomial ι B
local notation "A" => freeRamifiedDPAlg M ι
local notation "Q" => R ⊗[B] H
local notation "V" => R ⊗[B] A
local notation "W" => MvPolynomial ι Q
local notation "ιR" => (Algebra.TensorProduct.includeLeft : R →ₐ[B] Q)
local notation "ιH" => (Algebra.TensorProduct.includeRight : H →ₐ[B] Q)
local notation "ιA" => (Algebra.TensorProduct.includeRight : A →ₐ[B] V)
local notation "ιP" => (Algebra.TensorProduct.includeLeft : P →ₐ[B] P ⊗[B] H)
local notation "G" => freeRamifiedDPAlgGen M (ι := ι)

-- Use increments in all ambient variables. Flatness keeps the divided
-- monomial coefficients visible in the rational polynomial ring.
private def expandDP (M : IntegralModel c) (R ι : Type) [CommRing R] [Algebra B R] :
    R ⊗[B] freeRamifiedDPAlg M ι →ₐ[B] MvPolynomial ι (R ⊗[B] H) :=
  ((MvPolynomial.rTensorAlgEquiv (R := B) (S := R) (N := H) (σ := ι)).restrictScalars B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B R) (freeRamifiedDPAlg M ι).val)

private theorem expand_coeff (a : R) (p : A) (ν : ι →₀ ℕ) :
    (expandDP M R ι (a ⊗ₜ[B] p)).coeff ν = a ⊗ₜ[B] p.val.coeff ν := by
  simp only [expandDP, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom]
  exact MvPolynomial.coeff_rTensorAlgEquiv_tmul (R := B) a p.val ν

private theorem expand_inj [Module.Flat B R] :
    Function.Injective (expandDP M R ι) :=
  (MvPolynomial.rTensorAlgEquiv (R := B) (S := R) (N := H) (σ := ι)).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap ((A).val.toLinearMap) Subtype.val_injective)

private theorem coe_inj [Module.Flat B R] : Function.Injective ιR := by
  intro a b h
  apply Module.Flat.tensorProduct_mk_injective B R H
  exact congrArg (Algebra.TensorProduct.comm B R H) h

private theorem expand_coeff_zero [Module.Flat B R] (a : R) (ν : ι →₀ ℕ)
    (h : (expandDP M R ι (a ⊗ₜ[B] G ν)).coeff ν = 0) : a = 0 := by
  classical
  rw [expand_coeff, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
    MvPolynomial.coeff_monomial, ite_eq_left rfl] at h
  let b := ∏ i ∈ ν.support, (algebraMap B H (scalarFactorial M (ν i)))⁻¹
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (scalarFactorial_map_ne_zero M _)
  apply coe_inj (H := H)
  rw [map_zero]
  have he : ιR a * ιH b = 0 := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact h
  exact ((isUnit_iff_ne_zero.mpr hb).map ιH).mul_left_inj.mp (he.trans (zero_mul _).symm)

private theorem expand_support (x : V) :
    ∃ s : Finset (ι →₀ ℕ), ∃ a : (ι →₀ ℕ) → R, x = ∑ ν ∈ s, a ν ⊗ₜ[B] G ν := by
  classical
  let b := Module.Basis.mk (freeRamifiedDPAlg_linearIndependent M ι).1
    (freeRamifiedDPAlg_linearIndependent M ι).2.ge
  let b' := b.baseChange R
  refine ⟨(b'.repr x).support, b'.repr x, ?_⟩
  have h := (b'.linearCombination_repr x).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [b', b, Module.Basis.baseChange_apply, Module.Basis.coe_mk,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

private theorem expand_high [Module.Flat B R] {K : Ideal T} (η : RamifiedDividedPowers M K)
    (e : V →ₐ[B] T) (z : ι → T) (hz : ∀ i, z i ∈ K)
    (he : ∀ ν, e (ιA (G ν)) = ∏ i ∈ ν.support, η.dpow (ν i) (z i))
    {r : ℕ} {x : V} (hx : expandDP M R ι x ∈ MvPolynomial.idealOfVars ι Q ^ r) :
    e x ∈ η.dpFiltration r := by
  classical
  obtain ⟨s, a, rfl⟩ := expand_support x
  rw [map_sum]
  refine Ideal.sum_mem _ fun ν hν ↦ ?_
  by_cases h : r ≤ ν.degree
  · have eq : a ν ⊗ₜ[B] G ν = (a ν ⊗ₜ[B] (1 : ↥(A))) * ιA (G ν) := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    rw [eq, map_mul, he]
    apply Ideal.mul_mem_left
    let l := ν.support.equivFin
    refine Ideal.subset_span ⟨ν.support.card, fun i ↦ z (l.symm i), fun i ↦ ν (l.symm i),
      fun i ↦ hz _, ?_, ?_⟩
    · rw [Equiv.sum_comp l.symm (fun i ↦ ν i.val), Finset.sum_coe_sort]
      exact h
    · rw [← Finset.prod_coe_sort]
      exact (Equiv.prod_comp l.symm (fun i ↦ η.dpow (ν i.val) (z i.val))).symm
  · have h0 := (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp hx ν (lt_of_not_ge h)
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem ν hν] at h0
    · rw [expand_coeff_zero _ _ h0, TensorProduct.zero_tmul, map_zero]
      exact Ideal.zero_mem _
    · intro μ _ hμ
      rw [expand_coeff, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
        MvPolynomial.coeff_monomial, ite_eq_right hμ, TensorProduct.tmul_zero]

local notation "Y" => A ⊗[B] R
local notation "leftA" => (Algebra.TensorProduct.includeLeft : A →ₐ[B] Y)
local notation "rightR" => (Algebra.TensorProduct.includeRight : R →ₐ[B] Y)
local notation "σ" => (Algebra.TensorProduct.comm B (A) R)
local notation "U" => Ideal.map (AlgHom.toRingHom leftA) (freeRamifiedDPAugIdeal M ι)
local notation "ξ" => AlgHom.comp (expandDP M R ι) (AlgEquiv.toAlgHom σ)
local notation "Xg" => (fun i : ι ↦ G (Finsupp.single i 1))

private theorem gen_eq_X (i : ι) : (Xg i).val = MvPolynomial.X i := by
  rw [freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
    Finsupp.support_single _ Nat.one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, scalarFactorial_one, map_one, inv_one]
  rfl

private theorem expand_X (i : ι) : ξ (leftA (Xg i)) = MvPolynomial.X i := by
  classical
  ext ν
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.comm_tmul, expand_coeff, gen_eq_X, MvPolynomial.X,
    MvPolynomial.coeff_monomial, TensorProduct.tmul_ite,
    Algebra.TensorProduct.one_def]

private theorem gen_mem (i : ι) : Xg i ∈ freeRamifiedDPAugIdeal M ι := by
  rw [freeRamifiedDPAugIdeal, RingHom.mem_ker, RingHom.comp_apply]
  change MvPolynomial.eval (fun _ : ι ↦ (0 : H)) (Xg i).val = 0
  rw [gen_eq_X, MvPolynomial.eval_X]

private theorem taylor_mem {S : Type} [CommRing S] [Algebra B S] (u : ι → R)
    (s : R →ₐ[B] S) (v : ι → S) (L : Ideal S) (hv : ∀ i, v i ∈ L)
    {p : P} (hp : p ∈ RingHom.ker (MvPolynomial.aeval (R := B) u).toRingHom) :
    MvPolynomial.aeval (fun i ↦ s (u i) + v i) p ∈ L := by
  let q := Ideal.Quotient.mkₐ B L
  have h : q.comp (MvPolynomial.aeval (R := B) (fun i ↦ s (u i) + v i)) =
      (q.comp s).comp (MvPolynomial.aeval (R := B) u) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add,
      show q (v i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hv i), add_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hp' : MvPolynomial.aeval u p = 0 := hp
  have h0 := DFunLike.congr_fun h p
  simp only [AlgHom.comp_apply, hp', map_zero] at h0
  exact h0

private theorem expand_order (u : ι → R) (p : P)
    (hp : p ∈ RingHom.ker (MvPolynomial.aeval (R := B) u).toRingHom) :
    ξ (MvPolynomial.aeval (fun i ↦ rightR (u i) + leftA (Xg i)) p) ∈
      MvPolynomial.idealOfVars ι Q := by
  let s := (ξ).comp rightR
  have he : (ξ).comp (MvPolynomial.aeval (R := B) (fun i ↦ rightR (u i) + leftA (Xg i))) =
      MvPolynomial.aeval (R := B) (fun i ↦ s (u i) + MvPolynomial.X i) := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, expand_X, MvPolynomial.aeval_X]
    rfl
  rw [← AlgHom.comp_apply, he]
  exact taylor_mem u s MvPolynomial.X (MvPolynomial.idealOfVars ι Q)
    (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) hp

private theorem coeff_unit {S : Type} [CommRing S] [Algebra B S] (j : H →ₐ[B] S) (n : ℕ) :
    IsUnit (algebraMap B S (scalarFactorial M n)) := by
  rw [← j.commutes]
  exact (isUnit_iff_ne_zero.mpr (scalarFactorial_map_ne_zero M n)).map j
variable (u : ι → R)
local notation "t" => (MvPolynomial.aeval (R := B) (fun i ↦ rightR (u i) + leftA (Xg i)))
private theorem extend_compat {K : Ideal T} (η : RamifiedDividedPowers M K)
    {δ : RamifiedDividedPowers M U}
    (hδ : (freeRamifiedDPAlgDpow M ι).IsDPMorphism δ leftA)
    (e : Y →ₐ[B] T) (he : (freeRamifiedDPAlgDpow M ι).IsDPMorphism η (e.comp leftA)) :
    δ.IsDPMorphism η e := by
  have hle : (U).map e.toRingHom ≤ K := by
    rw [Ideal.map_map]
    exact he.1
  have hk (x) (hx : x ∈ U) : e x ∈ K := hle (Ideal.mem_map_of_mem _ hx)
  refine ⟨hle, fun n x hx ↦ ?_⟩
  suffices ∀ m, e (δ.dpow m x) = η.dpow m (e x) from this n
  refine Submodule.span_induction (p := fun x _ ↦ ∀ m, e (δ.dpow m x) = η.dpow m (e x))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩ m
    exact (congrArg e (hδ.2 m a ha).symm).trans (he.2 m a ha)
  · intro m
    have h0 := (freeRamifiedDPAugIdeal M ι).zero_mem
    have h := (congrArg e (hδ.2 m 0 h0).symm).trans (he.2 m 0 h0)
    simpa only [AlgHom.comp_apply, map_zero] using h
  · intro x y hx hy ix iy m
    simp only [δ.dpow_add hx hy, map_add, η.dpow_add (hk _ hx) (hk _ hy), map_sum, map_mul,
      e.commutes, ix, iy]
  · intro a x hx ix m
    rw [smul_eq_mul, δ.dpow_mul hx, map_mul, map_pow, ix, map_mul, η.dpow_mul (hk _ hx)]

private theorem gen_eval {K : Ideal T} (η : RamifiedDividedPowers M K)
    (z : ι → T)
    (e : A →ₐ[B] T) (he : (freeRamifiedDPAlgDpow M ι).IsDPMorphism η e)
    (hX : ∀ i, e (Xg i) = z i) (ν : ι →₀ ℕ) :
    e (G ν) = ∏ i ∈ ν.support, η.dpow (ν i) (z i) := by
  have hprod : G ν = ∏ i ∈ ν.support, (freeRamifiedDPAlgDpow M ι).dpow (ν i) (Xg i) := by
    apply (show Function.Injective (A).val from Subtype.val_injective)
    rw [map_prod]
    simp only [Subalgebra.val_apply, freeRamifiedDPAlgDpow_val M _ (gen_mem _), gen_eq_X]
    simp only [freeRamifiedDPAlgGen_val, ramifiedDividedMonomial, MvPolynomial.X,
      MvPolynomial.monomial_pow, Finsupp.smul_single, one_pow,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs =>
      arg 1
      rw [← Finsupp.sum_single ν]
    rw [Finsupp.sum, MvPolynomial.monomial_sum_prod]
  rw [hprod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (he.2 _ _ (gen_mem i)).trans (congrArg _ (hX i))

private theorem taylor_evaluation [Module.Flat B R] {K : Ideal T} (η : RamifiedDividedPowers M K)
    (f : P →ₐ[B] T) (s : R →ₐ[B] T) (hz : ∀ i, f (MvPolynomial.X i) - s (u i) ∈ K)
    {δ : RamifiedDividedPowers M U}
    (hδ : (freeRamifiedDPAlgDpow M ι).IsDPMorphism δ leftA) :
    ∃ e : Y →ₐ[B] T, e.comp t = f ∧ δ.IsDPMorphism η e ∧
      ∀ (r : ℕ) (x : Y), ξ x ∈ MvPolynomial.idealOfVars ι Q ^ r → e x ∈ η.dpFiltration r := by
  let z (i : ι) := f (MvPolynomial.X i) - s (u i)
  obtain ⟨l, ⟨hl, hX⟩, _⟩ := freeRamifiedDPAlg_universal M η z hz
  let e := Algebra.TensorProduct.lift l s (fun _ _ ↦ Commute.all _ _)
  have he (a : A) : e (leftA a) = l a := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  refine ⟨e, ?_, extend_compat η hδ e ((show e.comp leftA = l from AlgHom.ext he).symm ▸ hl), ?_⟩
  · ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, he, hX,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact add_sub_cancel _ _
  · intro r x hx
    let e' := e.comp (σ).symm.toAlgHom
    have he' (ν : ι →₀ ℕ) : e' (ιA (G ν)) = ∏ i ∈ ν.support, η.dpow (ν i) (z i) :=
      (he _).trans (gen_eval η z l hl hX ν)
    have h := expand_high η e' z hz he' (r := r) (x := σ x) hx
    simpa only [e', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using h

local notation "S" => PowerSeries B
local notation "PS" => MvPolynomial ι S
local notation "P₀" => specialFibrePoly H ι
local notation "K₀" => RingHom.ker (presentationMap H u)
local notation "E₀" => specialFibreEnvelope M K₀
local notation "E" => adamsEnvelope M K₀
local notation "j₀" => (Algebra.TensorProduct.includeLeft : P₀ →ₐ[B] P₀ ⊗[B] H)

private theorem constant_evaluation :
    (MvPolynomial.aeval (R := B) u).toRingHom.comp (MvPolynomial.map PowerSeries.constantCoeff) =
      presentationMap H u := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change MvPolynomial.aeval (R := B) u
        (MvPolynomial.map (PowerSeries.constantCoeff (R := B)) (MvPolynomial.C s)) = _
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, presentationMap, MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      change MvPolynomial.aeval (R := B) u
        (MvPolynomial.map (PowerSeries.constantCoeff (R := B)) (MvPolynomial.X (R := S) i)) = _
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
      exact (MvPolynomial.eval₂Hom_X' _ _ _).symm

private theorem reduce_poly :
    ∃ π : P₀ →ₐ[B] P, (∀ z, π (toSpecialFibrePoly H ι z) = MvPolynomial.map PowerSeries.constantCoeff z) ∧
      specialFibreIdeal K₀ ≤ RingHom.ker ((MvPolynomial.aeval u).comp π).toRingHom := by
  let v : PS →ₐ[B] P :=
    { MvPolynomial.map PowerSeries.constantCoeff with
      commutes' := fun b ↦ by
        change MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C (PowerSeries.C b)) = _
        rw [MvPolynomial.map_C, PowerSeries.constantCoeff_C]
        rfl }
  have hv : ∀ z ∈ Ideal.span {MvPolynomial.C (PowerSeries.X : S)}, v z = 0 := by
    apply show Ideal.span {MvPolynomial.C (PowerSeries.X : S)} ≤ RingHom.ker v.toRingHom from ?_
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C (PowerSeries.X : S)) = 0
    rw [MvPolynomial.map_C, PowerSeries.constantCoeff_X, map_zero]
  let π : P₀ →ₐ[B] P := Ideal.Quotient.liftₐ _ v hv
  refine ⟨π, fun _ ↦ rfl, ?_⟩
  have he := constant_evaluation (H := H) u
  rw [specialFibreIdeal, Ideal.map_le_iff_le_comap]
  exact fun x hx ↦ (DFunLike.congr_fun he x).trans hx

private theorem scalar_fraction (z : P₀) (n : ℕ) :
    algebraMap B (P₀ ⊗[B] H) (scalarFactorial M n) *
      ((z ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹) = (j₀ z) ^ n := by
  let j : H →ₐ[B] P₀ ⊗[B] H := Algebra.TensorProduct.includeRight
  rw [← j.commutes, ← map_pow]
  simp only [j, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ (scalarFactorial_map_ne_zero M n)]

private theorem special_taylor [Finite ι] [Algebra.Smooth B R] [Module.Flat B R]
    (hu : Function.Surjective (presentationMap H u)) (δ : RamifiedDividedPowers M U)
    (π : P₀ →ₐ[B] P)
    (hπ : specialFibreIdeal K₀ ≤ RingHom.ker ((MvPolynomial.aeval u).comp π).toRingHom) :
    ∃ b : E₀ →+* Y, (∀ p, b (polyToSpecialFibreEnvelope M K₀ p) = t (π p)) ∧
      (∀ r, ∀ x ∈ specialOrderIdeal M K₀ r, ξ (b x) ∈ MvPolynomial.idealOfVars ι Q ^ r) := by
  let j := (IsScalarTower.toAlgHom B Q W).comp ιH
  let v := (ξ).comp ((t).comp π)
  let h := Algebra.TensorProduct.lift v j (fun _ _ ↦ Commute.all _ _)
  have hh (x : P₀) : h (j₀ x) = v x := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hinj : Function.Injective ξ := expand_inj.comp (σ).injective
  have he (x : P₀ ⊗[B] H) (hx : x ∈ ramifiedPDEnvelope M (specialFibreIdeal K₀)) :
      h x ∈ (ξ).range := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ h x ∈ (ξ).range) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, n, _, rfl⟩
      have hmem : t (π f) ∈ U :=
        taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _ (gen_mem (M := M) i))
          (show π f ∈ RingHom.ker (MvPolynomial.aeval u).toRingHom from hπ hf)
      refine ⟨δ.dpow n (t (π f)), (coeff_unit (M := M) j n).mul_right_inj.mp ?_⟩
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← (ξ).commutes, ← map_mul,
        ← δ.pow_eq_scalarFactorial_mul_dpow hmem, (ξ).commutes, ← h.commutes, ← map_mul,
        scalar_fraction, map_pow, map_pow h, hh]
      rfl
    · intro p
      exact ⟨t (π p), (hh p).symm⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact mul_mem hx hy
  let ρ := specialFibreToRat M K₀
  have hd (x : E₀) : h (ρ x) ∈ (ξ).range := by
    apply he
    rw [← SetLike.mem_coe, ← divided_range M u (inferInstance : Algebra.Smooth B R) hu]
    exact ⟨x, rfl⟩
  let d := (h.toRingHom.comp ρ).codRestrict (ξ).range.toSubring hd
  let e := AlgEquiv.ofInjective ξ hinj
  let b := e.symm.toAlgHom.toRingHom.comp d
  have hb (x : E₀) : ξ (b x) = h (ρ x) := congrArg Subtype.val (e.apply_symm_apply (d x))
  refine ⟨b, fun x ↦ hinj ((hb _).trans ?_), fun r x hx ↦ ?_⟩
  · exact (congrArg h (DFunLike.congr_fun (specialFibreToRat_comp M K₀) x)).trans (hh x)
  rw [hb]
  have hle : (specialFibreIdeal K₀).map (j₀).toRingHom ≤
      (MvPolynomial.idealOfVars ι Q).comap h.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    have hz := expand_order (M := M) u (π p) (hπ hp)
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ((hh p).symm ▸ (show v p ∈ _ from hz)))
  have hmem : ρ x ∈ (specialFibreIdeal K₀ ^ r).map (j₀).toRingHom := hx
  have hm := Ideal.mem_map_of_mem h.toRingHom hmem
  rw [Ideal.map_pow, Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) _ hm

/-- The integral relation used to evaluate divided powers after reduction.
Writing the relation in E avoids division in the target T. -/
@[expose] def Respects {I : Ideal T} (η : RamifiedDividedPowers M I) (l : E →+* T) : Prop :=
  ∀ (n : ℕ) (z : PS), z ∈ K₀ → ∀ w w' : E,
    algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
      algebraMap PS _ z ^ n + algebraMap S _ PowerSeries.X * w' →
      l w = η.dpow n (l (algebraMap PS _ z))

private theorem map_relation {Z Z' : Type} [CommRing Z] [CommRing Z'] [Algebra S Z']
    [Algebra B Z] (b : Z' →+* Z)
    (h : ∀ s, b (algebraMap S _ s) = algebraMap B _ (PowerSeries.constantCoeff s))
    (n : ℕ) (z w w' : Z')
    (hw : algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
      z ^ n + algebraMap S _ PowerSeries.X * w') :
    algebraMap B Z (scalarFactorial M n) * b w = b z ^ n := by
  have he := congrArg b hw
  rwa [map_mul, h, PowerSeries.constantCoeff_C, map_add, map_mul, h,
    PowerSeries.constantCoeff_X, map_zero, zero_mul, add_zero, map_pow] at he

private theorem respects_of_flat [Module.Flat B R] (δ : RamifiedDividedPowers M U)
    (b : E →+* Y) (hb : ∀ z, b (algebraMap PS _ z) = t (MvPolynomial.map PowerSeries.constantCoeff z))
    : Respects u δ b := by
  intro n z hz w w' hw
  let j := (IsScalarTower.toAlgHom B Q W).comp ιH
  have hinj : Function.Injective ξ := expand_inj.comp (σ).injective
  have hz' : MvPolynomial.map PowerSeries.constantCoeff z ∈
      RingHom.ker (MvPolynomial.aeval (R := B) u).toRingHom := by
    rw [← (reduce_poly (H := H) u).choose_spec.1 z]
    exact (reduce_poly (H := H) u).choose_spec.2 (Ideal.mem_map_of_mem (toSpecialFibrePoly H ι) hz)
  have hmem : b (algebraMap PS _ z) ∈ U :=
    (hb z).symm ▸ taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _
      (gen_mem (M := M) i)) hz'
  have hbase (s : S) : b (algebraMap S _ s) = algebraMap B _ (PowerSeries.constantCoeff s) := by
    refine (hb (MvPolynomial.C s)).trans ?_
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
  apply hinj
  apply (coeff_unit (M := M) j n).mul_right_inj.mp
  have he := map_relation (M := M) b hbase n _ w w' hw
  rw [← (ξ).commutes, ← map_mul, ← map_mul, he, δ.pow_eq_scalarFactorial_mul_dpow hmem]

/-- Evaluate arbitrary coordinates that differ from a smooth section by elements
of the divided ideal. The factorial bound kills the whole Adams filtration. -/
theorem evaluate [Finite ι] [Algebra.Smooth B R] (hu : Function.Surjective (presentationMap H u))
    {I : Ideal T} (η : RamifiedDividedPowers M I) (r : ℕ+) (hr : η.factorialFiltration r.val = ⊥)
    (s : R →ₐ[B] T) (v : ι → T) (hv : ∀ i, v i - s (u i) ∈ I) :
    ∃ l : E →+* T, l.comp (algebraMap PS _) = presentationMap H v ∧
      hFactorialFiltration M K₀ (presentationMap_ker_mem_h (H := H) u) r.val ≤ RingHom.ker l ∧
      (∀ z, toSpecialFibreEnvelope M K₀ z ∈ (specialFactorialSystem M K₀).level r.val → l z = 0) ∧
      Respects u η l := by
  have : Module.Flat B R := Algebra.Smooth.flat B R
  have hflat : Module.Flat (A) (Y) := inferInstance
  obtain ⟨δ, ⟨hδ, _⟩, _⟩ :=
    RamifiedDividedPowers.existsUnique_extend_flat hflat (freeRamifiedDPAlgDpow M ι)
  let π := (reduce_poly (H := H) u).choose
  obtain ⟨b, hb, horder⟩ := special_taylor u hu δ π (reduce_poly (H := H) u).choose_spec.2
  let f := MvPolynomial.aeval (R := B) v
  obtain ⟨e, he, hdp, hfil⟩ := taylor_evaluation u η f s
    (fun i ↦ by rw [show f _ = v i from MvPolynomial.aeval_X _ _]; exact hv i) (δ := δ) hδ
  let ρ := toSpecialFibreEnvelope M K₀
  let a := b.comp ρ
  have ha (z) : a (algebraMap PS _ z) = t (MvPolynomial.map PowerSeries.constantCoeff z) :=
    (congrArg b (DFunLike.congr_fun (polyToSpecialFibreEnvelope_comp M K₀) z).symm).trans
      ((hb _).trans (congrArg t ((reduce_poly (H := H) u).choose_spec.1 z)))
  have base (d : B) : b (algebraMap B _ d) = algebraMap B _ d := by
    refine (ha (MvPolynomial.C (PowerSeries.C d))).trans ?_
    rw [MvPolynomial.map_C, PowerSeries.constantCoeff_C, MvPolynomial.aeval_C]
  have hk : ∀ z, ρ z ∈ (specialFactorialSystem M K₀).level r.val → e (a z) = 0 := by
    intro z hz'
    rw [specialFactorialSystem_level, Ideal.mem_span_singleton_mul] at hz'
    obtain ⟨y, hy, hy'⟩ := hz'
    change e (b (ρ z)) = 0
    rw [← hy', map_mul, base, map_mul, e.commutes]
    rw [← Ideal.mem_bot]
    rw [← hr, RamifiedDividedPowers.factorialFiltration, Ideal.mem_span_singleton_mul]
    exact ⟨_, hfil _ _ (horder _ _ hy), rfl⟩
  refine ⟨e.toRingHom.comp a, ?_, ?_, hk, ?_⟩
  · have ht (z) : e (a (algebraMap PS _ z)) = f (MvPolynomial.map PowerSeries.constantCoeff z) :=
      (congrArg e (ha z)).trans (DFunLike.congr_fun he _)
    exact RingHom.ext fun z ↦ (ht z).trans (DFunLike.congr_fun (constant_evaluation (H := H) v) z)
  · intro z hz
    have hc := (hFactorialFiltration_cofinal M (inferInstance : Algebra.Smooth B R) u hu r.val r.pos).2
    exact hk z (hc (Ideal.mem_map_of_mem _ hz))
  intro n z hz w w' hw
  have hmem : a (algebraMap PS _ z) ∈ U := by
    have hz' : π (toSpecialFibrePoly H ι z) ∈ RingHom.ker (MvPolynomial.aeval u).toRingHom :=
      (reduce_poly (H := H) u).choose_spec.2 (Ideal.mem_map_of_mem _ hz)
    rw [ha, ← (reduce_poly (H := H) u).choose_spec.1 z]
    exact taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _ (gen_mem (M := M) i)) hz'
  exact (congrArg e (respects_of_flat u δ a ha n z hz w w' hw)).trans
    (hdp.2 n _ hmem)

local notation "ρ" => toSpecialFibreEnvelope M K₀
local notation "λ₀" => RingHom.comp (specialFibreToRat M K₀) (ρ)

private theorem rat_poly (z : PS) :
    λ₀ (algebraMap PS _ z) = j₀ (toSpecialFibrePoly H ι z) := by
  change specialFibreToRat M K₀ (ρ (algebraMap PS _ z)) = _
  rw [← RingHom.comp_apply ρ, ← polyToSpecialFibreEnvelope_comp,
    RingHom.comp_apply, ← RingHom.comp_apply (specialFibreToRat M K₀), specialFibreToRat_comp]
  rfl

private theorem rat_constant (d : B) :
    λ₀ (algebraMap S _ (PowerSeries.C d)) = algebraMap B (P₀ ⊗[B] H) d :=
  (rat_poly u (MvPolynomial.C (PowerSeries.C d))).trans ((j₀).commutes d)

private theorem rat_divisible [Finite ι] [Algebra.Smooth B R]
    (hu : Function.Surjective (presentationMap H u)) (x y : E) (h : λ₀ x = λ₀ y) :
    ∃ w : E, x = y + algebraMap S _ PowerSeries.X * w := by
  have e : ρ x = ρ y :=
    specialFibreToRat_injective M (inferInstance : Algebra.Smooth B R) u hu h
  have hm : x-y ∈ Ideal.span {algebraMap S (E) PowerSeries.X} :=
    Ideal.Quotient.eq.mp e
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨w, sub_eq_iff_eq_add'.mp hw⟩

/-- Lift a divided generator and its power relation from the rational image. -/
theorem generator_relation [Finite ι] [Algebra.Smooth B R]
    (hu : Function.Surjective (presentationMap H u)) (z : PS) (hz : z ∈ K₀)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ w w' : E, λ₀ w = (toSpecialFibrePoly H ι z ^ n) ⊗ₜ[B]
        (algebraMap B H (scalarFactorial M n))⁻¹ ∧
      algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
        algebraMap PS _ z ^ n + algebraMap S _ PowerSeries.X * w' := by
  let a := (toSpecialFibrePoly H ι z ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹
  have ha : a ∈ ramifiedPDEnvelope M (specialFibreIdeal K₀) :=
    Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ hz, n, hn, rfl⟩
  rw [← SetLike.mem_coe, ← divided_range M u (inferInstance : Algebra.Smooth B R) hu] at ha
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, rfl⟩ := (show Function.Surjective (ρ) from Ideal.Quotient.mk_surjective) v
  have hw : λ₀ w = a := hv
  have hrel : λ₀ (algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w) =
      λ₀ (algebraMap PS _ z ^ n) := by
    rw [map_mul, rat_constant, hw, map_pow, rat_poly]
    exact scalar_fraction _ _
  obtain ⟨w', hw'⟩ := rat_divisible u hu _ _ hrel
  exact ⟨w, w', hw, hw'⟩

/-- Induction modulo h, with polynomial and divided generators. -/
theorem envelope_induction [Finite ι] [Algebra.Smooth B R]
    (hu : Function.Surjective (presentationMap H u)) {C : E → Prop}
    (poly : ∀ z, C (algebraMap PS _ z))
    (gen : ∀ n, 1 ≤ n → ∀ z ∈ K₀, ∀ w w' : E,
      algebraMap S _ (PowerSeries.C (scalarFactorial M n)) * w =
        algebraMap PS _ z ^ n + algebraMap S _ PowerSeries.X * w' → C w)
    (add : ∀ x y, C x → C y → C (x+y)) (mul : ∀ x y, C x → C y → C (x*y))
    (mod_h : ∀ x y, C x → C (x + algebraMap S _ PowerSeries.X * y)) (x : E) : C x := by
  let good (a : P₀ ⊗[B] H) := ∃ z : E, λ₀ z = a ∧ C z
  have all (a) (ha : a ∈ ramifiedPDEnvelope M (specialFibreIdeal K₀)) : good a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨p, hp, n, hn, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective (toSpecialFibrePoly H ι)
        Ideal.Quotient.mk_surjective).mp hp
      obtain ⟨w, w', hw, hw'⟩ := generator_relation (M := M) u hu z hz n hn
      exact ⟨w, hw, gen n hn z hz w w' hw'⟩
    | algebraMap p =>
      obtain ⟨z, rfl⟩ := (show Function.Surjective (toSpecialFibrePoly H ι) from
        Ideal.Quotient.mk_surjective) p
      exact ⟨_, rat_poly u z, poly z⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, rfl, hx⟩ := ha
      obtain ⟨y, rfl, hy⟩ := hb
      exact ⟨x+y, (λ₀).map_add' _ _,
        add x y hx hy⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, rfl, hx⟩ := ha
      obtain ⟨y, rfl, hy⟩ := hb
      exact ⟨x*y, map_mul _ _ _, mul x y hx hy⟩
  have hm : λ₀ x ∈ ramifiedPDEnvelope M (specialFibreIdeal K₀) := by
    rw [← SetLike.mem_coe, ← divided_range M u (inferInstance : Algebra.Smooth B R) hu]
    exact ⟨_, rfl⟩
  obtain ⟨z, hz, h⟩ := all _ hm
  obtain ⟨w, hw⟩ := rat_divisible u hu _ _ hz.symm
  exact hw.symm ▸ mod_h z w h

/-- Uniqueness on coordinates. A rational divided generator can be lifted to
the integral envelope, and its power relation then holds modulo h. -/
theorem ext [Finite ι] [Algebra.Smooth B R] (hu : Function.Surjective (presentationMap H u))
    {I : Ideal T} (η : RamifiedDividedPowers M I)
    (f g : E →+* T) (hf : Respects u η f) (hg : Respects u η g)
    (he : ∀ p, f (algebraMap PS _ p) = g (algebraMap PS _ p))
    (h0 : f (algebraMap S _ PowerSeries.X) = 0) : f = g := by
  have hg0 : g (algebraMap S _ PowerSeries.X) = 0 :=
    (he (MvPolynomial.C PowerSeries.X)).symm.trans h0
  apply RingHom.ext
  refine envelope_induction u hu (C := fun x ↦ f x = g x) he ?_ ?_ ?_ ?_
  · intro n _ z hz w w' hw'
    exact (hf n z hz w w' hw').trans
      ((congrArg (η.dpow n) (he z)).trans (hg n z hz w w' hw').symm)
  · intro x y hx hy
    exact (f.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g.map_add' x y).symm)
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]
  intro z w h
  refine (f.map_add' _ _).trans ((congrArg₂ (· + ·) h ?_).trans (g.map_add' _ _).symm)
  change f (algebraMap S _ PowerSeries.X * w) = g (algebraMap S _ PowerSeries.X * w)
  rw [map_mul, map_mul, h0, hg0, zero_mul, zero_mul]

end Masullo.ADIII.LTCrystals.Taylor
