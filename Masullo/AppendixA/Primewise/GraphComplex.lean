module

public import Masullo.AppendixA.Primewise.Flatness
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Masullo.AppendixA.Primewise.GraphComplex_Imports

/-! Complete, Appendix A.

ADI v1, §4.1.2, p. 42: Definition 4.1.7, Example 4.1.1 and Lemma 4.1.8.

The Jackson operators on the polynomial ambient and on the coefficient envelope, their
descent to `E_{p,m}` and `E_p`, the completed Aomoto–Jackson complexes `J_{p,m}(P, I)` and
`J_p(P, I)`, the specialization at `h = 0`, and the diagonal example at `p = 2`. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ

local instance instPrimeFactSec4d (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The specialization `q ↦ 1` of `S = ℤ[q]` into `ℚ`, used by the private helpers below. -/
local notation "sec4d_ev" => (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1 : S →+* ℚ)

section Sec4dHelpers

private theorem sec4d_cancel {A : Type*} [CommRing A] [IsDomain A] (M : Submonoid A)
    {a : A} (ha : a ≠ 0) {x y : Localization M}
    (hxy : algebraMap A (Localization M) a * x = algebraMap A (Localization M) a * y) : x = y := by
  by_cases h0 : (0 : A) ∈ M
  · have : Unique (Localization M) := IsLocalization.uniqueOfZeroMem h0
    exact Subsingleton.elim _ _
  · have hM : M ≤ nonZeroDivisors A := fun m hm =>
      mem_nonZeroDivisors_of_ne_zero (fun h => h0 (h ▸ hm))
    have := IsLocalization.isDomain_localization hM
    have hne : algebraMap A (Localization M) a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective _ hM)).mpr ha
    exact mul_left_cancel₀ hne hxy

private theorem sec4d_primeToDenoms_le (p : Nat.Primes) : primeToDenoms p ≤ nonZeroDivisors S := by
  rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
  intro n hn
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
  rintro rfl
  exact hn (dvd_zero _)

private theorem sec4d_isDomain_Sp (p : Nat.Primes) : IsDomain (Sp p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := primeToDenoms p) (Sp p) (sec4d_primeToDenoms_le p)

private theorem sec4d_algebraMap_Sp_injective (p : Nat.Primes) :
    Function.Injective (algebraMap S (Sp p)) :=
  IsLocalization.injective _ (sec4d_primeToDenoms_le p)


private theorem sec4d_adams_iterate {P : Type*} [CommRing P] [Algebra S P] (L : ADII.Ambient P)
    (p : Nat.Primes) (j : ℕ) (t : S) : (L.lambda.adams p.val)^[j] (algebraMap S P t) =
      algebraMap S P (t.comp (Polynomial.X ^ (p.val ^ j))) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← L.special.coe_adamsRingHom p.property.ne_zero]
    have hc : ((L.special.adamsRingHom p.property.ne_zero).comp (algebraMap S P)) =
        (algebraMap S P).comp (Polynomial.compRingHom (Polynomial.X ^ p.val)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp [L.special.coe_adamsRingHom, L.adams_q p.val p.property.ne_zero]
    have h2 := RingHom.congr_fun hc (t.comp (Polynomial.X ^ (p.val ^ j)))
    simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply] at h2
    rw [h2, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, pow_succ, mul_comm]

private theorem sec4d_ev_qInt (p : Nat.Primes) (j : ℕ) :
    sec4d_ev ((qInt p.val).comp (Polynomial.X ^ (p.val ^ j))) = p.val := by
  simp [ADII.qInt_eq_sum, map_sum]

/-- Every denominator is the image of a polynomial in `q` whose value at `q = 1` is nonzero. -/
private theorem sec4d_denoms_le {P : Type*} [CommRing P] [Algebra S P] (L : ADII.Ambient P)
    (p : Nat.Primes) (s : P) (hs : s ∈ L.denoms p) :
    ∃ t : S, algebraMap S P t = s ∧ sec4d_ev t ≠ 0 := by
  let T : Submonoid P :=
    { carrier := {s | ∃ t : S, algebraMap S P t = s ∧ sec4d_ev t ≠ 0}
      one_mem' := ⟨1, map_one _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, map_mul _ _ _, by rw [map_mul]; exact mul_ne_zero ha hb⟩ }
  have : L.denoms p ≤ T := by
    refine sup_le ?_ ?_
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨(n : S), by simp, ?_⟩
      rw [map_intCast, ne_eq, Int.cast_eq_zero]
      exact nonZeroDivisors.ne_zero hn
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨_, (sec4d_adams_iterate L p j _).symm, ?_⟩
      rw [sec4d_ev_qInt]
      exact_mod_cast p.property.ne_zero
  exact this hs

/-- An additive endomorphism preserving every level of a tower acts on its limit, residue by
residue. -/
private theorem sec4d_exists_limitMap {R : Type*} [CommRing R] (F : System R) (f : R →+ R)
    (hf : ∀ n y, y ∈ F.level n → f y ∈ F.level n) :
    ∃ g : F.limit →+ F.limit, ∀ (x : F.limit) n (y : R),
      x.val n = Ideal.Quotient.mk _ y → (g x).val n = Ideal.Quotient.mk _ (f y) := by
  have wd : ∀ n (y y' : R), Ideal.Quotient.mk (F.level n) y = Ideal.Quotient.mk _ y' →
      Ideal.Quotient.mk (F.level n) (f y) = Ideal.Quotient.mk _ (f y') := by
    intro n y y' hyy
    rw [Ideal.Quotient.eq] at hyy ⊢
    rw [← map_sub]
    exact hf n _ hyy
  choose lift hlift using fun (x : F.limit) n ↦ Ideal.Quotient.mk_surjective (x.val n)
  have mem : ∀ x : F.limit, (fun n ↦ Ideal.Quotient.mk (F.level n) (f (lift x n))) ∈ F.limit := by
    intro x
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [System.step, Ideal.Quotient.factor_mk]
    apply wd
    rw [hlift, ← F.compat x (Nat.le_succ n), ← hlift x (n + 1), Ideal.Quotient.factor_mk]
  refine ⟨{ toFun := fun x ↦ ⟨_, mem x⟩, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · refine Subtype.ext (funext fun n ↦ ?_)
    refine (wd n _ 0 ?_).trans ?_
    · rw [hlift, map_zero]
      rfl
    · rw [map_zero, map_zero]
      rfl
  · intro x x'
    refine Subtype.ext (funext fun n ↦ ?_)
    refine (wd n _ (lift x n + lift x' n) ?_).trans ?_
    · rw [hlift, map_add, hlift, hlift]
      rfl
    · rw [map_add, map_add]
      rfl
  · intro x n y hy
    exact wd n _ _ (by rw [hlift, hy])

/-- A vanishing degree-zero differential of a one-variable Jackson complex kills the operator. -/
private theorem sec4d_jacksonComplex_d_zero {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin 1 → A →ₗ[S] A) (comm : ∀ i j, Function.Commute (D i) (D j))
    (h0 : (ADII.jacksonComplex D comm).d 0 1 = 0) (x : A) : D 0 x = 0 := by
  have e := CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin 1) → A))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) 0
  have h0' : CochainComplex.of.d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin 1) → A))
      (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) 0 (0 + 1) = 0 :=
    h0
  rw [e] at h0'
  have h1 := congrArg ModuleCat.Hom.hom h0'
  rw [ModuleCat.hom_ofHom, ModuleCat.hom_zero] at h1
  have h2 := congrFun (LinearMap.congr_fun h1 (fun _ ↦ x))
    (OrderEmbedding.ofStrictMono id strictMono_id)
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero,
    one_smul, OrderEmbedding.coe_ofStrictMono, id_eq] at h2
  exact h2

/-- The binomial expansion of `(b + Y z)ᵖ` for `p = n + 2` prime, with the middle terms divided
by `p` (the integrality used in display (4.1.13)). -/
private theorem sec4d_add_pow {R : Type*} [CommRing R] (n : ℕ) (hp : (n + 2).Prime) (b Y z : R) :
    (b + Y * z) ^ (n + 2) = b ^ (n + 2) + (Y * z) ^ (n + 2) +
      ((n + 2 : ℕ) : R) * Y * ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : R) * b ^ (k + 1) * Y ^ (n - k) *
          z ^ (n + 1 - k) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      b ^ (k + 1) * (Y * z) ^ (n + 2 - (k + 1)) * (Nat.choose (n + 2) (k + 1) : R) =
        ((n + 2 : ℕ) : R) * Y * (((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : R) * b ^ (k + 1) *
          Y ^ (n - k) * z ^ (n + 1 - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdvd : (n + 2) ∣ Nat.choose (n + 2) (k + 1) :=
      Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k) (by omega)
    have hc : (Nat.choose (n + 2) (k + 1) : R) =
        ((n + 2 : ℕ) : R) * ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : R) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have he1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have he2 : n + 1 - k = (n - k) + 1 := by omega
    rw [hc, he1, he2, mul_pow, pow_succ Y]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    one_mul, Nat.sub_self]
  ring

/-- Display (4.1.1) modulo `p`: `p · c = [p]_q − h^{p−1}` for the integral polynomial `c`. -/
private theorem sec4d_cS_spec (n : ℕ) (hp : (n + 2).Prime) :
    ((n + 2 : ℕ) : S) * (∑ k ∈ Finset.range (n + 1),
      ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : S) * h ^ k) = qInt (n + 2) - h ^ (n + 1) := by
  have hh0 : (h : S) ≠ 0 := by simpa [ADII.h] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  refine mul_left_cancel₀ hh0 ?_
  have E := sec4d_add_pow n hp h 1 1
  simp only [one_pow, mul_one] at E
  have hs : ∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : S) * h ^ (k + 1) =
      h * ∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : S) * h ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have G : h * qInt (n + 2) = (h + 1) ^ (n + 2) - 1 := by
    rw [ADII.qInt_eq_sum, ADII.h, sub_add_cancel, mul_geom_sum]
  rw [hs] at E
  linear_combination -E - G

end Sec4dHelpers

/-! ### Definition 4.1.7: the Jackson operators and the completed Aomoto–Jackson complex -/

section Jackson

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "Ploc[" e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)

variable {e : ℕ}

/-- Paper: Complete Definition A.4.1.7, p. 508. The scaling `αᵢ` multiplies `xᵢ` by `q` and fixes the other
variables and the base `S_(p)`. -/
@[expose] def scaling (i : Fin e) : Pₚ[e] →ₐ[Sp p] Pₚ[e] :=
  MvPolynomial.aeval fun j ↦ if j = i then algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j
    else MvPolynomial.X j

section Sec4dScaling

private theorem sec4d_scaling_algebraMap (i : Fin e) (t : S) :
    scaling p i (algebraMap S Pₚ[e] t) = algebraMap S Pₚ[e] t := by
  rw [IsScalarTower.algebraMap_apply S (Sp p) Pₚ[e], AlgHom.commutes]

private theorem sec4d_scaling_X (i j : Fin e) :
    scaling p i (MvPolynomial.X j) =
      if j = i then algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j else MvPolynomial.X j := by
  rw [scaling, MvPolynomial.aeval_X]

private theorem sec4d_algebraMap_h :
    algebraMap S Pₚ[e] h = algebraMap S Pₚ[e] Polynomial.X - 1 := by
  rw [ADII.h, map_sub, map_one]

private theorem sec4d_dvd_scaling (i : Fin e) (b : Pₚ[e]) :
    algebraMap S Pₚ[e] h * MvPolynomial.X i ∣ scaling p i b - b := by
  induction b using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]; exact dvd_zero _
  | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
  | mul_X b j ih =>
    obtain ⟨c, hc⟩ := ih
    rw [map_mul, sec4d_scaling_X]
    split_ifs with hj
    · subst hj
      refine ⟨algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j * c + b, ?_⟩
      linear_combination (algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j) * hc -
        (MvPolynomial.X j * b) * sec4d_algebraMap_h p
    · exact ⟨c * MvPolynomial.X j, by linear_combination (MvPolynomial.X j) * hc⟩

private theorem sec4d_hX_ne_zero (i : Fin e) :
    algebraMap S Pₚ[e] h * MvPolynomial.X i ≠ 0 := by
  have := sec4d_isDomain_Sp p
  refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
  rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
    map_eq_zero_iff _ (sec4d_algebraMap_Sp_injective p)]
  simpa [ADII.h] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

end Sec4dScaling

/-- Paper: Complete Definition A.4.1.7, p. 508. The scaling fixes the denominators of `P_loc`, which are
integers and polynomials in `q`. -/
theorem denoms_le_comap_scaling (i : Fin e) :
    (toricAmbient p e).denoms p ≤ ((toricAmbient p e).denoms p).comap (scaling p i) := by
  intro s hs
  obtain ⟨t, rfl, -⟩ := sec4d_denoms_le _ p s hs
  rw [Submonoid.mem_comap, sec4d_scaling_algebraMap]
  exact hs

/-- Paper: Complete Definition A.4.1.7, p. 508. The scaling `αᵢ` on the ambient ring `P_loc`. -/
@[expose] def locScaling (i : Fin e) : Ploc[e] →+* Ploc[e] :=
  IsLocalization.map (M := (toricAmbient p e).denoms p) (T := (toricAmbient p e).denoms p) _
    (scaling p i).toRingHom (denoms_le_comap_scaling p i)

section Sec4dLocScaling

private theorem sec4d_locScaling_algebraMap (i : Fin e) (b : Pₚ[e]) :
    locScaling p i (algebraMap Pₚ[e] Ploc[e] b) = algebraMap Pₚ[e] Ploc[e] (scaling p i b) :=
  IsLocalization.map_eq _ _

private theorem sec4d_ploc_cancel (a : Pₚ[e]) (ha : a ≠ 0) {x y : Ploc[e]}
    (hxy : algebraMap Pₚ[e] Ploc[e] a * x = algebraMap Pₚ[e] Ploc[e] a * y) : x = y := by
  have := sec4d_isDomain_Sp p
  exact sec4d_cancel _ ha hxy

private theorem sec4d_scaling_hX (i j : Fin e) (hij : i ≠ j) :
    scaling p i (algebraMap S Pₚ[e] h * MvPolynomial.X j) =
      algebraMap S Pₚ[e] h * MvPolynomial.X j := by
  simp only [map_mul, sec4d_scaling_algebraMap, sec4d_scaling_X, Ne.symm hij, ↓reduceIte]

private theorem sec4d_scaling_comm (i j : Fin e) :
    (scaling p i).comp (scaling p j) = (scaling p j).comp (scaling p i) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, sec4d_scaling_X, apply_ite (scaling p i), apply_ite (scaling p j),
    map_mul, sec4d_scaling_algebraMap]
  split_ifs <;> subst_vars <;> ring

private theorem sec4d_locScaling_comm (i j : Fin e) (x : Ploc[e]) :
    locScaling p i (locScaling p j x) = locScaling p j (locScaling p i x) := by
  have hc : (locScaling p i).comp (locScaling p j) = (locScaling p j).comp (locScaling p i) := by
    refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun b ↦ ?_)
    simp only [RingHom.comp_apply, sec4d_locScaling_algebraMap]
    rw [← AlgHom.comp_apply, sec4d_scaling_comm, AlgHom.comp_apply]
  exact RingHom.congr_fun hc x

end Sec4dLocScaling

/-- Paper: Complete Definition A.4.1.7, p. 508, display (ADI 4.1.11). In the polynomial ambient the quotient
`∇ᵢb = (αᵢ(b) − b)/(h xᵢ)` is a polynomial, and it is unique. -/
theorem exists_polyJackson (i : Fin e) :
    ∃! D : Pₚ[e] →ₗ[Sp p] Pₚ[e], ∀ b,
      algebraMap S Pₚ[e] h * MvPolynomial.X i * D b = scaling p i b - b := by
  have := sec4d_isDomain_Sp p
  have hne := sec4d_hX_ne_zero p i
  choose D hD using fun b ↦ sec4d_dvd_scaling p i b
  refine ⟨{ toFun := D, map_add' := ?_, map_smul' := ?_ }, fun b ↦ (hD b).symm, ?_⟩
  · intro a b
    refine mul_left_cancel₀ hne ?_
    rw [mul_add, ← hD, ← hD, ← hD, map_add]
    ring
  · intro c b
    refine mul_left_cancel₀ hne ?_
    rw [RingHom.id_apply, mul_smul_comm, ← hD, ← hD, map_smul, smul_sub]
  · intro D' hD'
    exact LinearMap.ext fun b ↦ mul_left_cancel₀ hne ((hD' b).trans (hD b))

/-- Paper: Complete Definition A.4.1.7, p. 508. The Jackson operator `∇ᵢ` on the polynomial ambient. -/
def polyJackson (i : Fin e) : Pₚ[e] →ₗ[Sp p] Pₚ[e] := (exists_polyJackson p i).exists.choose

/-- Paper: Complete Definition A.4.1.7, p. 508. The defining divided-difference equation on `P`. -/
theorem polyJackson_spec (i : Fin e) (b : Pₚ[e]) :
    algebraMap S Pₚ[e] h * MvPolynomial.X i * polyJackson p i b = scaling p i b - b :=
  (exists_polyJackson p i).exists.choose_spec b

variable (I : Ideal (MvPolynomial (Fin e) (Sp p)))

section Sec4dDelta

local notation "ψₚ" =>
  TauCeti.PreLambdaStructure.IsSpecial.adamsRingHom (ADII.Ambient.special (toricAmbient p e))
    (Nat.Prime.ne_zero (Subtype.property p))

private theorem sec4d_p_mul_delta (x : Ploc[e]) :
    (p.val : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta x =
      (toricAmbient p e).localizationFrobenius p x - x ^ p.val := by
  let := (toricAmbient p e).localizationDelta p
  have h1 := DeltaRing.frobenius_sub_pow (p := p.val) x
  have h2 : DeltaRing.frobenius p.val Ploc[e] = (toricAmbient p e).localizationFrobenius p :=
    DeltaRing.frobenius_ofFrobeniusLift _ _ _
  rw [h2] at h1
  exact h1.symm

private theorem sec4d_frob_algebraMap (a : Pₚ[e]) :
    (toricAmbient p e).localizationFrobenius p (algebraMap Pₚ[e] Ploc[e] a) =
      algebraMap Pₚ[e] Ploc[e] ((toricAmbient p e).special.adamsRingHom p.property.ne_zero a) := by
  rw [ADII.Ambient.localizationFrobenius]
  erw [IsLocalization.map_eq]
  rw [ADII.Ambient.frobenius_deltaRing, (toricAmbient p e).special.coe_adamsRingHom]

private theorem sec4d_adamsHom_algebraMap (t : S) :
    ψₚ (algebraMap S Pₚ[e] t) =
      algebraMap S Pₚ[e] (t.comp (Polynomial.X ^ p.val)) := by
  rw [(toricAmbient p e).special.coe_adamsRingHom, ← Function.iterate_one
    ((toricAmbient p e).lambda.adams p.val), sec4d_adams_iterate, pow_one]

private theorem sec4d_adamsHom_X (i : Fin e) :
    ψₚ (MvPolynomial.X i) =
      MvPolynomial.X i ^ p.val := by
  rw [(toricAmbient p e).special.coe_adamsRingHom]
  exact (toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero

private theorem sec4d_adamsHom_h :
    ψₚ (algebraMap S Pₚ[e] h) =
      algebraMap S Pₚ[e] h * algebraMap S Pₚ[e] (qInt p.val) := by
  rw [sec4d_adamsHom_algebraMap, ← map_mul]
  congr 1
  simp only [ADII.h, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
  rw [ADII.qInt_eq_sum, mul_geom_sum]

private theorem sec4d_adamsHom_scaling (i : Fin e) (a : Pₚ[e]) :
    scaling p i ((toricAmbient p e).special.adamsRingHom p.property.ne_zero a) =
      ψₚ (scaling p i a) := by
  have hc : RingHom.comp (scaling p i).toRingHom ψₚ = RingHom.comp ψₚ (scaling p i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · have hF : (RingHom.comp (scaling p i).toRingHom ψₚ).comp MvPolynomial.C =
          (RingHom.comp ψₚ (scaling p i).toRingHom).comp MvPolynomial.C := by
        refine IsLocalization.ringHom_ext (primeToDenoms p) (RingHom.ext fun t ↦ ?_)
        simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, sec4d_scaling_algebraMap, sec4d_adamsHom_algebraMap]
      exact RingHom.congr_fun hF r
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        sec4d_adamsHom_X, map_pow, sec4d_scaling_X, apply_ite, map_mul, sec4d_adamsHom_algebraMap,
        Polynomial.X_comp]
      split_ifs <;> ring
  exact RingHom.congr_fun hc a

private theorem sec4d_locScaling_frob (i : Fin e) (x : Ploc[e]) :
    locScaling p i ((toricAmbient p e).localizationFrobenius p x) =
      (toricAmbient p e).localizationFrobenius p (locScaling p i x) := by
  have hc : (locScaling p i).comp ((toricAmbient p e).localizationFrobenius p) =
      ((toricAmbient p e).localizationFrobenius p).comp (locScaling p i) := by
    refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun b ↦ ?_)
    simp only [RingHom.comp_apply, sec4d_locScaling_algebraMap, sec4d_frob_algebraMap,
      sec4d_adamsHom_scaling]
  exact RingHom.congr_fun hc x

private theorem sec4d_algebraMap_S_ne_zero {t : S} (ht : t ≠ 0) : algebraMap S Pₚ[e] t ≠ 0 := by
  rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
    map_eq_zero_iff _ (sec4d_algebraMap_Sp_injective p)]
  exact ht

private theorem sec4d_qInt_ne_zero : algebraMap S Pₚ[e] (qInt p.val) ≠ 0 := by
  refine sec4d_algebraMap_S_ne_zero p fun h0 ↦ ?_
  have := sec4d_ev_qInt p 0
  rw [pow_zero, pow_one, Polynomial.comp_X, h0, map_zero] at this
  exact (Nat.cast_ne_zero.mpr p.property.ne_zero) this.symm

/-- Lemma 4.1.8, first generators: `∇ᵢ(φ(f)/d) = xᵢ^{p−1} φ(∇ᵢ f)`. -/
private theorem sec4d_fraction_step (i : Fin e) (x : Pₚ[e]) :
    algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) *
        algebraMap Pₚ[e] Ploc[e] (MvPolynomial.X i ^ (p.val - 1) *
          ψₚ (polyJackson p i x)) =
      locScaling p i ((toricAmbient p e).fraction p x) - (toricAmbient p e).fraction p x := by
  have := sec4d_isDomain_Sp p
  refine sec4d_ploc_cancel p _ (sec4d_qInt_ne_zero p) ?_
  have hfrac : algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val)) *
      (toricAmbient p e).fraction p x = algebraMap Pₚ[e] Ploc[e] (ψₚ x) := by
    rw [ADII.Ambient.fraction, Localization.mk_eq_mk'_apply,
      (toricAmbient p e).special.coe_adamsRingHom]
    exact IsLocalization.mk'_spec' Ploc[e] _ _
  have e1 : algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val)) *
      locScaling p i ((toricAmbient p e).fraction p x) =
        locScaling p i (algebraMap Pₚ[e] Ploc[e] (ψₚ x)) := by
    rw [← hfrac, map_mul (locScaling p i), sec4d_locScaling_algebraMap, sec4d_scaling_algebraMap]
  rw [mul_sub, e1, hfrac, sec4d_locScaling_algebraMap, ← map_sub, ← map_mul, ← map_mul,
    sec4d_adamsHom_scaling, ← map_sub, ← polyJackson_spec, map_mul ψₚ, map_mul ψₚ, sec4d_adamsHom_h,
    sec4d_adamsHom_X, ← mul_pow_sub_one p.property.ne_zero (MvPolynomial.X i)]
  ring_nf

/-- Lemma 4.1.8, display (4.1.13): if `h xᵢ z = αᵢ b − b` then the Jackson derivative of `δb` is
`d xᵢ^{p−1} δz + xᵢ^{p−1} c zᵖ − Σ_{0<j<p} (1/p) C(p,j) bʲ (h xᵢ)^{p−1−j} z^{p−j}` with
`p c = d − h^{p−1}`. -/
private theorem sec4d_delta_step (i : Fin e) (b z : Ploc[e])
    (hz : algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * z =
      locScaling p i b - b)
    (n : ℕ) (hn : p.val = n + 2) :
    algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) *
      (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val) * MvPolynomial.X i ^ (n + 1)) *
          ((toricAmbient p e).localizationDelta p).delta z +
        algebraMap Pₚ[e] Ploc[e] (MvPolynomial.X i ^ (n + 1) * algebraMap S Pₚ[e]
          (∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : S) * h ^ k)) *
          z ^ (n + 2) -
        ∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) / (n + 2) : ℕ) : Ploc[e]) *
          b ^ (k + 1) * algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) ^ (n - k) *
          z ^ (n + 1 - k)) =
      locScaling p i (((toricAmbient p e).localizationDelta p).delta b) -
        ((toricAmbient p e).localizationDelta p).delta b := by
  have hp2 : (n + 2).Prime := hn ▸ p.property
  have := sec4d_isDomain_Sp p
  have hp0 : (p.val : Pₚ[e]) ≠ 0 := by
    rw [← map_natCast (algebraMap S Pₚ[e])]
    exact sec4d_algebraMap_S_ne_zero p (Nat.cast_ne_zero.mpr p.property.ne_zero)
  refine sec4d_ploc_cancel p _ hp0 ?_
  rw [map_natCast]
  have eR : (p.val : Ploc[e]) * (locScaling p i (((toricAmbient p e).localizationDelta p).delta b) -
      ((toricAmbient p e).localizationDelta p).delta b) =
      (toricAmbient p e).localizationFrobenius p (locScaling p i b) - (locScaling p i b) ^ p.val -
        ((toricAmbient p e).localizationFrobenius p b - b ^ p.val) := by
    have e0 : (p.val : Ploc[e]) * locScaling p i (((toricAmbient p e).localizationDelta p).delta b) =
        locScaling p i ((p.val : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta b) := by
      rw [map_mul, map_natCast]
    rw [mul_sub, e0, sec4d_p_mul_delta, map_sub, map_pow, sec4d_locScaling_frob]
  have hαb : locScaling p i b =
      b + algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * z := by
    rw [hz]
    ring
  have hΦY : (toricAmbient p e).localizationFrobenius p
      (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i)) =
      algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h) *
        algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val)) *
        algebraMap Pₚ[e] Ploc[e] (MvPolynomial.X i) ^ p.val := by
    rw [sec4d_frob_algebraMap, map_mul (ψₚ), sec4d_adamsHom_h, sec4d_adamsHom_X, map_mul, map_mul,
      map_pow]
  have hΦz : (toricAmbient p e).localizationFrobenius p z =
      z ^ p.val + (p.val : Ploc[e]) * ((toricAmbient p e).localizationDelta p).delta z := by
    rw [sec4d_p_mul_delta]
    ring
  have E1 := sec4d_add_pow n hp2 b
    (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i)) z
  have E2 := congrArg (fun t ↦ algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] t)) (sec4d_cS_spec n hp2)
  simp only [map_mul, map_sub, map_pow, map_natCast] at E2
  rw [eR, hαb, map_add, map_mul ((toricAmbient p e).localizationFrobenius p), hΦY, hΦz]
  generalize ((toricAmbient p e).localizationDelta p).delta z = dz
  generalize (toricAmbient p e).localizationFrobenius p b = Φb
  rw [hn]
  simp only [map_mul, map_pow] at E1 ⊢
  linear_combination E1 +
    (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h) *
      algebraMap Pₚ[e] Ploc[e] (MvPolynomial.X i) ^ (n + 2) * z ^ (n + 2)) * E2

end Sec4dDelta

section Sec4dKey

/-- Lemma 4.1.8: every element of `E^alg(P, I)` has its Jackson quotient in `E^alg(P, I)`; by
induction over the generators, using the twisted product rule, the first generators, and
display (4.1.13) for `δ`. -/
private theorem sec4d_key (i : Fin e) (b : Ploc[e]) (hb : b ∈ envelopeAlg p I) :
    ∃ z ∈ envelopeAlg p I,
      algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * z = locScaling p i b - b := by
  obtain ⟨n, hn⟩ : ∃ n, p.val = n + 2 := ⟨p.val - 2, by have := p.property.two_le; omega⟩
  have hY : algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) ∈ envelopeAlg p I :=
    Subalgebra.algebraMap_mem _ _
  rw [envelopeAlg_eq_adjoin] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, j, rfl⟩ := hx
    induction j with
    | zero => exact ⟨_, Subalgebra.algebraMap_mem _ _, sec4d_fraction_step p i f⟩
    | succ j ih =>
      obtain ⟨z, hzE, hz⟩ := ih
      have hbE : ((toricAmbient p e).localizationDelta p).delta^[j]
          ((toricAmbient p e).fraction p f) ∈ envelopeAlg p I :=
        Algebra.subset_adjoin ⟨f, hf, j, rfl⟩
      rw [Function.iterate_succ_apply']
      refine ⟨_, ?_, sec4d_delta_step p i _ z hz n hn⟩
      refine sub_mem (add_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
        (delta_mem_envelopeAlg p I z hzE)) (mul_mem (Subalgebra.algebraMap_mem _ _)
          (pow_mem hzE _))) (Subalgebra.sum_mem _ fun k _ ↦ ?_)
      exact mul_mem (mul_mem (mul_mem (natCast_mem _ _) (pow_mem hbE _)) (pow_mem hY _))
        (pow_mem hzE _)
  | algebraMap r =>
    refine ⟨algebraMap Pₚ[e] Ploc[e] (polyJackson p i r), Subalgebra.algebraMap_mem _ _, ?_⟩
    rw [← map_mul, polyJackson_spec, map_sub, sec4d_locScaling_algebraMap]
  | add x y hx hy ihx ihy =>
    obtain ⟨zx, hzxE, hzx⟩ := ihx
    obtain ⟨zy, hzyE, hzy⟩ := ihy
    refine ⟨zx + zy, add_mem hzxE hzyE, ?_⟩
    rw [mul_add, hzx, hzy, map_add]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨zx, hzxE, hzx⟩ := ihx
    obtain ⟨zy, hzyE, hzy⟩ := ihy
    refine ⟨x * zy + y * zx +
      algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * zx * zy,
      add_mem (add_mem (mul_mem hx hzyE) (mul_mem hy hzxE)) (mul_mem (mul_mem hY hzxE) hzyE), ?_⟩
    have hx' : locScaling p i x =
        x + algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * zx := by
      rw [hzx]
      ring
    have hy' : locScaling p i y =
        y + algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * zy := by
      rw [hzy]
      ring
    rw [map_mul (locScaling p i), hx', hy']
    ring

end Sec4dKey

/-- Paper: Complete Lemma A.4.1.9, p. 509. The Jackson operators preserve `E^alg(P, I)`: for every `b` in
the envelope there is a unique `∇ᵢb` in the envelope with `h xᵢ ∇ᵢb = αᵢ(b) − b` in `P_loc`.
Definition 4.1.7 uses this statement ("as verified below"); it is proved as Lemma 4.1.8. -/
theorem exists_jackson (i : Fin e) :
    ∃! D : envelopeAlg p I →ₗ[Sp p] envelopeAlg p I, ∀ b : envelopeAlg p I,
      algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * (D b : Ploc[e]) =
        locScaling p i b - b := by
  have hne := sec4d_hX_ne_zero p i
  choose Z hZE hZ using fun b : envelopeAlg p I ↦ sec4d_key p I i b b.property
  have hCfix : ∀ c : Sp p, locScaling p i (algebraMap (Sp p) Ploc[e] c) =
      algebraMap (Sp p) Ploc[e] c := by
    intro c
    rw [IsScalarTower.algebraMap_apply (Sp p) Pₚ[e] Ploc[e], sec4d_locScaling_algebraMap,
      AlgHom.commutes]
  refine ⟨{ toFun := fun b ↦ ⟨Z b, hZE b⟩, map_add' := ?_, map_smul' := ?_ }, fun b ↦ hZ b, ?_⟩
  · intro a b
    refine Subtype.ext (sec4d_ploc_cancel p _ hne ?_)
    rw [Subalgebra.coe_add, mul_add, hZ, hZ, hZ, Subalgebra.coe_add, map_add]
    ring
  · intro c b
    refine Subtype.ext (sec4d_ploc_cancel p _ hne ?_)
    rw [hZ, RingHom.id_apply, Subalgebra.coe_smul, Subalgebra.coe_smul, Algebra.smul_def,
      Algebra.smul_def, map_mul, hCfix, mul_left_comm, hZ]
    ring
  · intro D hD
    exact LinearMap.ext fun b ↦ Subtype.ext (sec4d_ploc_cancel p _ hne ((hD b).trans (hZ b).symm))

/-- Paper: Complete Definition A.4.1.7, p. 508. The Jackson operator `∇ᵢ` on `E^alg(P, I)`. -/
def jackson (i : Fin e) : envelopeAlg p I →ₗ[Sp p] envelopeAlg p I :=
  (exists_jackson p I i).exists.choose

/-- Paper: Complete Definition A.4.1.7, p. 508. The defining divided-difference equation on `E^alg`. -/
theorem jackson_spec (i : Fin e) (b : envelopeAlg p I) :
    algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X i) * (jackson p I i b : Ploc[e]) =
      locScaling p i b - b :=
  (exists_jackson p I i).exists.choose_spec b

/-- Paper: Complete Definition A.4.1.7, p. 508. On `P` the envelope operator is the polynomial one. -/
theorem jackson_algebraMap (i : Fin e) (b : Pₚ[e]) :
    jackson p I i (algebraMap Pₚ[e] (envelopeAlg p I) b) =
      algebraMap Pₚ[e] (envelopeAlg p I) (polyJackson p i b) := by
  refine Subtype.ext (sec4d_ploc_cancel p _ (sec4d_hX_ne_zero p i) ?_)
  rw [jackson_spec, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← map_mul,
    polyJackson_spec, map_sub, sec4d_locScaling_algebraMap]

/-- Paper: Complete Lemma A.4.1.9, p. 509. The operators commute in distinct parameters. -/
theorem jackson_commute (i j : Fin e) : Function.Commute (jackson p I i) (jackson p I j) := by
  by_cases hij : i = j
  · subst hij
    exact Function.Commute.refl _
  have key : ∀ i j : Fin e, i ≠ j → ∀ b : envelopeAlg p I,
      algebraMap Pₚ[e] Ploc[e] ((algebraMap S Pₚ[e] h * MvPolynomial.X i) *
        (algebraMap S Pₚ[e] h * MvPolynomial.X j)) * (jackson p I i (jackson p I j b) : Ploc[e]) =
      locScaling p i (locScaling p j b) - locScaling p i b - locScaling p j b + b := by
    intro i j hij b
    have e1 : algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X j) *
        locScaling p i (jackson p I j b : Ploc[e]) =
        locScaling p i (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] h * MvPolynomial.X j) *
          (jackson p I j b : Ploc[e])) := by
      rw [map_mul (locScaling p i), sec4d_locScaling_algebraMap, sec4d_scaling_hX p i j hij]
    rw [mul_comm (algebraMap S Pₚ[e] h * MvPolynomial.X i), map_mul, mul_assoc, jackson_spec,
      mul_sub, e1, jackson_spec, map_sub]
    ring
  intro b
  have := sec4d_isDomain_Sp p
  refine Subtype.ext (sec4d_ploc_cancel p _
    (mul_ne_zero (sec4d_hX_ne_zero p i) (sec4d_hX_ne_zero p j)) ?_)
  rw [key i j hij, mul_comm (algebraMap S Pₚ[e] h * MvPolynomial.X i), key j i (Ne.symm hij),
    sec4d_locScaling_comm]
  ring

section Sec4dDescent

private theorem sec4d_jackson_mul_Sp (i : Fin e) (r : Sp p) (c : envelopeAlg p I) :
    jackson p I i (algebraMap (Sp p) (envelopeAlg p I) r * c) =
      algebraMap (Sp p) (envelopeAlg p I) r * jackson p I i c := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, LinearMap.map_smul]

private theorem sec4d_jackson_mul_S (i : Fin e) (s : S) (c : envelopeAlg p I) :
    jackson p I i (algebraMap S (envelopeAlg p I) s * c) =
      algebraMap S (envelopeAlg p I) s * jackson p I i c := by
  rw [IsScalarTower.algebraMap_apply S (Sp p) (envelopeAlg p I), sec4d_jackson_mul_Sp]

/-- Paper: Complete Lemma A.4.1.9, p. 509. The integral Jackson operator `∇ᵢ` on `E^alg(P, I)`
preserves the rectangular ideals `(pᵃ, hᵐ)`, which is what lets it descend to the quotients
defining `E_{p,m}` and to the completion `E_p`. -/
theorem sec4d_jackson_rect (i : Fin e) (a m : ℕ) (y : envelopeAlg p I)
    (hy : y ∈ rectIdeal p (envelopeAlg p I) a m) :
    jackson p I i y ∈ rectIdeal p (envelopeAlg p I) a m := by
  rw [rectIdeal, Ideal.mem_span_pair] at hy ⊢
  obtain ⟨c₁, c₂, rfl⟩ := hy
  refine ⟨jackson p I i c₁, jackson p I i c₂, ?_⟩
  have hp : ((p.val : envelopeAlg p I)) ^ a =
      algebraMap (Sp p) (envelopeAlg p I) ((p.val : Sp p) ^ a) := by
    rw [map_pow, map_natCast]
  rw [map_add, hp, ← map_pow, mul_comm c₁, mul_comm c₂, sec4d_jackson_mul_Sp, sec4d_jackson_mul_S,
    mul_comm, mul_comm (algebraMap S _ _)]

end Sec4dDescent

/-- Paper: Complete Lemma A.4.1.9, p. 509. The operators descend to the rectangular quotients and extend to
`E_{p,m}`: there is a unique `S`-linear operator computed residue by residue from `∇ᵢ`. -/
theorem exists_jacksonHPrec (m : ℕ) (i : Fin e) :
    ∃! D : envelopeHPrec p I m →ₗ[S] envelopeHPrec p I m,
      ∀ (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I),
        x.val a = Ideal.Quotient.mk _ y → (D x).val a = Ideal.Quotient.mk _ (jackson p I i y) := by
  obtain ⟨g, hg⟩ := sec4d_exists_limitMap (rectSystem p (envelopeAlg p I) m)
    (jackson p I i).toAddMonoidHom (fun n y hy ↦ sec4d_jackson_rect p I i n m y hy)
  refine ⟨{ toFun := g, map_add' := g.map_add, map_smul' := ?_ }, fun x a y hy ↦ hg x a y hy, ?_⟩
  · intro s x
    refine Subtype.ext (funext fun a ↦ ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
    have h1 : (s • x).val a = Ideal.Quotient.mk _ (algebraMap S (envelopeAlg p I) s * y) := by
      rw [map_mul, hy]
      rfl
    rw [hg _ a _ h1, LinearMap.toAddMonoidHom_coe, sec4d_jackson_mul_S, map_mul]
    show _ = _ * (g x).val a
    rw [hg x a y hy.symm]
    rfl
  · intro D' hD'
    refine LinearMap.ext fun x ↦ Subtype.ext (funext fun a ↦ ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
    exact (hD' x a y hy.symm).trans (hg x a y hy.symm).symm

/-- Paper: Complete Definition A.4.1.7, p. 508. The Jackson operator on `E_{p,m}(P, I)`, induced from the
integral operator on `E^alg(P, I)`. -/
def jacksonHPrec (m : ℕ) (i : Fin e) : envelopeHPrec p I m →ₗ[S] envelopeHPrec p I m :=
  (exists_jacksonHPrec p I m i).exists.choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `jacksonHPrec` acts residue by residue via `jackson`. -/
theorem jacksonHPrec_spec (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) (a : ℕ)
    (y : envelopeAlg p I) (hy : x.val a = Ideal.Quotient.mk _ y) :
    (jacksonHPrec p I m i x).val a = Ideal.Quotient.mk _ (jackson p I i y) :=
  (exists_jacksonHPrec p I m i).exists.choose_spec x a y hy

/-- Paper: Complete Lemma A.4.1.9, p. 509. The operators extend to `E_p`: there is a unique `S`-linear
operator computed residue by residue from `∇ᵢ`. -/
theorem exists_jacksonComplete (i : Fin e) :
    ∃! D : envelopeComplete p I →ₗ[S] envelopeComplete p I,
      ∀ (x : envelopeComplete p I) (n : ℕ) (y : envelopeAlg p I),
        x.val n = Ideal.Quotient.mk _ y → (D x).val n = Ideal.Quotient.mk _ (jackson p I i y) := by
  obtain ⟨g, hg⟩ := sec4d_exists_limitMap (diagSystem p (envelopeAlg p I))
    (jackson p I i).toAddMonoidHom (fun n y hy ↦ sec4d_jackson_rect p I i n n y hy)
  refine ⟨{ toFun := g, map_add' := g.map_add, map_smul' := ?_ }, fun x a y hy ↦ hg x a y hy, ?_⟩
  · intro s x
    refine Subtype.ext (funext fun a ↦ ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
    have h1 : (s • x).val a = Ideal.Quotient.mk _ (algebraMap S (envelopeAlg p I) s * y) := by
      rw [map_mul, hy]
      rfl
    rw [hg _ a _ h1, LinearMap.toAddMonoidHom_coe, sec4d_jackson_mul_S, map_mul]
    show _ = _ * (g x).val a
    rw [hg x a y hy.symm]
    rfl
  · intro D' hD'
    refine LinearMap.ext fun x ↦ Subtype.ext (funext fun a ↦ ?_)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
    exact (hD' x a y hy.symm).trans (hg x a y hy.symm).symm

/-- Paper: Complete Definition A.4.1.7, p. 508. The Jackson operator on `E_p(P, I)`. -/
def jacksonComplete (i : Fin e) : envelopeComplete p I →ₗ[S] envelopeComplete p I :=
  (exists_jacksonComplete p I i).exists.choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `jacksonComplete` acts residue by residue via `jackson`. -/
theorem jacksonComplete_spec (i : Fin e) (x : envelopeComplete p I) (n : ℕ)
    (y : envelopeAlg p I) (hy : x.val n = Ideal.Quotient.mk _ y) :
    (jacksonComplete p I i x).val n = Ideal.Quotient.mk _ (jackson p I i y) :=
  (exists_jacksonComplete p I i).exists.choose_spec x n y hy

/-- Paper: Complete Lemma A.4.1.9, p. 509. The induced operators on `E_{p,m}` commute. -/
theorem jacksonHPrec_commute (m : ℕ) (i j : Fin e) :
    Function.Commute (jacksonHPrec p I m i) (jacksonHPrec p I m j) := by
  intro x
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonHPrec_spec p I m i _ a _ (jacksonHPrec_spec p I m j x a y hy.symm),
    jacksonHPrec_spec p I m j _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jackson_commute p I i j y]

/-- Paper: Complete Lemma A.4.1.9, p. 509. The induced operators on `E_p` commute. -/
theorem jacksonComplete_commute (i j : Fin e) :
    Function.Commute (jacksonComplete p I i) (jacksonComplete p I j) := by
  intro x
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonComplete_spec p I i _ a _ (jacksonComplete_spec p I j x a y hy.symm),
    jacksonComplete_spec p I j _ a _ (jacksonComplete_spec p I i x a y hy.symm),
    jackson_commute p I i j y]

/-- Paper: Complete Definition A.4.1.7, p. 508, display (ADI 4.1.11). The complex `J_{p,m}(P, I)`: in degree `j`
the forms `⊕_{|U|=j} E_{p,m}(P, I) dx_U` on increasing wedges, with
`d_q(b dx_U) = Σᵢ (∇ᵢb) dxᵢ ∧ dx_U`. -/
@[expose] def hPrecComplex (m : ℕ) : CochainComplex (ModuleCat S) ℕ :=
  ADII.jacksonComplex (jacksonHPrec p I m) (jacksonHPrec_commute p I m)

/-- Paper: Complete Definition A.4.1.7, p. 508, display (ADI 4.1.11). The complex `J_p(P, I) = lim_m J_{p,m}(P, I)`.
Deviation: formed termwise on `E_p` (the diagonal limit of Definition 4.1.4); the terms are
finite sums, so this is the termwise limit of the `J_{p,m}`. -/
@[expose] def completeComplex : CochainComplex (ModuleCat S) ℕ :=
  ADII.jacksonComplex (jacksonComplete p I) (jacksonComplete_commute p I)

/-- Paper: Complete Lemma A.4.1.9, p. 509. The projections `E_p → E_{p,m}` commute with the Jackson operators,
so `J_p → J_{p,m}` is a map of complexes. -/
theorem completeToHPrec_jackson (m : ℕ) (i : Fin e) (x : envelopeComplete p I) :
    completeToHPrec p I m (jacksonComplete p I i x) =
      jacksonHPrec p I m i (completeToHPrec p I m x) := by
  have hval : ∀ (z : envelopeComplete p I) (a : ℕ) (y : envelopeAlg p I),
      z.val (a + m) = Ideal.Quotient.mk _ y →
        (completeToHPrec p I m z).val a = Ideal.Quotient.mk _ y := by
    intro z a y hy
    show Ideal.quotientMap _ (RingHom.id _) _ (z.val (a + m)) = _
    rw [hy]
    rfl
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (a + m))
  rw [hval _ a _ (jacksonComplete_spec p I i x (a + m) y hy.symm),
    jacksonHPrec_spec p I m i _ a y (hval x a y hy.symm)]

/-- Paper: Complete Lemma A.4.1.9, p. 509. The specialization `q = 1` of the base, `S_(p) → ℚ`, inverts every
denominator; it is the evaluation of `ℤ_(p)[q]` at `q = 1` followed by `ℤ_(p) ⊆ ℚ`. -/
theorem specializeBase_units (s : primeToDenoms p) :
    IsUnit ((Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1 : S →+* ℚ) s) := by
  have hs0 : (s : S) ≠ 0 := nonZeroDivisors.ne_zero (sec4d_primeToDenoms_le p s.property)
  obtain ⟨n, -, hn⟩ := s.property
  rw [← hn] at hs0 ⊢
  simp only [Int.coe_castRingHom, map_intCast, isUnit_iff_ne_zero, ne_eq, Int.cast_eq_zero] at hs0 ⊢
  exact hs0

/-- Paper: Complete Lemma A.4.1.9, p. 509. The specialization `S_(p) → ℚ`, `q ↦ 1`. -/
@[expose] def specializeBase : Sp p →+* ℚ :=
  IsLocalization.lift (M := primeToDenoms p) (specializeBase_units p)

/-- Paper: Complete Lemma A.4.1.9, p. 509. Every denominator of `P_loc` specializes to a unit of
`P₀[1/p] ⊆ ℚ[x]`: at `h = 0` each `φʲ(d)` becomes `p`. -/
theorem specialize_units (s : (toricAmbient p e).denoms p) :
    IsUnit (MvPolynomial.map (specializeBase p) (s : Pₚ[e])) := by
  obtain ⟨t, ht, ht0⟩ := sec4d_denoms_le _ p (s : Pₚ[e]) s.property
  rw [← ht, MvPolynomial.algebraMap_apply, MvPolynomial.map_C, specializeBase,
    IsLocalization.lift_eq]
  exact (isUnit_iff_ne_zero.mpr ht0).map MvPolynomial.C

/-- Paper: Complete Lemma A.4.1.9, p. 509. Specialization of algebraic coefficients at `h = 0` inside
`P₀[1/p] ⊆ ℚ[x]`. -/
@[expose] def specialize : Ploc[e] →+* MvPolynomial (Fin e) ℚ :=
  IsLocalization.lift (M := (toricAmbient p e).denoms p) (specialize_units p)

section Sec4dSpecialize

private theorem sec4d_polyJackson_eq (i : Fin e) {b c : Pₚ[e]}
    (hc : algebraMap S Pₚ[e] h * MvPolynomial.X i * c = scaling p i b - b) :
    polyJackson p i b = c := by
  have := sec4d_isDomain_Sp p
  exact mul_left_cancel₀ (sec4d_hX_ne_zero p i) ((polyJackson_spec p i b).trans hc.symm)

private theorem sec4d_map_algebraMap (t : S) :
    MvPolynomial.map (specializeBase p) (algebraMap S Pₚ[e] t) = MvPolynomial.C (sec4d_ev t) := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.map_C, specializeBase, IsLocalization.lift_eq]

private theorem sec4d_map_polyJackson (i : Fin e) (f : Pₚ[e]) :
    MvPolynomial.map (specializeBase p) (polyJackson p i f) =
      MvPolynomial.pderiv i (MvPolynomial.map (specializeBase p) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [sec4d_polyJackson_eq p i (c := 0)
      (by rw [mul_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]),
      map_zero, MvPolynomial.map_C, MvPolynomial.pderiv_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j ih =>
    by_cases hj : j = i
    · subst hj
      rw [sec4d_polyJackson_eq p j (c := algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j *
        polyJackson p j f + f) ?_]
      · simp only [map_add, map_mul, MvPolynomial.map_X, ih, Derivation.leibniz,
          MvPolynomial.pderiv_X_self, sec4d_map_algebraMap, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, map_one, smul_eq_mul]
        ring
      · rw [map_mul, sec4d_scaling_X]
        simp only [↓reduceIte]
        linear_combination (algebraMap S Pₚ[e] Polynomial.X * MvPolynomial.X j) *
          polyJackson_spec p j f + (MvPolynomial.X j * f) * sec4d_algebraMap_h p
    · rw [sec4d_polyJackson_eq p i (c := polyJackson p i f * MvPolynomial.X j) ?_]
      · simp only [map_mul, MvPolynomial.map_X, ih, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne hj, smul_eq_mul, mul_zero, zero_add]
        ring
      · rw [map_mul, sec4d_scaling_X]
        simp only [hj, ↓reduceIte]
        linear_combination (MvPolynomial.X j) * polyJackson_spec p i f

private theorem sec4d_specialize_algebraMap (x : Pₚ[e]) :
    specialize p (algebraMap Pₚ[e] Ploc[e] x) = MvPolynomial.map (specializeBase p) x :=
  IsLocalization.lift_eq _ _

end Sec4dSpecialize

/-- Paper: Complete Lemma A.4.1.9, p. 509. At `h = 0` the Jackson operators give the ordinary divided power
differential: on algebraic coefficients inside `P₀[1/p]` they specialize to `∂/∂xᵢ`.
Deviation: the printed statement on the completion `E_{p,1}` follows from this algebraic
form and the residue-by-residue definition of `jacksonHPrec`. -/
theorem jackson_specialize (i : Fin e) (b : envelopeAlg p I) :
    specialize p (jackson p I i b : Ploc[e]) = MvPolynomial.pderiv i (specialize p (b : Ploc[e])) := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective ((toricAmbient p e).denoms p) (b : Ploc[e])
  dsimp only at hfs
  obtain ⟨t, ht, ht0⟩ := sec4d_denoms_le _ p (s : Pₚ[e]) s.property
  have hscal : scaling p i (s : Pₚ[e]) = s := by rw [← ht, sec4d_scaling_algebraMap]
  have hinv : locScaling p i (IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s) =
      IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s := by
    refine (IsLocalization.map_units Ploc[e] s).mul_left_cancel ?_
    calc algebraMap Pₚ[e] Ploc[e] s * locScaling p i (IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s)
        = locScaling p i (algebraMap Pₚ[e] Ploc[e] s) *
            locScaling p i (IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s) := by
          rw [sec4d_locScaling_algebraMap, hscal]
      _ = locScaling p i (algebraMap Pₚ[e] Ploc[e] s * IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s) :=
          (map_mul _ _ _).symm
      _ = algebraMap Pₚ[e] Ploc[e] s * IsLocalization.mk' Ploc[e] (1 : Pₚ[e]) s := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self', map_one]
  have hjb : (jackson p I i b : Ploc[e]) = IsLocalization.mk' Ploc[e] (polyJackson p i f) s := by
    refine sec4d_ploc_cancel p _ (sec4d_hX_ne_zero p i) ?_
    rw [jackson_spec, ← hfs, IsLocalization.mk'_eq_mul_mk'_one f, map_mul, hinv,
      sec4d_locScaling_algebraMap, IsLocalization.mk'_eq_mul_mk'_one (polyJackson p i f),
      ← mul_assoc, ← map_mul, polyJackson_spec, map_sub, sub_mul]
  have hu : MvPolynomial.map (specializeBase p) f =
      MvPolynomial.map (specializeBase p) (s : Pₚ[e]) * specialize p (b : Ploc[e]) :=
    (IsLocalization.lift_mk'_spec _ _ _ _).mp (by rw [hfs]; rfl)
  rw [hjb, specialize, IsLocalization.lift_mk'_spec, sec4d_map_polyJackson, ← specialize, hu, ← ht,
    sec4d_map_algebraMap, MvPolynomial.pderiv_C_mul]

section Sec4dRename

variable {e' : ℕ} (ι : Fin e ↪ Fin e')

private theorem sec4d_rename_algebraMap (t : S) :
    (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']) (algebraMap S Pₚ[e] t) =
      algebraMap S Pₚ[e'] t := by
  rw [IsScalarTower.algebraMap_apply S (Sp p) Pₚ[e], AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]

private theorem sec4d_rename_scaling (i : Fin e) :
    (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).comp (scaling p i) =
      (scaling p (ι i)).comp (MvPolynomial.rename ι) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, sec4d_scaling_X, MvPolynomial.rename_X,
    apply_ite (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']), map_mul, ι.injective.eq_iff,
    sec4d_rename_algebraMap]

private theorem sec4d_scaling_rename_new (j : Fin e') (hj : j ∉ Set.range ι) :
    (scaling p j).comp (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']) = MvPolynomial.rename ι := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  have hk : ι k ≠ j := fun hk ↦ hj ⟨k, hk⟩
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, sec4d_scaling_X, hk, ↓reduceIte]

private theorem sec4d_locRename_algebraMap (b : Pₚ[e]) :
    locRename p ι (algebraMap Pₚ[e] Ploc[e] b) =
      algebraMap Pₚ[e'] Ploc[e'] (MvPolynomial.rename ι b) :=
  IsLocalization.map_eq _ _

private theorem sec4d_locRename_locScaling (i : Fin e) (x : Ploc[e]) :
    locRename p ι (locScaling p i x) = locScaling p (ι i) (locRename p ι x) := by
  have hc : (locRename p ι).comp (locScaling p i) = (locScaling p (ι i)).comp (locRename p ι) := by
    refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun b ↦ ?_)
    simp only [RingHom.comp_apply, sec4d_locScaling_algebraMap, sec4d_locRename_algebraMap]
    rw [← AlgHom.comp_apply, sec4d_rename_scaling, AlgHom.comp_apply]
  exact RingHom.congr_fun hc x

private theorem sec4d_locScaling_locRename_new (j : Fin e') (hj : j ∉ Set.range ι) (x : Ploc[e]) :
    locScaling p j (locRename p ι x) = locRename p ι x := by
  have hc : (locScaling p j).comp (locRename p ι) = locRename p ι := by
    refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun b ↦ ?_)
    simp only [RingHom.comp_apply, sec4d_locScaling_algebraMap, sec4d_locRename_algebraMap]
    rw [← AlgHom.comp_apply, sec4d_scaling_rename_new p ι j hj]
  exact RingHom.congr_fun hc x

private theorem sec4d_coe_envelopeAlgMap (I' : Ideal Pₚ[e'])
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (x : envelopeAlg p I) :
    ((envelopeAlgMap p I ι I' hI x : envelopeAlg p I') : Ploc[e']) = locRename p ι x :=
  rfl

end Sec4dRename

/-- Paper: Complete Lemma A.4.1.9, p. 509. A polynomial factor inclusion commutes with the Jackson operator
in each retained parameter. -/
theorem envelopeAlgMap_jackson {e' : ℕ} (ι : Fin e ↪ Fin e') (I' : Ideal Pₚ[e'])
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (i : Fin e)
    (b : envelopeAlg p I) :
    envelopeAlgMap p I ι I' hI (jackson p I i b) = jackson p I' (ι i) (envelopeAlgMap p I ι I' hI b) := by
  refine Subtype.ext (sec4d_ploc_cancel p _ (sec4d_hX_ne_zero p (ι i)) ?_)
  have hX : algebraMap S Pₚ[e'] h * MvPolynomial.X (ι i) =
      MvPolynomial.rename ι (algebraMap S Pₚ[e] h * MvPolynomial.X i) := by
    rw [map_mul, sec4d_rename_algebraMap, MvPolynomial.rename_X]
  rw [jackson_spec, sec4d_coe_envelopeAlgMap, sec4d_coe_envelopeAlgMap, hX,
    ← sec4d_locRename_algebraMap, ← map_mul, jackson_spec, map_sub, sec4d_locRename_locScaling]

/-- Paper: Complete Lemma A.4.1.9, p. 509. A polynomial factor inclusion lands in the kernel of the
Jackson operators in the new parameters. -/
theorem envelopeAlgMap_jackson_new {e' : ℕ} (ι : Fin e ↪ Fin e') (I' : Ideal Pₚ[e'])
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (j : Fin e')
    (hj : j ∉ Set.range ι) (b : envelopeAlg p I) :
    jackson p I' j (envelopeAlgMap p I ι I' hI b) = 0 := by
  refine Subtype.ext (sec4d_ploc_cancel p _ (sec4d_hX_ne_zero p j) ?_)
  rw [jackson_spec, sec4d_coe_envelopeAlgMap, sec4d_locScaling_locRename_new p ι j hj, sub_self,
    ZeroMemClass.coe_zero, mul_zero]

/-- Paper: Complete Definition A.4.1.7, p. 508. Joint non-vacuity: for the variable ideal of `S_(p)[x]` the
Jackson operator on `E^alg` is nonzero, and both completed complexes have a nonzero degree-zero
differential. -/
theorem jackson_witness :
    jackson p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}) 0 ≠ 0 ∧
      (hPrecComplex p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}) 1).d 0 1 ≠ 0 ∧
      (completeComplex p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])})).d 0 1 ≠ 0 := by
  have hpoly : polyJackson p (0 : Fin 1) (MvPolynomial.X 0) = 1 := by
    refine sec4d_polyJackson_eq p 0 ?_
    rw [mul_one, sec4d_scaling_X, sec4d_algebraMap_h]
    simp only [↓reduceIte]
    ring
  have hjX : jackson p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}) 0
      (algebraMap Pₚ[1] _ (MvPolynomial.X 0)) = 1 := by
    rw [jackson_algebraMap, hpoly, map_one]
  obtain ⟨-, -, -, hnt⟩ := envelope_witness p
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h0 (algebraMap Pₚ[1] _ (MvPolynomial.X 0))
    rw [hjX, LinearMap.zero_apply] at h1
    have h2 := congrArg (fun z : envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}) ↦
      specialize p (z : Ploc[1])) h1
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, map_one, map_zero] at h2
    exact one_ne_zero h2
  · let y := algebraMap Pₚ[1] (envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}))
      (MvPolynomial.X 0)
    have h1 := sec4d_jacksonComplex_d_zero _ _ h0 ((rectSystem p _ 1).of y)
    have h3 := jacksonHPrec_spec p _ 1 0 ((rectSystem p _ 1).of y) 1 y rfl
    rw [h1, hjX, map_one] at h3
    exact one_ne_zero h3.symm
  · let y := algebraMap Pₚ[1] (envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}))
      (MvPolynomial.X 0)
    have h1 := sec4d_jacksonComplex_d_zero _ _ h0 ((diagSystem p _).of y)
    have h3 := jacksonComplete_spec p _ 0 ((diagSystem p _).of y) 1 y rfl
    rw [h1, hjX, map_one] at h3
    exact one_ne_zero h3.symm

end Jackson

/-! ### Example 4.1.1: the diagonal at `p = 2` -/

section Diagonal

/-- Paper: Complete Example A.4.1.8, p. 509. The prime `p = 2`. -/
@[expose] def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

local notation "P₂" => MvPolynomial (Fin 2) (Sp primeTwo)
local notation "Ploc₂" => Localization (ADII.Ambient.denoms (toricAmbient primeTwo 2) primeTwo)

section Sec4dDiagonal

private theorem sec4d_adams_X {e : ℕ} (p : Nat.Primes) (i : Fin e) :
    (toricAmbient p e).lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
  (toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero

end Sec4dDiagonal

/-- Paper: Complete Example A.4.1.8, p. 509. The diagonal: `x, y ↦ t` has kernel `(y − x)` in
`ℤ_(2)[q, x, y]`, with `x = X 0` and `y = X 1`. Its first adjoined generator
`w = φ(v)/[2]_q = (y² − x²)/(1 + q)` lies in `E^alg`; its Jackson derivatives in `y` and `x`
are `y` and `−x`; at `q = 1` it is `xv + v^[2]`, so `dw = y dy − x dx`. -/
theorem diagonal_example :
    let v : P₂ := MvPolynomial.X 1 - MvPolynomial.X 0
    let I : Ideal P₂ := Ideal.span {v}
    let w : Ploc₂ := (toricAmbient primeTwo 2).fraction primeTwo v
    let ι := algebraMap P₂ Ploc₂
    ι (1 + algebraMap S P₂ Polynomial.X) * w = ι (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2) ∧
      ∃ hw : w ∈ envelopeAlg primeTwo I,
        jackson primeTwo I 1 ⟨w, hw⟩ = algebraMap P₂ (envelopeAlg primeTwo I) (MvPolynomial.X 1) ∧
        jackson primeTwo I 0 ⟨w, hw⟩ = -algebraMap P₂ (envelopeAlg primeTwo I) (MvPolynomial.X 0) ∧
        specialize primeTwo w = MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 0) +
          MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 := by
  dsimp only
  generalize hwdef : (toricAmbient primeTwo 2).fraction primeTwo
    (MvPolynomial.X 1 - MvPolynomial.X 0) = w
  have := sec4d_isDomain_Sp primeTwo
  have hq2 : (1 + algebraMap S P₂ Polynomial.X) = algebraMap S P₂ (qInt primeTwo.val) := by
    rw [ADII.qInt_eq_sum, show primeTwo.val = 2 from rfl, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, map_add, map_one]
  have hadams : (toricAmbient primeTwo 2).lambda.adams primeTwo.val
      (MvPolynomial.X 1 - MvPolynomial.X 0) = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 := by
    rw [← (toricAmbient primeTwo 2).special.coe_adamsRingHom primeTwo.property.ne_zero, map_sub,
      (toricAmbient primeTwo 2).special.coe_adamsRingHom, sec4d_adams_X, sec4d_adams_X]
    rfl
  have hw0 : algebraMap P₂ Ploc₂ (1 + algebraMap S P₂ Polynomial.X) * w =
      algebraMap P₂ Ploc₂ (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2) := by
    rw [← hwdef, ADII.Ambient.fraction, Localization.mk_eq_mk'_apply, hq2,
      IsLocalization.mul_mk'_eq_mk'_of_mul, ← hadams, IsLocalization.mk'_eq_iff_eq_mul, map_mul,
      mul_comm]
  have hw : w ∈ envelopeAlg primeTwo (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 : P₂)}) :=
    hwdef ▸ Algebra.subset_adjoin ⟨_, Ideal.mem_span_singleton_self _, 0, rfl⟩
  have hspu : MvPolynomial.map (specializeBase primeTwo) (1 + algebraMap S P₂ Polynomial.X) = 2 := by
    rw [map_add, map_one, sec4d_map_algebraMap]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_one]
    norm_num
  have hu : (1 + algebraMap S P₂ Polynomial.X) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hspu
    exact two_ne_zero hspu.symm
  have hj : ∀ (k : Fin 2) (c : P₂), (1 + algebraMap S P₂ Polynomial.X) *
      (algebraMap S P₂ h * MvPolynomial.X k) * c =
      scaling primeTwo k (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2) -
        (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2) →
      jackson primeTwo (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 : P₂)}) k ⟨w, hw⟩ =
        algebraMap P₂ (envelopeAlg primeTwo (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 : P₂)})) c := by
    intro k c hc
    refine Subtype.ext (sec4d_ploc_cancel primeTwo _
      (mul_ne_zero hu (sec4d_hX_ne_zero primeTwo k)) ?_)
    have e1 : algebraMap P₂ Ploc₂ (1 + algebraMap S P₂ Polynomial.X) * locScaling primeTwo k w =
        locScaling primeTwo k (algebraMap P₂ Ploc₂ (1 + algebraMap S P₂ Polynomial.X) * w) := by
      rw [map_mul (locScaling primeTwo k), sec4d_locScaling_algebraMap, hq2,
        sec4d_scaling_algebraMap]
    rw [map_mul, mul_assoc, jackson_spec, Subalgebra.coe_algebraMap, mul_sub, e1, hw0,
      sec4d_locScaling_algebraMap, ← map_sub, ← hc]
    simp only [map_mul]
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨hw0, hw, hj 1 (MvPolynomial.X 1) ?_, ?_, ?_⟩
  · simp only [map_sub, map_pow, sec4d_scaling_X, h10, ↓reduceIte, sec4d_algebraMap_h]
    ring
  · rw [hj 0 (-MvPolynomial.X 0) ?_, map_neg]
    simp only [map_sub, map_pow, sec4d_scaling_X, h10.symm, ↓reduceIte, sec4d_algebraMap_h]
    ring
  · have hs := congrArg (specialize primeTwo) hw0
    rw [map_mul, sec4d_specialize_algebraMap, sec4d_specialize_algebraMap, hspu, map_sub, map_pow,
      map_pow, MvPolynomial.map_X, MvPolynomial.map_X] at hs
    have hC : MvPolynomial.C (1 / 2 : ℚ) * 2 = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
      norm_num
    linear_combination MvPolynomial.C (1 / 2 : ℚ) * hs -
      (specialize primeTwo w - MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 0)) * hC

end Diagonal

end Masullo.ADI.Primewise
