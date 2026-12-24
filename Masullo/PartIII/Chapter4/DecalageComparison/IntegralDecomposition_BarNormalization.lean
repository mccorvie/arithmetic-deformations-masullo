module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Bar
public import Masullo.PartIII.Chapter4.DecalageComparison.PlaceParameters
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_BarNormalization_Imports

/-! Comparing the distribution generators of Complete, (III.4.2.3.7), p. 318
and (III.4.5.2.1), p. 345. -/

public section
noncomputable section

namespace Masullo.ADIII.IntegralTate

open NumberField IsDedekindDomain CategoryTheory
open scoped TensorProduct

section Rescale

variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))
local notation "RF" t:max n:max =>
  restrictedFamilies t (fun _ : {b : Mon // tateDegree b = n} => A)

-- Each exterior variable contributes u and each divided relation contributes u^p.
private def monomialUnit (p : ℕ) (u : ℕ → Vˣ) (b : Mon) : Vˣ :=
  (∏ i ∈ b.1, u i.2) * b.2.prod (fun i m => (u i.2 ^ p) ^ m)

private theorem unit_insert (p : ℕ) (u : ℕ → Vˣ) (b : Mon) (j : Idx) (h : j ∉ b.1) :
    monomialUnit p u (insert j b.1, b.2) = u j.2 * monomialUnit p u b := by
  simp only [monomialUnit, Finset.prod_insert h, mul_assoc]

private theorem unit_lower (p : ℕ) (u : ℕ → Vˣ) (b : Mon) (j : Idx) (h : j ∈ b.2.support) :
    monomialUnit p u b = (u j.2 ^ p) * monomialUnit p u (b.1, b.2.update j (b.2 j-1)) := by
  have hb : b.2.update j (b.2 j-1) + Finsupp.single j 1 = b.2 := by
    ext i
    by_cases hi : i = j
    · subst i
      rw [Finsupp.add_apply, Finsupp.update_apply, ite_eq_left rfl, Finsupp.single_eq_same,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))]
    simp only [Finsupp.add_apply, Finsupp.update_apply, Finsupp.single_apply, hi, Ne.symm hi,
      ite_false, add_zero]
  have hh := congrArg (fun d : Idx →₀ ℕ => d.prod (fun i m => (u i.2 ^ p)^m)) hb
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (a := j) (b := (1 : ℕ))
      (h := fun (i : Idx) m => (u i.2 ^ p)^m) (pow_zero _), pow_one] at hh
  simp only [monomialUnit, ← hh]
  ac_rfl

private theorem rescaleDiff (p : ℕ) (hp : 1 ≤ p) (u : ℕ → Vˣ)
    (X : Idx → Module.End V A) (lam mu : ℕ → V)
    (h : ∀ (i : Idx) (a : A),
      ((u i.2 : V) ^ p) • lam i.2 • a = mu i.2 • (u (i.2+1) : V) • a)
    (x : Mon → A) (b : Mon) :
    (monomialUnit p u b : V) • tateDiffCoeff p X lam x b =
      tateDiffCoeff p (fun i => (u i.2 : V) • X i) mu
        (fun a => (monomialUnit p u a : V) • x a) b := by
  rw [tateDiffCoeff, tateDiffCoeff, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have he := unit_insert p u (b.1.erase i, b.2) i (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hi, Prod.mk.eta] at he
    rw [smul_comm (monomialUnit p u b : V), he, Units.val_mul, mul_smul,
      LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  let a := (b.1, b.2.update i (b.2 i-1))
  have he : (monomialUnit p u b : V) = (u i.2 : V) ^ p * monomialUnit p u a := by
    rw [unit_lower p u b i hi, Units.val_mul, Units.val_pow_eq_pow_val]
  dsimp only
  rw [smul_sub]
  congr 1
  · split
    · rw [smul_zero]
    rename_i hmem
    have hu := unit_insert p u a i hmem
    rw [smul_comm (monomialUnit p u b : V), he, hu, Units.val_mul, smul_pow,
      LinearMap.smul_apply, map_smul, smul_smul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  · split
    · rw [smul_zero]
    rename_i hmem
    have hu := unit_insert p u a (tateNext i) hmem
    rw [smul_comm (monomialUnit p u b : V), he, hu, Units.val_mul,
      mul_smul, mul_smul, smul_comm (monomialUnit p u a : V), h]
    rfl

private def rescaleRow (p : ℕ) (u : ℕ → Vˣ) (t : V) (n : ℤ) :
    RF t n ≃ₗ[V] RF t n :=
  LinearEquiv.ofLinearMap
    (restrictedMap t fun b => (monomialUnit p u b.val : V) • (LinearMap.id : A →ₗ[V] A))
    (restrictedMap t fun b => ((monomialUnit p u b.val)⁻¹ : Vˣ).val • (LinearMap.id : A →ₗ[V] A))
    (LinearMap.ext fun x => Subtype.ext (funext fun b => by
      exact (mul_smul _ _ _).symm.trans (by rw [Units.mul_inv, one_smul, LinearMap.id_apply, LinearMap.id_apply])))
    (LinearMap.ext fun x => Subtype.ext (funext fun b => by
      exact (mul_smul _ _ _).symm.trans (by rw [Units.inv_mul, one_smul, LinearMap.id_apply, LinearMap.id_apply])))

private theorem rescaleTate (p : ℕ) (hp : 1 ≤ p) (u : ℕ → Vˣ)
    (X : Idx → Module.End V A) (lam mu : ℕ → V)
    (h : ∀ (i : Idx) (a : A),
      ((u i.2 : V) ^ p) • lam i.2 • a = mu i.2 • (u (i.2+1) : V) • a)
    {t : V} {K : CochainComplex (ModuleCat.{1} V) ℤ} (hK : TateCoordinates t p X lam K) :
    Nonempty (TateCoordinates t p (fun i => (u i.2 : V) • X i) mu K) := by
  refine ⟨⟨fun n => (hK.equiv n).trans (rescaleRow p u t n), fun n x b => ?_⟩⟩
  have hc (y : RF t n) : tateCoeff (rescaleRow p u t n y) =
      fun a => (monomialUnit p u a : V) • tateCoeff y a := by
    funext a
    rw [tateCoeff, tateCoeff]
    split
    · rfl
    rw [smul_zero]
  change (monomialUnit p u b.val : V) • (hK.equiv (n+1) (K.d n (n+1) x)).val b =
    tateDiffCoeff _ _ _ (tateCoeff (rescaleRow p u t n (hK.equiv n x))) _
  rw [hK.differential, rescaleDiff p hp u X lam mu h, hc]

end Rescale

section Constants
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "B" => 𝓞 H
local notation "V" => w.adicCompletionIntegers H

/-- Paper: Complete (III.4.2.3.8), p. 318. The coefficient of the p-fold
product in the original distribution basis dual to the divided monomials. -/
@[expose] def barLambda (p j : ℕ) : B :=
  ∏ n ∈ Finset.range p, ramifiedAddCoeff M (n * p^j) (p^j)

-- Valuation calculation as in WeightCohomology.lineDeltaOrder.
open HeightOneSpectrum in
private theorem factorialUnit (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : V) (hπ : Irreducible π) (j : ℕ) :
    Associated (π ^ placeOrderU v j) (algebraMap B V (scalarFactorial M (residueChar v ^ j))) := by
  have hs := (scalarFactorial_valuation M hw (residueChar v ^ j)).2
  rw [absNorm_eq_residueChar_pow_inertiaDeg] at hs
  let z := scalarFactorial M (residueChar v ^ j)
  have hv : Valued.v ((π ^ placeOrderU v j : V) : w.adicCompletion H) =
      Valued.v ((algebraMap B V z : V) : w.adicCompletion H) := by
    rw [show ((π ^ placeOrderU v j : V) : w.adicCompletion H) =
        (π : w.adicCompletion H) ^ placeOrderU v j from map_pow (w.adicCompletionIntegers H).subtype π (placeOrderU v j), map_pow,
      show Valued.v (π : w.adicCompletion H) = WithZero.exp (-1 : ℤ) from
        w.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ,
      ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, placeOrderU_def, placeU_def]
    exact hs.symm.trans (w.valuedAdicCompletion_eq_valuation (K := H) _).symm
  exact associated_of_dvd_dvd ((adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.ge)
    ((adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.le)

variable {A : Type} [AddCommGroup A] [Module (w.adicCompletionIntegers H) A] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)

/-- The p-fold product is computed before changing the generators. -/
private theorem barPower (Z : (Fin l → ℕ) → Module.End V A)
    (h0 : Z 0 = 1)
    (hm : ∀ a b, Z a * Z b = algebraMap B V (barMul M a b) • Z (a+b))
    (i : Fin l) (p j : ℕ) :
    Z (Pi.single i (p ^ j)) ^ p =
      algebraMap B V (barLambda M p j) • Z (Pi.single i (p ^ (j+1))) := by
  have h (r : ℕ) : Z (Pi.single i (p ^ j)) ^ r =
      algebraMap B V (∏ n ∈ Finset.range r, ramifiedAddCoeff M (n * p^j) (p^j)) •
        Z (Pi.single i (r * p^j)) := by
    induction r with
    | zero => rw [pow_zero, zero_mul, Pi.single_zero, h0, Finset.range_zero, Finset.prod_empty,
        map_one, one_smul]
    | succ r ih =>
      rw [pow_succ, ih, smul_mul_assoc, hm, ← Pi.single_add, Finset.prod_range_succ,
        map_mul, mul_smul, Nat.succ_mul]
      have he : barMul M (Pi.single i (r * p^j)) (Pi.single i (p^j)) =
          ramifiedAddCoeff M (r * p^j) (p^j) := by
        rw [barMul, Finset.prod_eq_single i, Pi.single_eq_same, Pi.single_eq_same]
        · intro k _ hki
          rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hki]
          apply mul_right_cancel₀ (scalarFactorial_ne_zero M (0+0))
          rw [ramifiedAddCoeff_spec, zero_add, scalarFactorial_zero, Nat.choose_self,
            Nat.cast_one, one_mul, one_mul]
        · exact fun h => (h (Finset.mem_univ _)).elim
      rw [he]
  rw [h p, barLambda, pow_succ']

end Constants

-- Single-coordinate specialization of the fold in IntegralDecomposition_Operators.
section Frame

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R : Type} [CommRing R] [Algebra (𝓞 H) R]
variable {l : ℕ} {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
local notation "D" => frameTaylorDir t.ofFrameTaylor

private theorem scalarOp_single (i : Fin l) (n : ℕ) (x : R) :
    (trivialConnectionOperators M t.ofFrameTaylor).op (Pi.single i n) x =
      scalarFactorial M n • D i n x := by
  have hz (j : Fin l) (h : j ≠ i) : D j (Pi.single (M := fun _ => ℕ) i n j) = LinearMap.id := by
    rw [Pi.single_eq_of_ne h]
    exact LinearMap.ext fun y => (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (t.origin j y)
  let step := fun j (u : Module.End (𝓞 H) R) => (D j (Pi.single (M := fun _ => ℕ) i n j)).comp u
  have he (s : List (Fin l)) (hs : s.Nodup) :
      s.foldr step LinearMap.id = if i ∈ s then D i n else LinearMap.id := by
    induction s with
    | nil => simp only [List.foldr_nil, List.not_mem_nil, ite_false]
    | cons j s ih =>
      obtain ⟨hn, hs⟩ := List.nodup_cons.mp hs
      rw [List.foldr_cons, ih hs]
      by_cases h : j = i
      · subst j
        simp only [step, hn, ite_false, Pi.single_eq_same, LinearMap.comp_id,
          List.mem_cons_self, ite_true]
      · simp only [step, hz j h, LinearMap.id_comp, List.mem_cons, Ne.symm h, false_or]
  rw [t.scalarOp, multiScalarFactorial, Finset.prod_eq_single i, Pi.single_eq_same,
    frameTaylorPartial, he _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange _)]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, scalarFactorial_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Frame

section Change
variable {V A : Type} [CommRing V] [CommRing A] [Algebra V A]

-- Test equality of actions on one monomial. This works also for a zero chart.
private theorem testScalar (t : V) (ht : IsSMulRegular A t) (n : ℕ)
    (X : Module.End V A) (x : A) (hx : X x = t ^ n • (1 : A))
    (a b : V) (he : a • X = b • X) (y : A) : a • y = b • y := by
  have h := DFunLike.congr_fun he x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_comm a, smul_comm b] at h
  have h1 := (ht.pow n) h
  simpa only [smul_mul_assoc, one_mul] using congrArg (· * y) h1

private def upUnit (u : Vˣ) : (ULift.{1} V)ˣ :=
  ⟨ULift.up u.val, ULift.up (↑u⁻¹ : V), congrArg ULift.up u.val_inv, congrArg ULift.up u.inv_val⟩

private theorem rescaleUp {l : ℕ} (t : V) (p : ℕ) (hp : 1 ≤ p) (u : ℕ → Vˣ)
    (X Y : Fin l × ℕ → Module.End V A) (lam mu : ℕ → V)
    (he : ∀ i, Y i = (u i.2 : V) • X i)
    (h : ∀ (i : Fin l × ℕ) (a : A),
      ((u i.2 : V) ^ p) • lam i.2 • a = mu i.2 • (u (i.2+1) : V) • a)
    {K : CochainComplex (ModuleCat.{1} (ULift.{1} V)) ℤ}
    (hK : TateCoordinates (ULift.up t) p (endUp ∘ X) (ULift.up ∘ lam) K) :
    Nonempty (TateCoordinates (ULift.up t) p (endUp ∘ Y) (ULift.up ∘ mu) K) := by
  have he' : endUp ∘ Y =
      fun i => ((upUnit (u i.2)).val) • endUp (X i) := by
    funext i
    rw [Function.comp_apply, he]
    rfl
  rw [he']
  exact rescaleTate p hp (fun j => upUnit (u j)) (endUp ∘ X) (ULift.up ∘ lam) (ULift.up ∘ mu)
    (fun i a => ULift.ext (h i a.down)) hK

end Change

section Normalize

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "B" => 𝓞 H
local notation "V" => w.adicCompletionIntegers H
variable (ch : FramedChart H) (J : Ideal (w.adicCompletionIntegers H ⊗[𝓞 H] ch.ring.obj))
local notation "R" => ch.ring.obj
local notation "T" => (V ⊗[B] R)
local notation "A" => AdicCompletion J T
local notation "Idx" => (Fin ch.dim × ℕ)
local notation "p" => residueChar v
local notation "φ" => (fun x : R => algebraMap T A (1 ⊗ₜ[B] x))
local notation "Y" => trivialConnectionOperators M ch.frame.ofFrameTaylor

/-- Paper: Complete (III.4.2.3.7)–(III.4.2.3.8), p. 318, and (III.4.5.2.1),
p. 345. Replace the uniformizer-scaled derivatives by the actual distribution
basis elements. The corresponding powers of the scaling units on divided
relations intertwine both terms of the differential. -/
theorem normalizeFrameTate (sg : LocalGround g v w) (π : V) (hπ : Irreducible π)
    (hJ : J = (Ideal.span {π}).map (algebraMap V T))
    (Z : (Fin ch.dim → ℕ) → Module.End V A)
    (hZ : ∀ a x, Z a (φ x) = φ ((Y).op a x))
    (D : Idx → Module.End V A)
    (hD : ∀ i j x, D (i, j) (φ x) = φ (frameTaylorDir ch.frame.ofFrameTaylor i (p^j) x))
    (lam : ℕ → V)
    (K : CochainComplex (ModuleCat.{1} (ULift.{1} V)) ℤ) :
    let X := fun i : Idx => (π ^ placeOrderU v i.2) • D i
    (∀ i j, X (i, j) ^ p = lam j • X (i, j+1)) →
    TateCoordinates (ULift.up π) p (endUp ∘ X) (ULift.up ∘ lam) K →
    Z 0 = 1 ∧ (∀ a b, Z a * Z b = algebraMap B V (barMul M a b) • Z (a+b)) ∧
    Nonempty (TateCoordinates (ULift.up π) p
      (endUp ∘ fun i : Idx => Z (Pi.single i.1 (p^i.2)))
      (fun j => ULift.up (algebraMap B V (barLambda M p j))) K) := by
  intro X hpow hK
  have hreg : IsSMulRegular T π := smul_right_injective _ hπ.ne_zero
  obtain ⟨hr, hs, he⟩ := completedTensorFacts π J hJ hreg
  have h0 : Z 0 = 1 := by
    apply he
    intro x
    rw [hZ, (Y).op_zero]
    rfl
  have hm (a b) : Z a * Z b = algebraMap B V (barMul M a b) • Z (a+b) := by
    apply he
    intro x
    rw [mul_apply_eq_comp, hZ, hZ, (Y).comp, hs, LinearMap.smul_apply, hZ]
    rfl
  refine ⟨h0, hm, ?_⟩
  choose u hu using fun j => show ∃ u : Vˣ,
    π ^ placeOrderU v j * ↑u = algebraMap B V (scalarFactorial M (p^j)) from
      factorialUnit M sg.liesOver π hπ j
  have hsingle (i : Idx) : Z (Pi.single i.1 (p^i.2)) = (u i.2 : V) • X i := by
    apply he
    intro x
    rcases i with ⟨i, j⟩
    dsimp only [X]
    rw [hZ, scalarOp_single, hs, ← hu, mul_smul, LinearMap.smul_apply, LinearMap.smul_apply, hD,
      smul_comm (π ^ _)]
  refine rescaleUp π p (residueChar_prime v).pos u X
    (fun i => Z (Pi.single i.1 (p^i.2))) lam
    (fun j => algebraMap B V (barLambda M p j)) hsingle ?_ hK
  rintro ⟨i, j⟩ a
  have hp := barPower M Z h0 hm i p j
  rw [hsingle (i, j), hsingle (i, j+1), smul_pow, hpow, smul_smul,
    smul_smul (algebraMap B V (barLambda M p j))] at hp
  have := completeExtendedIdeal π J (by rw [hJ, Ideal.map_span, Set.image_singleton])
  obtain ⟨d, hd, hd', _⟩ := completedTaylor π J hJ ch.frame p D hD
  have hx : X (i, j+1) ((φ (ch.pres (MvPolynomial.X i))) ^ (p^(j+1))) =
      π ^ placeOrderU v (j+1) • (1 : A) := by
    dsimp only [X]
    rw [LinearMap.smul_apply, hd']
    have hh := (hd i).pow (p^(j+1)) (p^(j+1))
    rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] at hh
    exact congrArg ((π ^ placeOrderU v (j+1)) • ·) hh
  rw [smul_smul, smul_smul]
  exact testScalar π hr _ _ _ hx _ _ hp a

end Normalize

end Masullo.ADIII.IntegralTate
