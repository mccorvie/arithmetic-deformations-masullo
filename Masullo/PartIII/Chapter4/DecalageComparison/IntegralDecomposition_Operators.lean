module

public import Masullo.PartIII.Chapter4.DecalageComparison.PlaceParameters
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Operators_Imports

/-! The divided Taylor action in Complete (III.4.5.2.1)–(III.4.5.2.2), p. 345. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open NumberField IsDedekindDomain
open scoped TensorProduct

section Extension

variable {B V R : Type} [CommRing B] [CommRing V] [CommRing R] [Algebra B V] [Algebra B R]

private def completeEnd (I : Ideal V) (T : Type) [AddCommGroup T] [Module V T] :
    Module.End V T →+* Module.End V (AdicCompletion I T) where
  toFun f := (AdicCompletion.map I f).restrictScalars V
  map_one' := by
    change (AdicCompletion.map I (LinearMap.id (M := T))).restrictScalars V = _
    rw [AdicCompletion.map_id]
    rfl
  map_mul' f g := LinearMap.ext fun x => (AdicCompletion.map_comp_apply I g f x).symm
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

/-- Extend all the linear operators at once, preserving composition, by flat base change
and then completion. The ideal in the tensor algebra is the extension of the scalar ideal. -/
theorem extendFrameEnd (I : Ideal V) (J : Ideal (V ⊗[B] R))
    (hJ : J = I.map (algebraMap V (V ⊗[B] R))) :
    ∃ Φ : Module.End B R →+* Module.End V (AdicCompletion J (V ⊗[B] R)),
      ∀ f x, Φ f (algebraMap _ _ (1 ⊗ₜ[B] x : V ⊗[B] R)) =
        algebraMap _ _ (1 ⊗ₜ[B] f x : V ⊗[B] R) := by
  subst J
  let T := V ⊗[B] R
  let e := AdicCompletion.mapAlgebraMapLinearEquiv I T T
  refine ⟨e.conjRingEquiv.toRingHom.comp
    ((completeEnd I T).comp (Module.End.baseChangeHom B V R).toRingHom), fun f x => ?_⟩
  let J := I.map (algebraMap V T)
  change e (AdicCompletion.map I (f.baseChange V)
    (e.symm (AdicCompletion.of J T (1 ⊗ₜ[B] x)))) = AdicCompletion.of J T (1 ⊗ₜ[B] f x)
  rw [AdicCompletion.mapAlgebraMapLinearEquiv_symm_of, AdicCompletion.map_of,
    LinearMap.baseChange_tmul, AdicCompletion.mapAlgebraMapLinearEquiv_of]

end Extension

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

variable [Module.IsTorsionFree (𝓞 H) R]

include M in
private theorem dir_comp (i : Fin l) (m n : ℕ) :
    D i m * D i n = (m+n).choose m • D i (m+n) := by
  ext x
  have h := (trivialConnectionOperators M t.ofFrameTaylor).comp (Pi.single i m) (Pi.single i n) x
  rw [← Pi.single_add, scalarOp_single, scalarOp_single, scalarOp_single, map_smul,
    Finset.prod_eq_single i, Pi.single_eq_same, Pi.single_eq_same, smul_smul, smul_smul,
    ramifiedAddCoeff_spec, mul_assoc, mul_comm ((m+n).choose m : 𝓞 H), mul_smul (_ * _) ((m+n).choose m : 𝓞 H),
    Nat.cast_smul_eq_nsmul] at h
  · exact smul_right_injective R (mul_ne_zero (scalarFactorial_ne_zero M m)
      (scalarFactorial_ne_zero M n)) h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    simpa only [zero_add, Nat.choose_zero_right, Nat.cast_one, scalarFactorial_zero, mul_one]
      using ramifiedAddCoeff_spec M 0 0
  · exact fun h => (h (Finset.mem_univ _)).elim

include M in
private theorem dir_commute (i j : Fin l) (m n : ℕ) : Commute (D i m) (D j n) := by
  let C := trivialConnectionOperators M t.ofFrameTaylor
  have hsym (a b : ℕ) : ramifiedAddCoeff M a b = ramifiedAddCoeff M b a := by
    apply mul_right_cancel₀ (scalarFactorial_ne_zero M (a + b))
    rw [ramifiedAddCoeff_spec, add_comm, ramifiedAddCoeff_spec, Nat.choose_symm_add, add_comm]
    ac_rfl
  apply LinearMap.ext
  intro x
  have h : C.op (Pi.single i m) (C.op (Pi.single j n) x) =
      C.op (Pi.single j n) (C.op (Pi.single i m) x) := by
    rw [C.comp, C.comp, add_comm]
    exact congrArg (· • _) (Finset.prod_congr rfl fun _ _ => hsym _ _)
  dsimp only [C] at h
  rw [scalarOp_single, scalarOp_single, scalarOp_single, scalarOp_single, map_smul,
    map_smul, smul_smul, smul_smul, mul_comm (scalarFactorial M n)] at h
  exact smul_right_injective R (mul_ne_zero (scalarFactorial_ne_zero M m)
    (scalarFactorial_ne_zero M n)) h

end Frame

section Coefficients

/-- The integer multiplying the Hasse operator of order kb in the k-th power of
the order-b operator, written without division. -/
private def iterateFactor (b k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, ((i+1)*b).choose b

private theorem iterateFactor_factorial (b k : ℕ) :
    iterateFactor b k * b.factorial ^ k = (k * b).factorial := by
  induction k with
  | zero => simp only [iterateFactor, Finset.range_zero, Finset.prod_empty,
      pow_zero, mul_one, zero_mul, Nat.factorial_zero]
  | succ k ih =>
    rw [iterateFactor, Finset.prod_range_succ, pow_succ,
      ← iterateFactor, Nat.succ_mul]
    calc
      _ = (k * b + b).choose b * b.factorial *
          (iterateFactor b k * b.factorial ^ k) := by ac_rfl
      _ = _ := by
        rw [ih, mul_right_comm _ b.factorial, Nat.add_choose_mul_factorial_mul_factorial]

private theorem iterateFactor_primeMultiplicity {p : ℕ} (hp : p.Prime) (j : ℕ) :
    multiplicity p (iterateFactor (p ^ j) p) = 1 := by
  have hfact := iterateFactor_factorial (p ^ j) p
  have hfin : FiniteMultiplicity p (iterateFactor (p ^ j) p * (p ^ j).factorial ^ p) := by
    rw [hfact]
    exact Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos _⟩
  have hm := congrArg (multiplicity p) hfact
  have hsum : (∑ i ∈ Finset.range (j + 1), p ^ i) =
      p * (∑ i ∈ Finset.range j, p ^ i) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_succ', pow_zero, add_comm]
  rw [multiplicity_mul hp.prime hfin, multiplicity_pow hp.prime,
    ← pow_succ' p j, hp.multiplicity_factorial_pow (n := j),
    hp.multiplicity_factorial_pow (n := j + 1), hsum] at hm
  exact Nat.add_right_cancel (hm.trans (Nat.add_comm _ 1))

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "V" => w.adicCompletionIntegers H

/-- The uniformizer order of the rational prime in the completed ground ring. -/
theorem residueChar_associated (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) :
    Associated (π ^ v.asIdeal.ramificationIdx ℤ) (residueChar v : V) := by
  have hp := residueChar_prime v
  have hn : (residueChar v : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨e, hspan⟩ :=
    v.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := F) hn
  have hv := v.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hspan
  have hv' : Valued.v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F (residueChar v : 𝓞 F))) = WithZero.exp (-(e : ℤ)) := by
    rw [v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
    exact hv
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hn,
    ← ramificationIdx_eq_multiplicity_residueChar v, WithZero.exp_inj] at hv'
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  rw [map_natCast, ht.maximalIdeal_eq, (by omega : e = v.asIdeal.ramificationIdx ℤ)] at hspan
  have hm := congrArg (Ideal.map sg.intMap) hspan
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, localUniformizer_span_eq_maximalIdeal sg t ht, hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow] at hm
  exact Ideal.span_singleton_eq_span_singleton.mp hm.symm

/-- The residue characteristic vanishes modulo the uniformizer, while every
nonzero base-p digit lifts to a unit in the local coefficient ring. -/
theorem placeDigitUnits (sg : LocalGround g v w) (π : V) (hπ : Irreducible π)
    [NeZero (residueChar v)] :
    π ∣ (residueChar v : V) ∧ ∀ d : Fin (residueChar v), d ≠ 0 → IsUnit (d.val : V) := by
  refine ⟨(dvd_pow_self π (v.asIdeal.ramificationIdx_pos ℤ).ne').trans
    (residueChar_associated sg π hπ).dvd, fun d hd => ?_⟩
  have hu : IsUnit (d.val : v.adicCompletionIntegers F) := by
    rw [v.isUnit_natCast_adicCompletionIntegers_iff, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, CharP.cast_eq_zero_iff _ (residueChar v)]
    exact fun h => d.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun e => hd (Fin.ext e))) h)
  simpa only [map_natCast] using hu.map sg.intMap

private theorem iterateFactor_associated (sg : LocalGround g v w)
    (π : V) (hπ : Irreducible π) (j : ℕ) :
    Associated (π ^ v.asIdeal.ramificationIdx ℤ)
      (iterateFactor (residueChar v ^ j) (residueChar v) : V) := by
  let p := residueChar v
  let C := iterateFactor (p ^ j) p
  have hp : p.Prime := residueChar_prime v
  have hmult : padicValNat p C = 1 :=
    Nat.padicValNat_def.trans (iterateFactor_primeMultiplicity hp j)
  have hC : C = C.divMaxPow p * p := by
    have h := Nat.divMaxPow_mul_pow_padicValNat p C
    rw [hmult, pow_one] at h
    exact h.symm
  have hC₀ : C ≠ 0 := by
    intro h
    have hfac := iterateFactor_factorial (p ^ j) p
    change C * _ = _ at hfac
    rw [h, zero_mul] at hfac
    exact Nat.factorial_ne_zero _ hfac.symm
  have hu : IsUnit (C.divMaxPow p : v.adicCompletionIntegers F) := by
    rw [v.isUnit_natCast_adicCompletionIntegers_iff, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, CharP.cast_eq_zero_iff _ (residueChar v)]
    exact Nat.not_dvd_divMaxPow hp.one_lt hC₀
  have hu' : IsUnit (C.divMaxPow p : V) := by simpa only [map_natCast] using hu.map sg.intMap
  change Associated _ (C : V)
  rw [hC, Nat.cast_mul, mul_comm]
  exact (residueChar_associated sg π hπ).trans (associated_mul_unit_right _ _ hu')

private theorem relationScalar (sg : LocalGround g v w) (π : V) (hπ : Irreducible π) (j : ℕ) :
    let p := residueChar v
    ∃ a : V, Associated a
        (π ^ (v.asIdeal.ramificationIdx ℤ - if v.asIdeal.inertiaDeg ℤ ∣ j+1 then 1 else 0)) ∧
      (π ^ placeOrderU v j) ^ p * (iterateFactor (p ^ j) p : V) = a * π ^ placeOrderU v (j+1) := by
  intro p
  let e := v.asIdeal.ramificationIdx ℤ
  let d := if v.asIdeal.inertiaDeg ℤ ∣ j+1 then 1 else 0
  have hd : d ≤ e := by
    have he : 0 < e := v.asIdeal.ramificationIdx_pos ℤ
    dsimp only [d]
    split_ifs <;> omega
  obtain ⟨u, hu⟩ := iterateFactor_associated sg π hπ j
  refine ⟨π ^ (e-d) * ↑u, Associated.symm ⟨u, rfl⟩, ?_⟩
  have hs : placeOrderU v (j+1) = p * placeOrderU v j + d :=
    placeU_succ (residueChar_prime v) (v.asIdeal.inertiaDeg_pos ℤ) j
  change _ * (iterateFactor (residueChar v ^ j) (residueChar v) : V) = _
  rw [← hu, ← pow_mul, mul_right_comm _ (u : V), ← pow_add,
    ← mul_assoc, ← pow_add, hs]
  rw [Nat.mul_comm (placeOrderU v j)]
  congr 2
  omega

end Coefficients

section Relations

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {R : Type} [CommRing R] [Algebra (𝓞 H) R] [Module.IsTorsionFree (𝓞 H) R]
variable {l : ℕ} {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "V" => w.adicCompletionIntegers H
local notation "D" => frameTaylorDir t.ofFrameTaylor

include M in
private theorem dir_pow (i : Fin l) (b k : ℕ) :
    D i b ^ k = iterateFactor b k • D i (k*b) := by
  induction k with
  | zero =>
    rw [pow_zero, iterateFactor, Finset.range_zero, Finset.prod_empty, one_smul, zero_mul]
    symm
    exact LinearMap.ext fun y => (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (t.origin i y)
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm, dir_comp M, smul_smul, iterateFactor, iterateFactor,
      Finset.prod_range_succ, Nat.succ_mul, Nat.add_comm b]

include M in
/-- Paper: Complete (III.4.5.2.1)–(III.4.5.2.2), p. 345. For any extension of the
endomorphism action the Taylor operators scaled by the prescribed powers commute and
satisfy the Tate relations, with the indicated scalar valuations. -/
theorem scaledTaylorRelations (sg : LocalGround g v w) (π : V) (hπ : Irreducible π)
    {A : Type} [AddCommGroup A] [Module V A] (Φ : Module.End (𝓞 H) R →+* Module.End V A) :
    let p := residueChar v
    let X := fun q : Fin l × ℕ => (π ^ placeOrderU v q.2) • Φ (D q.1 (p ^ q.2))
    ∃ lam : ℕ → V, (∀ j, Associated (lam j)
        (π ^ (v.asIdeal.ramificationIdx ℤ - if v.asIdeal.inertiaDeg ℤ ∣ j+1 then 1 else 0))) ∧
      (∀ i j, Commute (X i) (X j)) ∧
      (∀ i j, X (i,j) ^ p = lam j • X (i,j+1)) := by
  intro p X
  choose lam hlam hscalar using relationScalar sg π hπ
  refine ⟨lam, hlam, fun i j => ?_, fun i j => ?_⟩
  · exact (((dir_commute M t i.1 j.1 (p ^ i.2) (p ^ j.2)).map Φ).smul_left _).smul_right _
  · dsimp only [X, p]
    rw [smul_pow, ← map_pow, dir_pow M, map_nsmul, ← Nat.cast_smul_eq_nsmul V,
      smul_smul, hscalar, ← pow_succ', smul_smul]

end Relations

end Masullo.ADIII.IntegralTate
