module

public import Masullo.PartIII.Chapter4.DecalageComparison.GeneralComparison
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-! Complete, Part III, Chapter 4, §III.4.5.5, Proposition III.4.5.5.2, pp. 354–355. The first
cohomology of the affine line `R = B[x]` in a single polynomial weight `n`, computed on the actual
divided-diagonal complex `frameDividedComplex M (polynomialChart H 1)` (the special fibre `C_0(R)`
of the completed ramified crystalline diagonal; completion commutes with the finite direct summand
of a fixed weight, `(III.4.5.4.4)`), and the map induced on it by the linear-part map `ψ` of the
comparison `ε` of (III.4.5.1.5) (`IsLinearPartMap`), against the ordinary de Rham complex.

All standing hypotheses are explicit arguments. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section WeightPieces

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- The coefficient of a sum of normalized divided-difference cochains is the sum of the
coefficients. -/
theorem dividedDiffCochainsCoeff_add' {N : Type*} [AddCommGroup N] [Module (𝓞 H) N] {l a : ℕ}
    (u v : dividedDiffCochains M N l a) (νs : Fin a → NonzeroMultiIndex l) :
    dividedDiffCochainsCoeff M (u + v) νs =
      dividedDiffCochainsCoeff M u νs + dividedDiffCochainsCoeff M v νs := by
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  rw [← congrFun (he (u + v)) νs, ← congrFun (he u) νs, ← congrFun (he v) νs, map_add]
  rfl

/-- The coefficient of a scalar multiple of a normalized divided-difference cochain. -/
theorem dividedDiffCochainsCoeff_smul' {N : Type*} [AddCommGroup N] [Module (𝓞 H) N] {l a : ℕ}
    (r : 𝓞 H) (u : dividedDiffCochains M N l a) (νs : Fin a → NonzeroMultiIndex l) :
    dividedDiffCochainsCoeff M (r • u) νs = r • dividedDiffCochainsCoeff M u νs := by
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := N) (l := l) (a := a)
  rw [← congrFun (he (r • u)) νs, ← congrFun (he u) νs, map_smul]
  rfl

/-- The total polynomial weight `∑_j ∑_i (β_j)_i` of a tuple of increments
`Z_1^{⟨β_1⟩} ⋯ Z_a^{⟨β_a⟩}`, every variable `x_i` and every increment `Z_{j,i}` having weight one. -/
@[expose] def incrementWeight {l a : ℕ} (βs : Fin a → NonzeroMultiIndex l) : ℕ :=
  ∑ j, ∑ i, (βs j).1 i

/-- Characterizing equation for `incrementWeight`. -/
theorem incrementWeight_def {l a : ℕ} (βs : Fin a → NonzeroMultiIndex l) :
    incrementWeight βs = ∑ j, ∑ i, (βs j).1 i := by rfl

/-- Paper: Complete §III.4.5.4, (III.4.5.4.4), p. 352. The cochains of **polynomial weight `n`**
of the polynomial algebra `B[x_1, …, x_l]`: the coefficient of `Z_1^{⟨β_1⟩} ⋯ Z_a^{⟨β_a⟩}` is a
homogeneous polynomial in `x` of degree `n - ∑ β_j`, and vanishes when `∑ β_j > n`. -/
@[expose] def polyWeightRaw (l n a : ℕ) :
    Submodule (𝓞 H) (dividedDiffCochains M (MvPolynomial (Fin l) (𝓞 H)) l a) where
  carrier := {u | ∀ βs : Fin a → NonzeroMultiIndex l,
    (n < incrementWeight βs → dividedDiffCochainsCoeff M u βs = 0) ∧
    dividedDiffCochainsCoeff M u βs ∈
      MvPolynomial.homogeneousSubmodule (Fin l) (𝓞 H) (n - incrementWeight βs)}
  zero_mem' := fun βs ↦ ⟨fun _ ↦ dividedDiffCochainsCoeff_zero M βs, by
    rw [dividedDiffCochainsCoeff_zero M βs]; exact Submodule.zero_mem _⟩
  add_mem' := fun {u v} hu hv βs ↦ by
    refine ⟨fun hn ↦ ?_, ?_⟩
    · rw [dividedDiffCochainsCoeff_add', (hu βs).1 hn, (hv βs).1 hn, add_zero]
    · rw [dividedDiffCochainsCoeff_add' M u v βs]
      exact Submodule.add_mem _ (hu βs).2 (hv βs).2
  smul_mem' := fun r {u} hu βs ↦ by
    refine ⟨fun hn ↦ ?_, ?_⟩
    · rw [dividedDiffCochainsCoeff_smul', (hu βs).1 hn, smul_zero]
    · rw [dividedDiffCochainsCoeff_smul' M r u βs]
      exact Submodule.smul_of_tower_mem _ r (hu βs).2

/-- Paper: Complete §III.4.5.4, (III.4.5.4.4), p. 352. The part of polynomial weight `n` of the
degree-`a` term of the divided-diagonal complex of the affine line `B[x]`
(`frameDividedComplex M (polynomialChart H 1)`), a `B`-submodule of `X^a`. It is a finite direct
summand, zero for `a > n`. -/
@[expose] def lineWeightPart (n a : ℕ) :
    Submodule (𝓞 H) ((frameDividedComplex M (polynomialChart H 1)).X a) :=
  (polyWeightRaw M 1 n a).map
    (eqToHom (frameDividedComplex_X M (polynomialChart H 1) a).symm).hom

/-- Characterizing equation for `lineWeightPart`. -/
theorem lineWeightPart_def (n a : ℕ) :
    lineWeightPart M n a =
      (polyWeightRaw M 1 n a).map
        (eqToHom (frameDividedComplex_X M (polynomialChart H 1) a).symm).hom := by rfl

/-- Paper: Complete Proposition III.4.5.5.2, p. 354. The one-cocycles of weight `n` of the divided
diagonal of the affine line: weight-`n` degree-one cochains killed by the differential. -/
@[expose] def lineWeightCycles (n : ℕ) :
    Submodule (𝓞 H) ((frameDividedComplex M (polynomialChart H 1)).X 1) :=
  lineWeightPart M n 1 ⊓ LinearMap.ker ((frameDividedComplex M (polynomialChart H 1)).d 1 2).hom

/-- Characterizing equation for `lineWeightCycles`. -/
theorem lineWeightCycles_def (n : ℕ) :
    lineWeightCycles M n =
      lineWeightPart M n 1 ⊓
        LinearMap.ker ((frameDividedComplex M (polynomialChart H 1)).d 1 2).hom := by rfl

/-- Paper: Complete Proposition III.4.5.5.2, p. 354. The one-boundaries of weight `n`: the image of
the weight-`n` degree-zero cochains under the differential (generated by `Δ_n`). -/
@[expose] def lineWeightBoundaries (n : ℕ) :
    Submodule (𝓞 H) ((frameDividedComplex M (polynomialChart H 1)).X 1) :=
  (lineWeightPart M n 0).map ((frameDividedComplex M (polynomialChart H 1)).d 0 1).hom

/-- Characterizing equation for `lineWeightBoundaries`. -/
theorem lineWeightBoundaries_def (n : ℕ) :
    lineWeightBoundaries M n =
      (lineWeightPart M n 0).map ((frameDividedComplex M (polynomialChart H 1)).d 0 1).hom := by
  rfl

/-- Paper: Complete Proposition III.4.5.5.2, p. 354. The first cohomology `H¹` in polynomial weight
`n` of the divided diagonal of the affine line: weight-`n` cycles modulo weight-`n` boundaries
(a `B`-module, structured type: `def` with the instances by `inferInstanceAs`). -/
@[expose] def lineWeightH1 (n : ℕ) : Type :=
  ↥(lineWeightCycles M n) ⧸ (lineWeightBoundaries M n).comap (lineWeightCycles M n).subtype

instance instAddCommGroupLineWeightH1 (n : ℕ) : AddCommGroup (lineWeightH1 M n) :=
  inferInstanceAs (AddCommGroup
    (↥(lineWeightCycles M n) ⧸ (lineWeightBoundaries M n).comap (lineWeightCycles M n).subtype))

instance instModuleLineWeightH1 (n : ℕ) : Module (𝓞 H) (lineWeightH1 M n) :=
  inferInstanceAs (Module (𝓞 H)
    (↥(lineWeightCycles M n) ⧸ (lineWeightBoundaries M n).comap (lineWeightCycles M n).subtype))

/-- The class in `lineWeightH1` of a weight-`n` cycle. -/
@[expose] def lineWeightClass (n : ℕ) (z : lineWeightCycles M n) : lineWeightH1 M n :=
  Submodule.Quotient.mk (p := (lineWeightBoundaries M n).comap (lineWeightCycles M n).subtype) z

end WeightPieces

section LineArithmetic

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

open HeightOneSpectrum in
private theorem sw340_r34_residueChar_unit_pow (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) :
    ∃ u : (w.adicCompletionIntegers H)ˣ,
      (residueChar v : w.adicCompletionIntegers H) = (u : w.adicCompletionIntegers H) *
        π ^ v.asIdeal.ramificationIdx ℤ := by
  let V := w.adicCompletionIntegers H
  let E := w.adicCompletion H
  let p := residueChar v
  let e := v.asIdeal.ramificationIdx ℤ
  let : w.asIdeal.LiesOver v.asIdeal := s.liesOver
  let : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := g.unramified w
  have hp : Valued.v (p : E) = (WithZero.exp (-1 : ℤ)) ^ e := by
    have heq := intValuation_liesOver v w (p : 𝓞 F)
    rw [Ideal.ramificationIdx_eq_one, pow_one,
      map_natCast (algebraMap (𝓞 F) (𝓞 H))] at heq
    have hpval : Valued.v (p : E) = w.valuation H (algebraMap (𝓞 H) H (p : 𝓞 H)) := by
      calc
        Valued.v (p : E) = Valued.v (algebraMap (𝓞 H) E (p : 𝓞 H)) :=
          congrArg (fun x : E ↦ Valued.v x) (map_natCast (algebraMap (𝓞 H) E) p).symm
        _ = _ := w.valuedAdicCompletion_eq_valuation (K := H) (p : 𝓞 H)
    rw [hpval, valuation_of_algebraMap, ← heq]
    have hpne : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (residueChar_prime v).ne_zero
    rw [intValuation_eq_exp_neg_multiplicity v hpne, ← ramificationIdx_eq_multiplicity_residueChar v]
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have hπv : Valued.v (π : E) = WithZero.exp (-1 : ℤ) :=
    w.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  have hval : Valued.v ((p : E) / (π : E) ^ e) = 1 := by
    rw [map_div₀, map_pow, hp, hπv, div_self (pow_ne_zero _ WithZero.exp_ne_zero)]
  let b : V := ⟨(p : E) / (π : E) ^ e, (mem_adicCompletionIntegers _ _ _).mpr hval.le⟩
  have hb : IsUnit b := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hval
  refine ⟨hb.unit, ?_⟩
  rw [hb.unit_spec]
  apply V.subtype_injective
  rw [map_mul, map_natCast, map_pow]
  exact (div_mul_cancel₀ _ (pow_ne_zero _ (fun h ↦ hπ.ne_zero (V.subtype_injective h)))).symm

open HeightOneSpectrum in
private theorem sw340_r34_natCast_unit (s : LocalGround g v w) {m : ℕ}
    (hm : ¬ residueChar v ∣ m) : IsUnit (m : w.adicCompletionIntegers H) := by
  let : w.asIdeal.LiesOver v.asIdeal := s.liesOver
  let : CharP (𝓞 F ⧸ v.asIdeal) (residueChar v) := ringChar.charP _
  apply (w.isUnit_natCast_adicCompletionIntegers_iff (K := H) m).mpr
  rw [← map_natCast (algebraMap (𝓞 F) (𝓞 H)), ← Ideal.mem_comap]
  change (m : 𝓞 F) ∉ w.asIdeal.under (𝓞 F)
  rw [← Ideal.over_def w.asIdeal v.asIdeal, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast, CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (residueChar v)]
  exact hm

private theorem sw340_r34_natCast_unit_pow {V : Type*} [CommRing V] {p e m : ℕ} {π : V}
    (hp : p.Prime) (hm : m ≠ 0) (u : Vˣ) (hpu : (p : V) = (u : V) * π ^ e)
    (hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : V)) :
    ∃ b : Vˣ, (m : V) = (b : V) * π ^ (e * m.factorization p) := by
  obtain ⟨b, hb⟩ := hunit _ (Nat.not_dvd_ordCompl hp hm)
  refine ⟨u ^ m.factorization p * b, ?_⟩
  have h := congrArg (fun k : ℕ ↦ (k : V)) (Nat.ordProj_mul_ordCompl_eq_self m p)
  simp only [Nat.cast_mul, Nat.cast_pow, hpu, mul_pow, ← pow_mul] at h
  rw [Units.val_mul, Units.val_pow_eq_pow_val, hb]
  exact h.symm.trans (mul_right_comm _ _ _)

private theorem sw340_r34_scaled_boundary_cocycle {V : Type*} [CommRing V] [IsDomain V]
    {n : ℕ} {s z : ℕ → V} {b : V} (hb : b ≠ 0)
    (hmul : ∀ k, b * z k = if 1 ≤ k ∧ k ≤ n then (n.choose k : V) * s k else 0)
    (r : V) (i j : ℕ) (hj : 0 < j) (hij : i + j ≤ n) :
    r * z j * ((n - j).choose i : V) * s (i + j) =
      r * z (i + j) * ((i + j).choose i : V) * s j := by
  have h₁ := hmul j
  rw [ite_eq_left (by omega)] at h₁
  have h₂ := hmul (i + j)
  rw [ite_eq_left (by omega)] at h₂
  have hc := congrArg (fun k : ℕ ↦ (k : V))
    (Nat.choose_mul (n := n) (s := j) (k := i + j) (by omega))
  have hsym : (i + j).choose j = (i + j).choose i := by
    simpa only [show i + j - i = j by omega] using Nat.choose_symm (show i ≤ i + j by omega)
  simp only [Nat.cast_mul, show i + j - j = i by omega, hsym] at hc
  apply mul_left_cancel₀ hb
  calc
    _ = r * (b * z j) * ((n - j).choose i : V) * s (i + j) := by ac_rfl
    _ = r * (b * z (i + j)) * ((i + j).choose i : V) * s j := by
      rw [h₁, h₂]
      linear_combination -(r * s j * s (i + j)) * hc
    _ = _ := by ac_rfl

private theorem sw340_r34_normalized_cycles {V : Type*} [CommRing V] [IsDomain V]
    {n : ℕ} {s : ℕ → V} (hn : 1 ≤ n) (hs : ∀ k, s k ≠ 0)
    {z : ℕ → V} {b : V} (hb : b ≠ 0)
    (hmul : ∀ k, b * z k = if 1 ≤ k ∧ k ≤ n then (n.choose k : V) * s k else 0)
    (hunit : ∃ k, 1 ≤ k ∧ k ≤ n ∧ IsUnit (z k)) (y : ℕ → V) :
    ((∀ k, ¬ (1 ≤ k ∧ k ≤ n) → y k = 0) ∧
        ∀ i j, 0 < i → 0 < j → i + j ≤ n →
          y j * ((n - j).choose i : V) * s (i + j) =
            y (i + j) * ((i + j).choose i : V) * s j) ↔
      ∃! r : V, r • z = y := by
  have hz (k : ℕ) (hk : ¬ (1 ≤ k ∧ k ≤ n)) : z k = 0 := by
    apply mul_left_cancel₀ hb
    rw [hmul, ite_eq_right hk, mul_zero]
  have hzn : b * z n = s n := by
    rw [hmul, ite_eq_left ⟨hn, le_rfl⟩, Nat.choose_self, Nat.cast_one, one_mul]
  have hzn0 : z n ≠ 0 := fun h ↦ hs n (by simpa only [h, mul_zero] using hzn.symm)
  constructor
  · rintro ⟨hys, hy⟩
    have hy' (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) : y k * z n = y n * z k := by
      rcases eq_or_lt_of_le hk₂ with rfl | hlt
      · rfl
      have hsum : n - k + k = n := Nat.sub_add_cancel hk₂
      have h := hy (n - k) k (by omega) (by omega) (by omega)
      have hmk := hmul k
      rw [ite_eq_left ⟨hk₁, hk₂⟩] at hmk
      rw [hsum, Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_symm hk₂,
        ← hzn, mul_assoc (y n), ← hmk] at h
      apply mul_left_cancel₀ hb
      calc
        b * (y k * z n) = y k * (b * z n) := by ac_rfl
        _ = y n * (b * z k) := h
        _ = b * (y n * z k) := by ac_rfl
    obtain ⟨k, hk₁, hk₂, u, hu⟩ := hunit
    let r := y k * (↑u⁻¹ : V)
    have hr : r * z k = y k := by
      dsimp only [r]
      rw [← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hrn : r * z n = y n := by
      have h := hy' k hk₁ hk₂
      rw [← hr] at h
      apply mul_right_cancel₀ (show z k ≠ 0 from hu ▸ u.ne_zero)
      calc
        r * z n * z k = r * z k * z n := by ac_rfl
        _ = y n * z k := h
    have heq : r • z = y := by
      funext j
      change r * z j = y j
      by_cases hj : 1 ≤ j ∧ j ≤ n
      · apply mul_right_cancel₀ hzn0
        calc
          r * z j * z n = r * z n * z j := by ac_rfl
          _ = y j * z n := by rw [hrn, hy' j hj.1 hj.2]
      · rw [hz j hj, hys j hj, mul_zero]
    refine ⟨r, heq, fun a ha ↦ mul_right_cancel₀ hzn0 ?_⟩
    exact (congrFun ha n).trans (congrFun heq n).symm
  · rintro ⟨r, rfl, -⟩
    refine ⟨fun k hk ↦ ?_, fun i j _ hj hij ↦ ?_⟩
    · change r * z k = 0
      rw [hz k hk, mul_zero]
    · exact sw340_r34_scaled_boundary_cocycle hb hmul r i j hj hij

private theorem sw340_r34_normalize_boundary {V : Type*} [CommRing V]
    (π : V) (p e f t : ℕ) (hn : 1 ≤ p ^ t)
    (hfact : ∀ k, 1 ≤ k ∧ k ≤ p ^ t →
      ∃ b : Vˣ, ((p ^ t).choose k : V) * π ^ qFactorialVal (p ^ f) k =
        (b : V) * π ^ (e * ((p ^ t).choose k).factorization p + qFactorialVal (p ^ f) k)) :
    ∃ z : ℕ → V,
      (∀ k, π ^ placeA p e f t * z k =
        if 1 ≤ k ∧ k ≤ p ^ t then ((p ^ t).choose k : V) * π ^ qFactorialVal (p ^ f) k else 0) ∧
      ∃ k, 1 ≤ k ∧ k ≤ p ^ t ∧ IsUnit (z k) := by
  classical
  let n := p ^ t
  let W := qFactorialVal (p ^ f)
  let a := placeA p e f t
  let E (k : ℕ) := e * (n.choose k).factorization p + W k
  have hmin : a = sInf {m | ∃ k, 1 ≤ k ∧ k ≤ n ∧ m = E k} := placeA_def p e f t
  obtain ⟨k₀, hk₀₁, hk₀₂, hE₀⟩ : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a = E k := by
    rw [hmin]
    exact Nat.sInf_mem (s := {m | ∃ k, 1 ≤ k ∧ k ≤ n ∧ m = E k}) ⟨E 1, 1, le_rfl, hn, rfl⟩
  have hle (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : a ≤ E k := by
    rw [hmin]
    exact Nat.sInf_le ⟨k, hk.1, hk.2, rfl⟩
  let b (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) := (hfact k hk).choose
  let z (k : ℕ) : V := if hk : 1 ≤ k ∧ k ≤ n then (b k hk : V) * π ^ (E k - a) else 0
  have hz (k : ℕ) :
      π ^ a * z k = if 1 ≤ k ∧ k ≤ n then (n.choose k : V) * π ^ W k else 0 := by
    dsimp only [z]
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [dite_eq_left hk, ite_eq_left hk, (hfact k hk).choose_spec, mul_left_comm,
        ← pow_add, Nat.add_sub_of_le (hle k hk)]
    · rw [dite_eq_right hk, ite_eq_right hk, mul_zero]
  have hunit : IsUnit (z k₀) := by
    dsimp only [z]
    rw [dite_eq_left ⟨hk₀₁, hk₀₂⟩, ← hE₀, Nat.sub_self, pow_zero, mul_one]
    exact (b k₀ ⟨hk₀₁, hk₀₂⟩).isUnit
  exact ⟨z, hz, k₀, hk₀₁, hk₀₂, hunit⟩

end LineArithmetic

section OrdinaryLineHelpers

private theorem sw340_r34_deRham_d_zero {B P : Type} [CommRing B] [CommRing P] [Algebra B P]
    (f : P) :
    ((KaehlerDifferential.deRhamComplex B P).d 0 1).hom
      ((exteriorPower.zeroEquiv P (Ω[P⁄B])).symm f) =
        exteriorPower.ιMulti P 1 (fun _ ↦ KaehlerDifferential.D B P f) := by
  let e₀ := exteriorPower.zeroEquiv P (Ω[P⁄B])
  let d := ((KaehlerDifferential.deRhamComplex B P).d 0 1).hom
  have he : e₀.symm f = f • exteriorPower.ιMulti P 0 (fun i ↦ Fin.elim0 i) := by
    apply e₀.injective
    simp only [LinearEquiv.apply_symm_apply, map_smul, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one, e₀]
  have hempty : (fun i : Fin 0 ↦ KaehlerDifferential.D B P ((fun _ : Fin 1 ↦ f) i.succ)) =
      fun i ↦ Fin.elim0 i :=
    funext fun i ↦ Fin.elim0 i
  have h := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := B) (B := P) 0 (fun _ ↦ f)
  rw [hempty] at h
  exact (congrArg d he).trans h

private theorem sw340_r34_derivative_coeff_dvd {B : Type} [CommRing B]
    {n : ℕ} (hn : 0 < n) {r : B} {f : MvPolynomial (Fin 1) B}
    (hp : MvPolynomial.pderiv (0 : Fin 1) f = r • MvPolynomial.X (0 : Fin 1) ^ (n - 1)) :
    r ∈ Ideal.span {(n : B)} := by
  classical
  let P := MvPolynomial (Fin 1) B
  have h := congrArg (fun a : P ↦ a.coeff (Finsupp.single (0 : Fin 1) (n - 1))) hp
  have hcast : ((n - 1 : ℕ) : B) + 1 = (n : B) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ ↦ (m : B)) (Nat.sub_add_cancel (show 1 ≤ n from hn))
  rw [MvPolynomial.coeff_pderiv, ← Finsupp.single_add, Finsupp.single_eq_same,
    Nat.sub_add_cancel hn, hcast, AddMonoidAlgebra.coeff_smul] at h
  have hc : (MvPolynomial.X (0 : Fin 1) ^ (n - 1)).coeff (Finsupp.single (0 : Fin 1) (n - 1)) = (1 : B) := by
    exact (MvPolynomial.coeff_X_pow (R := B) (0 : Fin 1) _ (n - 1)).trans (ite_eq_left rfl)
  change f.coeff (Finsupp.single (0 : Fin 1) n) * (n : B) =
    r • (MvPolynomial.X (0 : Fin 1) ^ (n - 1)).coeff (Finsupp.single (0 : Fin 1) (n - 1)) at h
  rw [hc, smul_eq_mul, mul_one] at h
  exact Ideal.mem_span_singleton.mpr ⟨_, h.symm.trans (mul_comm _ _)⟩

end OrdinaryLineHelpers

section InertWitness

open InfinitePlace

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem w356_12_self_gal : Subsingleton Gal(K/K) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hσ := σ.commutes x
    have hτ := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hσ hτ
    rw [hσ, hτ]⟩

private def w356_12_self_ground [IsPrincipalIdealRing (𝓞 K)] : Ground K K where
  abelian :=
    have : Subsingleton Gal(K/K) := w356_12_self_gal
    { is_comm.comm := fun _ _ ↦ Subsingleton.elim _ _ }
  unramified w := by
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ f₁ f₂ _ ↦ ?_
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext w.asIdeal.primeCompl ?_
    ext x
    exact (f₁.commutes x).trans (f₂.commutes x).symm
  infinitePlaces := IsUnramifiedAtInfinitePlaces.id K
  artin :=
    have : Subsingleton (ClassGroup (𝓞 K)) := by
      have h (z : ClassGroup (𝓞 K)) : z = 1 := by
        obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective z
        exact (ClassGroup.mk0_eq_one_iff I.property).mpr (IsPrincipalIdealRing.principal I.val)
      exact ⟨fun x y ↦ (h x).trans (h y).symm⟩
    have : Subsingleton Gal(K/K) := w356_12_self_gal
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  arithmetic v w _ := by
    intro x
    have hphi : (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x = x := rfl
    change (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x -
      x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
    rw [hphi]
    have hunder : w.asIdeal.under (𝓞 K) = w.asIdeal := Ideal.comap_id w.asIdeal
    rw [hunder]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]

private theorem w356_12_self_generators (g : Ground K K) [IsPrincipalIdealRing (𝓞 K)] :
    Nonempty (CoherentGenerators g) := by
  classical
  have hgen (u : HeightOneSpectrum (𝓞 K)) : ∃ y : 𝓞 K, Ideal.span {y} = u.asIdeal := by
    obtain ⟨y, hy⟩ := Submodule.IsPrincipal.principal u.asIdeal
    exact ⟨y, hy.symm⟩
  choose π hπ using hgen
  let : Subsingleton Gal(K/K) := w356_12_self_gal
  refine ⟨{ pi := π, generates := ?_, commute := ?_ }⟩
  · intro u
    rw [hπ]
    exact (Ideal.map_id u.asIdeal).symm
  · intro u t
    rw [show g.sigma (primeIdeal u) = 1 from Subsingleton.elim _ _,
      show g.sigma (primeIdeal t) = 1 from Subsingleton.elim _ _]
    exact mul_comm (π u) (π t)

private theorem w356_12_gaussian_pid :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 4 ℚ)) := by
  let K := CyclotomicField 4 ℚ
  let : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : discr K = -4 := by
    have h := IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 K
    norm_num at h ⊢
    exact h
  have hf : Module.finrank ℚ K = 2 := IsCyclotomicExtension.Rat.finrank 4 K
  have hc : nrComplexPlaces K = 1 :=
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [hd, hf, hc]
  have hπ := Real.pi_gt_three
  norm_num
  nlinarith

private theorem w356_12_gaussian_three :
    ∃ v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      residueChar v = 3 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 2 := by
  let K := CyclotomicField 4 ℚ
  let : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three
  obtain ⟨P⟩ := p.nonempty_primesOver (S := 𝓞 K)
  have hP : (P : Ideal (𝓞 K)).IsPrime := P.prop.1
  have hL : (P : Ideal (𝓞 K)).LiesOver p := P.prop.2
  have hmem : (3 : 𝓞 K) ∈ (P : Ideal (𝓞 K)) := by
    have h : (3 : ℤ) ∈ p := Ideal.mem_span_singleton_self _
    rwa [Ideal.over_def (P : Ideal (𝓞 K)) p, Ideal.mem_under, map_ofNat] at h
  have hne : (P : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact (by norm_num : (3 : 𝓞 K) ≠ 0) hmem
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hne⟩
  have hc : residueChar v = 3 := by
    have hcast : ((3 : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v) Nat.prime_three).mp
      ((CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (residueChar v) 3).mp hcast)
  have hoff : ¬ (3 : ℕ) ∣ 4 := by decide
  have ho : orderOf (3 : ZMod 4) = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact ⟨v, hc, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 3 K P hoff,
    (IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 K P hoff).trans ho⟩

private theorem w356_12_weight_map_nonzero {V U W : Type} [CommRing V] [IsDomain V]
    [AddCommGroup U] [Module V U] [AddCommGroup W] [Module V W]
    {π : V} (hπ : Irreducible π) {ε : U →ₗ[V] W} (h : weightComparison π 1 1 ε) : ε ≠ 0 := by
  obtain ⟨i, j, u, h⟩ := (weightComparison_def π 1 1 ε).mp h
  intro hε
  let x := i.symm (Ideal.Quotient.mk _ 1)
  have hx := h x 1 (i.apply_symm_apply _)
  have hzero : Ideal.Quotient.mk (Ideal.span {π ^ (1 + 1)}) ((u : V) * π) = 0 := by
    simpa only [hε, LinearMap.zero_apply, map_zero, mul_one, pow_one] using hx.symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  apply hπ.not_isUnit
  apply isUnit_of_dvd_unit _ u.isUnit
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ hπ.ne_zero
  calc
    π * (u : V) = (u : V) * π := mul_comm _ _
    _ = π ^ (1 + 1) * a := ha
    _ = π * (π * a) := by rw [pow_add, pow_one, mul_assoc]

end InertWitness

section LineProposition

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Proposition III.4.5.5.2, p. 355. The class of `x^{n-1} dx` in the weight-`n`
part of `Ω¹_{B[x]/B}`: the generator of `H¹` of the ordinary de Rham complex of the line in weight
`n` (the boundary of `x^n` is `n x^{n-1} dx`, so `H¹ = B/(n)` on this class, see
`smul_lineDxClass_mem_boundaries_iff`). The generator statements are for `n > 0` only: at `n = 0` the
truncated exponent `n - 1` gives the form `dx` of weight one. -/
@[expose] def lineDxClass (n : ℕ) :
    (KaehlerDifferential.deRhamComplex (𝓞 H) (polynomialChart H 1).ring.obj).X 1 :=
  ((polynomialChart H 1).pres (MvPolynomial.X (0 : Fin 1)) ^ (n - 1)) •
    exteriorPower.ιMulti (polynomialChart H 1).ring.obj 1
      (fun _ ↦ KaehlerDifferential.D (𝓞 H) (polynomialChart H 1).ring.obj
        ((polynomialChart H 1).pres (MvPolynomial.X (0 : Fin 1))))

/-- Characterizing equation for `lineDxClass` in positive weight `n`. -/
theorem lineDxClass_def {n : ℕ} (_hn : 0 < n) :
    lineDxClass (H := H) n =
      ((polynomialChart H 1).pres (MvPolynomial.X (0 : Fin 1)) ^ (n - 1)) •
        exteriorPower.ιMulti (polynomialChart H 1).ring.obj 1
          (fun _ ↦ KaehlerDifferential.D (𝓞 H) (polynomialChart H 1).ring.obj
            ((polynomialChart H 1).pres (MvPolynomial.X (0 : Fin 1)))) := by rfl

/-- Paper: Complete Proposition III.4.5.5.2, p. 355. The ordinary de Rham cohomology of the line in
positive weight `n`, on its generator: a multiple `r x^{n-1} dx` is a boundary exactly when `r` lies in
`(n)`. Thus the quotient `V/(n)` in `placeWeightComparison_line` is the weight-`n` part of `H¹`. -/
theorem smul_lineDxClass_mem_boundaries_iff {n : ℕ} (hn : 0 < n) (r : 𝓞 H) :
    r • lineDxClass (H := H) n ∈ LinearMap.range
        ((KaehlerDifferential.deRhamComplex (𝓞 H) (polynomialChart H 1).ring.obj).d 0 1).hom ↔
      r ∈ Ideal.span {(n : 𝓞 H)} := by
  classical
  let B := 𝓞 H
  let P := MvPolynomial (Fin 1) B
  let e₀ := exteriorPower.zeroEquiv P (Ω[P⁄B])
  let e₁ := exteriorPower.oneEquiv P (Ω[P⁄B])
  let D := KaehlerDifferential.D B P
  let ω (f : P) := exteriorPower.ιMulti P 1 (fun _ ↦ D f)
  let x : P := MvPolynomial.X 0
  let d := ((KaehlerDifferential.deRhamComplex B P).d 0 1).hom
  have hd (f : P) : d (e₀.symm f) = ω f := sw340_r34_deRham_d_zero f
  let dx : ↑((KaehlerDifferential.deRhamComplex B P).X 1) := lineDxClass (H := H) n
  have hdx : dx = x ^ (n - 1) • ω x := lineDxClass_def hn
  have he₁ (f : P) : e₁ (ω f) = D f := exteriorPower.oneEquiv_ιMulti _
  change r • dx ∈ LinearMap.range d ↔ _
  constructor
  · rintro ⟨z, hz⟩
    let f : P := e₀ z
    have hz' : d (e₀.symm f) = r • dx := by
      rw [show e₀.symm f = z from e₀.symm_apply_apply z]
      exact hz
    let L := (MvPolynomial.pderiv (R := B) (0 : Fin 1)).liftKaehlerDifferential
    have hL (a : P) : L (D a) = MvPolynomial.pderiv (R := B) (0 : Fin 1) a :=
      Derivation.liftKaehlerDifferential_comp_D (MvPolynomial.pderiv (R := B) (0 : Fin 1)) a
    have h : ω f = (r : B) • x ^ (n - 1) • ω x := (hd f).symm.trans (hz'.trans (congrArg (r • ·) hdx))
    have hp : MvPolynomial.pderiv (0 : Fin 1) f = (r : B) • x ^ (n - 1) := by
      rw [← algebraMap_smul P (r : B)] at h
      have hh := congrArg (fun a ↦ L (e₁ a)) h
      simp only [map_smul, he₁] at hh
      rw [algebraMap_smul] at hh
      rw [hL, hL, show MvPolynomial.pderiv (0 : Fin 1) x = 1 from MvPolynomial.pderiv_X_self 0,
        smul_eq_mul (x ^ (n - 1)), mul_one] at hh
      exact hh
    exact sw340_r34_derivative_coeff_dvd hn hp
  · intro hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    refine ⟨s • e₀.symm (x ^ n), ?_⟩
    have hpow : d (e₀.symm (x ^ n)) = (n : B) • dx := by
      refine (hd _).trans ?_
      have h : ω (x ^ n) = (n : B) • (x ^ (n - 1) • ω x) := by
        rw [← algebraMap_smul P (n : B), map_natCast]
        apply e₁.injective
        rw [he₁, map_smul, map_smul, he₁, Nat.cast_smul_eq_nsmul, Derivation.leibniz_pow]
      exact h.trans (congrArg ((n : B) • ·) hdx.symm)
    have h := d.map_smul (s : B) (e₀.symm (x ^ n))
    rw [hpow, smul_smul, mul_comm (s : B)] at h
    exact h

/-- Paper: Complete Proposition III.4.5.5.2, (III.4.5.5.6)–(III.4.5.5.9), p. 355. The normalized line
calculation `lineWeight` holds at every place `v` with uniformizer `π` of `V`, in polynomial weight
`p^t` for `t ≥ J`: the binomial argument `v_p C(p^t, k) = t - v_p(k)` and the minimum
`a_t = e t - Δ_v` (`placeA_eq`). -/
theorem lineWeight_place {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (hπ : Irreducible π) {t : ℕ}
    (ht : placeIndexJ v ≤ t) :
    lineWeight π (residueChar v) (v.asIdeal.ramificationIdx ℤ) (v.asIdeal.inertiaDeg ℤ) t := by
  classical
  let V := w.adicCompletionIntegers H
  let p := residueChar v
  let e := v.asIdeal.ramificationIdx ℤ
  let f := v.asIdeal.inertiaDeg ℤ
  let n := p ^ t
  let W := qFactorialVal (p ^ f)
  let a := placeA p e f t
  let d := placeDelta p e f
  let E (k : ℕ) := e * (n.choose k).factorization p + W k
  have hp : p.Prime := residueChar_prime v
  have hn : 1 ≤ n := Nat.one_le_pow _ _ hp.pos
  obtain ⟨u, hu⟩ := sw340_r34_residueChar_unit_pow sg π hπ
  have hadd : a + d = e * t :=
    placeWeightComparison_exponent v (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ) ht
  have hfact (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) :
      ∃ b : Vˣ, (n.choose k : V) * π ^ W k = (b : V) * π ^ E k := by
    obtain ⟨b, hb⟩ := sw340_r34_natCast_unit_pow hp (Nat.choose_ne_zero hk.2) u hu
      (fun _ ↦ sw340_r34_natCast_unit sg)
    exact ⟨b, by rw [hb, mul_assoc, ← pow_add]⟩
  obtain ⟨z, hz, hunit⟩ := sw340_r34_normalize_boundary π p e f t hn hfact
  have hnpow : (n : V) = ((u ^ t : Vˣ) : V) * π ^ (a + d) := by
    rw [hadd, show (n : V) = (p : V) ^ t from Nat.cast_pow p t, hu, mul_pow, ← pow_mul,
      Units.val_pow_eq_pow_val]
  rw [lineWeight_def]
  refine ⟨z, u ^ t, funext hz, ?_, ?_, hadd, ?_⟩
  · exact sw340_r34_normalized_cycles hn (fun k ↦ pow_ne_zero (W k) hπ.ne_zero)
      (pow_ne_zero a hπ.ne_zero) hz hunit
  · have hW : W 1 = 0 := by
      have hQ : 1 < p ^ f := one_lt_pow₀ hp.one_lt (v.asIdeal.inertiaDeg_pos ℤ).ne'
      simp only [W, qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.div_eq_of_lt hQ]
    have h := hz 1
    rw [ite_eq_left ⟨le_rfl, hn⟩, Nat.choose_one_right] at h
    change π ^ a * z 1 = (n : V) * π ^ W 1 at h
    rw [hW, pow_zero, mul_one, hnpow, pow_add, mul_left_comm] at h
    exact mul_left_cancel₀ (pow_ne_zero a hπ.ne_zero) h
  · exact hnpow ▸ Ideal.span_singleton_mul_left_unit (u ^ t).isUnit _

section CyclicComparison

-- A coefficient of the normalized cycle becomes a unit over V. Cross-multiplication
-- by that coefficient already expresses every pure tensor in terms of this cycle.
variable {B V Z : Type} [CommRing B] [CommRing V] [IsDomain V] [Algebra B V]
  [AddCommGroup Z] [Module B Z]

private theorem lineTensorCyclic (R : Submodule B Z) (y : Z) (s : B)
    (hs : IsUnit (algebraMap B V s)) (h : ∀ z : Z, ∃ r : B, s • z = r • y) :
    Function.Surjective (LinearMap.toSpanSingleton V (V ⊗[B] (Z ⧸ R)) (1 ⊗ₜ[B] R.mkQ y)) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩
  | tmul a z =>
    obtain ⟨z, rfl⟩ := R.mkQ_surjective z
    obtain ⟨r, hr⟩ := h z
    obtain ⟨u, hu⟩ := hs
    refine ⟨(↑u⁻¹ : V) * (a * algebraMap B V r), ?_⟩
    apply (u.isUnit.smul_left_cancel).mp
    rw [LinearMap.toSpanSingleton_apply, smul_smul, ← mul_assoc, Units.mul_inv, one_mul,
      hu, mul_smul, algebraMap_smul, algebraMap_smul, ← TensorProduct.tmul_smul r,
      ← TensorProduct.tmul_smul s, ← map_smul R.mkQ r, ← map_smul R.mkQ s, hr,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

-- The coefficient map detects every relation on the generator after extension of scalars.
private theorem lineTensorComparison (R : Submodule B Z) (y : Z) (L : Z →ₗ[B] B)
    (π : V) (hπ : π ≠ 0) (a d n : ℕ) (b s : B)
    (hs : IsUnit (algebraMap B V s)) (h : ∀ z : Z, ∃ r : B, s • z = r • y)
    (hb : Associated (π ^ a) (algebraMap B V b)) (hy : b • y ∈ R)
    (hL : b * L y = (n : B)) (hR : ∀ z ∈ R, (n : B) ∣ L z)
    (hn : Ideal.span {(n : V)} = Ideal.span {π ^ (a + d)}) :
    ∃ ε : V ⊗[B] (Z ⧸ R) →ₗ[V] (V ⧸ Ideal.span {(n : V)}),
      (∀ z, ε (1 ⊗ₜ[B] R.mkQ z) = Ideal.Quotient.mk _ (algebraMap B V (L z))) ∧
      weightComparison π a d ε := by
  let I := Ideal.span {(n : V)}
  let l := (Ideal.Quotient.mkₐ B I).toLinearMap.comp ((Algebra.linearMap B V).comp L)
  have hl : R ≤ LinearMap.ker l := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    have hz' := map_dvd (algebraMap B V) (hR z hz)
    rw [map_natCast] at hz'
    exact hz'
  let ε := (R.liftQ l hl).liftBaseChange V
  have he (z : Z) : ε (1 ⊗ₜ[B] R.mkQ z) = Ideal.Quotient.mk I (algebraMap B V (L z)) := by
    rw [LinearMap.liftBaseChange_one_tmul]
    rfl
  refine ⟨ε, he, (weightComparison_def _ _ _ _).mpr ?_⟩
  have hny : Associated (π ^ a * π ^ d) (algebraMap B V b * algebraMap B V (L y)) := by
    rw [← map_mul, hL, map_natCast, ← pow_add]
    exact Ideal.span_singleton_eq_span_singleton.mp hn.symm
  obtain ⟨u, hu⟩ := hny.of_mul_left hb (pow_ne_zero a hπ)
  let f := LinearMap.toSpanSingleton V (V ⊗[B] (Z ⧸ R)) (1 ⊗ₜ[B] R.mkQ y)
  have hf : Function.Surjective f := lineTensorCyclic R y s hs h
  have hε (r : V) : ε (f r) = Ideal.Quotient.mk I ((u : V) * π ^ d * r) := by
    rw [LinearMap.toSpanSingleton_apply, map_smul, he, ← hu,
      mul_comm (u : V), mul_comm _ r, map_mul]
    rfl
  have hk : LinearMap.ker f = Ideal.span {π ^ a} := by
    apply le_antisymm
    · intro r hr
      have hz := hε r
      rw [LinearMap.mem_ker.mp hr, map_zero] at hz
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hz.symm
      rw [show I = _ from hn, Ideal.mem_span_singleton] at hmem
      obtain ⟨x, hx⟩ := hmem
      apply Ideal.mem_span_singleton.mpr
      apply (u.isUnit.dvd_mul_left).mp
      rw [pow_add] at hx
      refine ⟨x, mul_left_cancel₀ (pow_ne_zero d hπ) ?_⟩
      calc
        π ^ d * (↑u * r) = ↑u * π ^ d * r := by rw [mul_left_comm, mul_assoc]
        _ = π ^ a * π ^ d * x := hx
        _ = π ^ d * (π ^ a * x) := by rw [mul_assoc, mul_left_comm]
    · rw [Ideal.span_singleton_eq_span_singleton.mpr hb, Ideal.span_singleton_le_iff_mem,
        LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, algebraMap_smul,
        ← TensorProduct.tmul_smul, ← map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero R).mpr hy, TensorProduct.tmul_zero]
  let i := (f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hk)
  refine ⟨i, Submodule.quotEquivOfEq _ _ hn, u, fun x r hr ↦ ?_⟩
  have hx : x = f r := i.injective (hr.trans (by
    dsimp only [i, LinearEquiv.trans_apply]
    rw [← LinearMap.quotKerEquivOfSurjective_apply_mk f hf r, LinearEquiv.symm_apply_apply,
      Submodule.quotEquivOfEq_mk]
    rfl))
  rw [hx, hε]
  rfl

end CyclicComparison

section LineDivisibility

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

private def lineDelta (n k : ℕ) : 𝓞 H := (n.choose k : 𝓞 H) * scalarFactorial M k

private def lineOrder (v : HeightOneSpectrum (𝓞 F)) (n k : ℕ) :=
  v.asIdeal.ramificationIdx ℤ * (n.choose k).factorization (residueChar v) +
    qFactorialVal (residueChar v ^ v.asIdeal.inertiaDeg ℤ) k

open HeightOneSpectrum in
private theorem lineDeltaOrder (sg : LocalGround g v w) {n k : ℕ} (hk : k ≤ n) :
    let f := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
    Associated (f (c.pi v) ^ lineOrder v n k) (f (lineDelta M n k)) := by
  let V := w.adicCompletionIntegers H
  let f := algebraMap (𝓞 H) V
  let ρ := f (c.pi v)
  have hρ : Irreducible ρ := primeGenerator_uniformizer c sg.liesOver
  obtain ⟨u, hu⟩ := sw340_r34_residueChar_unit_pow sg ρ hρ
  obtain ⟨b, hb⟩ := sw340_r34_natCast_unit_pow (residueChar_prime v)
    (Nat.choose_ne_zero hk) u hu (fun _ ↦ sw340_r34_natCast_unit sg)
  have hs := (scalarFactorial_valuation M sg.liesOver k).2
  rw [absNorm_eq_residueChar_pow_inertiaDeg] at hs
  let m := qFactorialVal (residueChar v ^ v.asIdeal.inertiaDeg ℤ) k
  have hv : Valued.v ((ρ ^ m : V) : w.adicCompletion H) =
      Valued.v ((f (scalarFactorial M k) : V) : w.adicCompletion H) := by
    rw [show ((ρ ^ m : V) : w.adicCompletion H) = (ρ : w.adicCompletion H) ^ m from
        map_pow V.subtype ρ m, map_pow,
      show Valued.v (ρ : w.adicCompletion H) = WithZero.exp (-1 : ℤ) from
        w.valued_algebraMap_eq_exp_neg_one_of_irreducible hρ,
      ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
    exact hs.symm.trans (w.valuedAdicCompletion_eq_valuation (K := H) _).symm
  have ha : Associated (ρ ^ m) (f (scalarFactorial M k)) :=
    associated_of_dvd_dvd ((adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.ge)
      ((adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.le)
  dsimp only [lineOrder, lineDelta]
  rw [pow_add, map_mul, map_natCast, hb]
  exact Associated.mul_mul ⟨b, mul_comm _ _⟩ ha

-- The coherent generator has order one at every prime above v and is a unit elsewhere.
private theorem lineDeltaDivisible (v : HeightOneSpectrum (𝓞 F)) {n k a : ℕ}
    (hk : k ≤ n) (ha : a ≤ lineOrder v n k) :
    c.pi v ^ a ∣ lineDelta M n k := by
  have hp : c.pi v ≠ 0 := by
    intro h
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot (S := 𝓞 H)
      (by rw [← c.generates, h, Ideal.span_singleton_zero])
  apply (dvd_iff_forall_intValuation_le (pow_ne_zero a hp)).mpr
  intro w
  by_cases h : c.pi v ∈ w.asIdeal
  · have hw : w.asIdeal.LiesOver v.asIdeal := by
      constructor
      apply v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      rw [Ideal.under, ← Ideal.map_le_iff_le_comap, ← c.generates,
        Ideal.span_singleton_le_iff_mem]
      exact h
    obtain ⟨sg⟩ := localGround_nonempty g hw
    apply (w.algebraMap_dvd_algebraMap_adicCompletionIntegers_iff (K := H)).mp
    rw [map_pow]
    exact (pow_dvd_pow _ ha).trans (lineDeltaOrder M sg hk).dvd
  · rw [map_pow, w.intValuation_eq_one_iff.mpr h, one_pow]
    exact w.intValuation_le_one _

private theorem lineDeltaNormalize (sg : LocalGround g v w) (t : ℕ) :
    let n := residueChar v ^ t
    let b := c.pi v ^ placeMinOrderA v t
    ∃ (y : ℕ → 𝓞 H) (k : ℕ), 1 ≤ k ∧ k ≤ n ∧ IsUnit (algebraMap (𝓞 H)
      (w.adicCompletionIntegers H) (y k)) ∧ ∀ j, 1 ≤ j → j ≤ n → b * y j = lineDelta M n j := by
  let n := residueChar v ^ t
  let a := placeMinOrderA v t
  let b := c.pi v ^ a
  let f := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (residueChar_prime v).pos
  have hmin : a = sInf {m | ∃ k, 1 ≤ k ∧ k ≤ n ∧ m = lineOrder v n k} :=
    placeA_def _ _ _ _
  obtain ⟨k, hk, hkn, he⟩ : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a = lineOrder v n k := by
    rw [hmin]
    exact Nat.sInf_mem (s := {m | ∃ k, 1 ≤ k ∧ k ≤ n ∧ m = lineOrder v n k})
      ⟨_, 1, le_rfl, hn, rfl⟩
  have hd (j : ℕ) : ∃ r, 1 ≤ j → j ≤ n → b * r = lineDelta M n j := by
    by_cases h : 1 ≤ j ∧ j ≤ n
    · obtain ⟨r, hr⟩ := lineDeltaDivisible M v (a := a) h.2
        (by rw [hmin]; exact Nat.sInf_le ⟨_, h.1, h.2, rfl⟩)
      exact ⟨r, fun _ _ ↦ hr.symm⟩
    · exact ⟨0, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose y hy using hd
  refine ⟨y, k, hk, hkn, ?_, hy⟩
  have hass : Associated (f b * 1) (f b * f (y k)) := by
    rw [mul_one, ← map_mul, hy k hk hkn, show f b = f (c.pi v) ^ a from map_pow f _ _, he]
    exact lineDeltaOrder M sg hkn
  have hb : f b ≠ 0 := (map_pow f (c.pi v) a).trans_ne
    (pow_ne_zero _ (primeGenerator_uniformizer c sg.liesOver).ne_zero)
  exact (hass.of_mul_left (Associated.refl _) hb).isUnit isUnit_one

end LineDivisibility

section LineCoordinates

local notation "P" => MvPolynomial (Fin 1) (𝓞 H)
local notation "x" => (MvPolynomial.X (0 : Fin 1) : P)
local notation "C" => dividedDiffCochains M P 1
local notation "T" => FrameTaylor.ofFrameTaylor (polyFrameTaylor H 1)
local notation "D" => dividedDiffDifferential M (trivialConnectionOperators M T)
local notation "K" => frameDividedComplex M (polynomialChart H 1)

private def lineIdx (k : ℕ) (hk : 0 < k) : NonzeroMultiIndex 1 :=
  ⟨fun _ ↦ k, fun h ↦ hk.ne' (congrFun h 0)⟩

private theorem lineIdxPos (ν : NonzeroMultiIndex 1) : 0 < ν.1 0 :=
  Nat.pos_of_ne_zero fun h ↦ ν.2 (funext fun i ↦ (congrArg ν.1 (Subsingleton.elim i 0)).trans h)

private theorem lineIdxExt {ν μ : NonzeroMultiIndex 1} (h : ν.1 0 = μ.1 0) : ν = μ := by
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0]
  exact h

private theorem lineTuple (νs : Fin 1 → NonzeroMultiIndex 1) : νs = fun _ ↦ νs 0 :=
  funext fun i ↦ congrArg νs (Subsingleton.elim i 0)

private theorem lineHomogeneous {R : Type} [CommRing R] {p : MvPolynomial (Fin 1) R} {m : ℕ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule _ _ m) :
    p = p.coeff (Finsupp.single 0 m) • (MvPolynomial.X (0 : Fin 1)) ^ m := by
  have hh := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
  ext d
  rw [AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_X_pow, smul_eq_mul]
  by_cases h : Finsupp.single 0 m = d
  · rw [ite_eq_left h, h, mul_one]
  rw [ite_eq_right h, mul_zero]
  apply hh.coeff_eq_zero
  intro hd
  have he : d = Finsupp.single 0 (d 0) := by
    refine Finsupp.ext fun i ↦ ?_
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [he, Finsupp.degree_single] at hd
  exact h ((congrArg (Finsupp.single (0 : Fin 1)) hd.symm).trans he.symm)

private theorem lineTaylorCoeff {R : Type} [CommRing R] (r : R) (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.C r + PowerSeries.X) ^ n) =
      (n.choose k : R) * r ^ (n - k) := by
  rw [add_comm, add_pow, map_sum]
  simp only [← map_pow PowerSeries.C, PowerSeries.coeff_mul_natCast,
    mul_comm (PowerSeries.X ^ _), PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, mul_comm]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mul]
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private theorem lineOp (ν : NonzeroMultiIndex 1) (p : P) :
    (trivialConnectionOperators M T).op ν.1 p =
      multiScalarFactorial M ν.1 • frameTaylorPartial T ν.1 p := by
  obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := 1) p
  have h := dividedDiffDifferential_deg0 M T u ν
  rw [dividedDiffDifferential_coeff, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  have he : (fun _ : Fin 0 ↦ ν) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  rw [← hu]
  simpa only [he] using h

private theorem lineOpPow (ν : NonzeroMultiIndex 1) (n : ℕ) :
    (trivialConnectionOperators M T).op ν.1 (x ^ n) =
      lineDelta M n (ν.1 0) • x ^ (n - ν.1 0) := by
  have ht : (T).lift 0 x = PowerSeries.C x + PowerSeries.X :=
    ((T).shift 0 0).trans (by rw [ite_eq_left rfl]; rfl)
  rw [lineOp, multiScalarFactorial, Fintype.prod_eq_single 0
    (fun i hi ↦ (hi (Subsingleton.elim i 0)).elim)]
  have h : frameTaylorPartial T ν.1 (x ^ n) =
      PowerSeries.coeff (ν.1 0) ((T).lift 0 (x ^ n)) := by rfl
  rw [h, map_pow, ht, lineTaylorCoeff, lineDelta, mul_comm (n.choose _ : 𝓞 H), mul_smul,
    ← algebraMap_smul P (n.choose _ : 𝓞 H), map_natCast, smul_eq_mul]

private def lineCoeff (n : ℕ) (ν : NonzeroMultiIndex 1) : C 1 →ₗ[𝓞 H] 𝓞 H :=
  (MvPolynomial.lcoeff _ (Finsupp.single 0 (n - ν.1 0))).comp
    ({ toFun := fun u ↦ dividedDiffCochainsCoeff M u (fun _ ↦ ν)
       map_add' := fun _ _ ↦ dividedDiffCochainsCoeff_add' _ _ _ _
       map_smul' := fun r u ↦ dividedDiffCochainsCoeff_smul' M r u _ } : C 1 →ₗ[𝓞 H] P)

private theorem lineCoeffSpec {n : ℕ} {z : C 1} (hz : z ∈ polyWeightRaw M 1 n 1)
    (ν : NonzeroMultiIndex 1) :
    dividedDiffCochainsCoeff M z (fun _ ↦ ν) = lineCoeff M n ν z • x ^ (n - ν.1 0) := by
  have h := (hz (fun _ ↦ ν)).2
  simp only [incrementWeight_def, Fin.sum_univ_one] at h
  exact lineHomogeneous h

private theorem lineCoeffRead {n : ℕ} {z : C 1} {ν : NonzeroMultiIndex 1} {r : 𝓞 H}
    (h : dividedDiffCochainsCoeff M z (fun _ ↦ ν) = r • x ^ (n - ν.1 0)) :
    lineCoeff M n ν z = r := by
  have he := congrArg (fun p : P ↦ p.coeff (Finsupp.single 0 (n - ν.1 0))) h
  rw [AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_X_pow, ite_eq_left rfl, smul_eq_mul,
    mul_one] at he
  exact he

private theorem lineCocycle {z : C 1} (hz : D 1 z = 0) (μ ν : NonzeroMultiIndex 1)
    (n : ℕ) (h : μ.1 0 + ν.1 0 = n) (hn : 0 < n) :
    (trivialConnectionOperators M T).op μ.1 (dividedDiffCochainsCoeff M z (fun _ ↦ ν)) =
      ramifiedAddCoeff M (μ.1 0) (ν.1 0) •
        dividedDiffCochainsCoeff M z (fun _ ↦ lineIdx n hn) := by
  let a : Fin 2 → NonzeroMultiIndex 1 := ![μ, ν]
  have he := dividedDiffDifferential_coeff M (trivialConnectionOperators M T) z a
  rw [hz, dividedDiffCochainsCoeff_zero, Fin.sum_univ_one, Fin.prod_univ_one] at he
  have he' : (fun k : Fin 1 ↦ a k.succ) = fun _ ↦ ν := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  rw [he'] at he
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
    eq_comm (a := (0 : P)), sub_eq_zero] at he
  refine he.trans ?_
  apply congrArg (ramifiedAddCoeff M (μ.1 0) (ν.1 0) • ·)
  apply congrArg (dividedDiffCochainsCoeff M z)
  funext k
  rw [Subsingleton.elim k 0]
  exact lineIdxExt h

-- Taking the two increments of orders n − k and k clears the denominators in the
-- proportionality of the cocycle with the boundary of xⁿ.
private theorem lineTopRelation {n : ℕ} (hn : 0 < n) {z : C 1}
    (hz : z ∈ polyWeightRaw M 1 n 1) (hc : D 1 z = 0) (ν : NonzeroMultiIndex 1)
    (hk : ν.1 0 ≤ n) :
    scalarFactorial M n * lineCoeff M n ν z =
      lineDelta M n (ν.1 0) * lineCoeff M n (lineIdx n hn) z := by
  rcases eq_or_lt_of_le hk with he | he
  · have he' : ν = lineIdx n hn := lineIdxExt he
    rw [he', lineDelta, show (lineIdx n hn).1 0 = n from rfl, Nat.choose_self, Nat.cast_one,
      one_mul]
  let k := ν.1 0
  let μ := lineIdx (n - k) (Nat.sub_pos_of_lt he)
  have hj : μ.1 0 = n - k := rfl
  have hh : μ.1 0 + ν.1 0 = n := Nat.sub_add_cancel hk
  have h := lineCocycle M hc μ ν n hh hn
  rw [lineCoeffSpec M hz, lineCoeffSpec M hz, map_smul, lineOpPow, hj,
    show (lineIdx n hn).1 0 = n from rfl, Nat.sub_self, pow_zero] at h
  have h' : lineCoeff M n ν z * scalarFactorial M (n - k) =
      ramifiedAddCoeff M (n - k) k * lineCoeff M n (lineIdx n hn) z := by
    apply_fun MvPolynomial.aeval (R := 𝓞 H) (fun _ ↦ (0 : 𝓞 H)) at h
    simp only [k, lineDelta, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      map_smul, map_one, smul_eq_mul, mul_one] at h
    exact h
  have hadd := ramifiedAddCoeff_spec M (n - k) k
  rw [Nat.sub_add_cancel hk, Nat.choose_symm hk] at hadd
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (n - k))
  rw [mul_assoc, h', lineDelta]
  linear_combination lineCoeff M n (lineIdx n hn) z * hadd

private theorem lineProportional {n : ℕ} (hn : 0 < n) {z y : C 1}
    (hz : z ∈ polyWeightRaw M 1 n 1) (hc : D 1 z = 0)
    (hy : y ∈ polyWeightRaw M 1 n 1) (hd : D 1 y = 0) (μ : NonzeroMultiIndex 1)
    (hm : μ.1 0 ≤ n) :
    lineCoeff M n μ y • z = lineCoeff M n μ z • y := by
  apply dividedDiffCochains_ext
  intro β
  rw [lineTuple β, dividedDiffCochainsCoeff_smul', dividedDiffCochainsCoeff_smul']
  by_cases h : (β 0).1 0 ≤ n
  · rw [lineCoeffSpec M hz, lineCoeffSpec M hy, smul_smul, smul_smul]
    congr 1
    apply mul_left_cancel₀ (pow_ne_zero 2 (scalarFactorial_ne_zero M n))
    rw [sq, mul_mul_mul_comm (scalarFactorial M n) (scalarFactorial M n),
      mul_mul_mul_comm (scalarFactorial M n) (scalarFactorial M n),
      lineTopRelation M hn hy hd _ hm, lineTopRelation M hn hz hc _ h,
      lineTopRelation M hn hz hc _ hm, lineTopRelation M hn hy hd _ h]
    ring
  · have hβ : n < incrementWeight (fun _ : Fin 1 ↦ β 0) := by
      simpa only [incrementWeight_def, Fin.sum_univ_one] using lt_of_not_ge h
    rw [(hz _).1 hβ, (hy _).1 hβ, smul_zero, smul_zero]

private theorem lineRealize (n : ℕ) (y : ℕ → 𝓞 H) :
    ∃ z : C 1, z ∈ polyWeightRaw M 1 n 1 ∧
      ∀ ν : NonzeroMultiIndex 1, ν.1 0 ≤ n →
        dividedDiffCochainsCoeff M z (fun _ ↦ ν) = y (ν.1 0) • x ^ (n - ν.1 0) := by
  let k (β : Fin 1 → NonzeroMultiIndex 1) := (β 0).1 0
  let f (β : Fin 1 → NonzeroMultiIndex 1) : P :=
    if k β ≤ n then y (k β) • x ^ (n - k β) else 0
  have hf : f ∈ dividedDiffSubmodule M P 1 1 := by
    rw [mem_dividedDiffSubmodule_iff]
    intro r
    have hi : Function.Injective k := by
      intro α β he
      exact (lineTuple α).trans ((congrArg (fun ν ↦ fun _ : Fin 1 ↦ ν)
        (lineIdxExt (ν := α 0) (μ := β 0) he)).trans (lineTuple β).symm)
    refine ((Set.finite_le_nat n).preimage hi.injOn).subset fun β hβ ↦ ?_
    by_contra h
    exact hβ ⟨0, (ite_eq_right (show ¬ k β ≤ n from h)).trans (smul_zero _).symm⟩
  obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := P) (l := 1) (a := 1)
  obtain ⟨z, hz⟩ := e.surjective ⟨f, hf⟩
  have hz' : dividedDiffCochainsCoeff M z = f := (he z).symm.trans (congrArg Subtype.val hz)
  refine ⟨z, fun β ↦ ?_, fun ν hν ↦ by rw [hz']; exact ite_eq_left hν⟩
  rw [hz', show incrementWeight β = k β by simp only [incrementWeight_def, Fin.sum_univ_one, k]]
  refine ⟨fun h ↦ ite_eq_right (not_le.mpr h), ?_⟩
  dsimp only [f]
  split
  · apply Submodule.smul_mem
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X_pow _ _)
  · exact Submodule.zero_mem _

private def lineE (a : ℕ) : (K).X a ≃ₗ[𝓞 H] C a :=
  (eqToIso (frameDividedComplex_X M (polynomialChart H 1) a)).toLinearEquiv

private theorem lineE_d (a : ℕ) (u : (K).X a) :
    lineE M (a + 1) (((K).d a (a + 1)).hom u) = D a (lineE M a u) :=
  dividedDiffComplexWithConn_d_apply M (trivialConnectionOperators M T) a u

private theorem lineE_part (a n : ℕ) (u : (K).X a) :
    u ∈ lineWeightPart M n a ↔ lineE M a u ∈ polyWeightRaw M 1 n a := by
  rw [lineWeightPart_def]
  constructor
  · rintro ⟨v, hv, he⟩
    have h : (lineE M a).symm v = u := he
    have hh : lineE M a u = v := ((lineE M a).symm_apply_eq.mp h).symm
    rw [hh]
    exact hv
  · exact fun h ↦ ⟨_, h, (lineE M a).symm_apply_apply u⟩

private theorem lineE_cycle (n : ℕ) (z : (K).X 1) :
    z ∈ lineWeightCycles M n ↔ lineE M 1 z ∈ polyWeightRaw M 1 n 1 ∧
      D 1 (lineE M 1 z) = 0 := by
  rw [lineWeightCycles_def, Submodule.mem_inf, lineE_part, LinearMap.mem_ker, ← lineE_d,
    (lineE M (1 + 1)).map_eq_zero_iff]

private theorem lineBoundaryCoeff {n : ℕ} {u : (K).X 0} {r : 𝓞 H}
    (hu : dividedDiffCochainsCoeff M (lineE M 0 u) Fin.elim0 = r • x ^ n)
    (ν : NonzeroMultiIndex 1) :
    dividedDiffCochainsCoeff M (lineE M 1 (((K).d 0 1).hom u)) (fun _ ↦ ν) =
      (r * lineDelta M n (ν.1 0)) • x ^ (n - ν.1 0) := by
  rw [lineE_d M 0, dividedDiffDifferential_deg0, hu, ← lineOp, map_smul, lineOpPow,
    mul_smul]

private theorem lineBoundaryGen (n : ℕ) :
    ∃ u ∈ lineWeightPart M n 0, ∀ ν : NonzeroMultiIndex 1,
      dividedDiffCochainsCoeff M (lineE M 1 (((K).d 0 1).hom u)) (fun _ ↦ ν) =
        lineDelta M n (ν.1 0) • x ^ (n - ν.1 0) := by
  obtain ⟨z, hz⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := 1) (x ^ n)
  obtain ⟨u, rfl⟩ := (lineE M 0).surjective z
  dsimp only at hz
  refine ⟨u, (lineE_part M 0 n u).mpr ?_, fun ν ↦ ?_⟩
  · intro β
    rw [show β = Fin.elim0 from funext fun i ↦ Fin.elim0 i, hz, incrementWeight_def,
      Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    exact ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X_pow _ _)⟩
  · simpa only [one_mul] using lineBoundaryCoeff M (n := n) (u := u) (r := 1)
      (by rw [hz, one_smul]) ν

private def lineLinearCoeff (n : ℕ) : lineWeightCycles M n →ₗ[𝓞 H] 𝓞 H :=
  (lineCoeff M n (unitIndex 0)).comp
    ((lineE M 1).toLinearMap.comp (lineWeightCycles M n).subtype)

private theorem lineLinearBoundary (n : ℕ) (z : lineWeightCycles M n)
    (hz : z.1 ∈ lineWeightBoundaries M n) : (n : 𝓞 H) ∣ lineLinearCoeff M n z := by
  obtain ⟨u, hu, he⟩ := hz
  have h := (((lineE_part M 0 n u).mp hu) Fin.elim0).2
  simp only [incrementWeight_def, Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero] at h
  have he' : ((K).d 0 1).hom u = z.1 := he
  have hr := lineBoundaryCoeff M (lineHomogeneous h) (unitIndex 0)
  rw [he'] at hr
  have hc := lineCoeffRead M hr
  rw [lineDelta, unitIndex_val, Pi.single_eq_same, Nat.choose_one_right, scalarFactorial_one,
    mul_one] at hc
  exact ⟨_, hc.trans (mul_comm _ _)⟩

-- The degree-two cochains are torsion-free coefficient by coefficient.
private theorem lineScaledCycle {n : ℕ} {b : 𝓞 H} (hb : b ≠ 0) {z : C 1}
    (hz : z ∈ polyWeightRaw M 1 n 1) (u : (K).X 0)
    (h : b • z = lineE M 1 (((K).d 0 1).hom u)) :
    (lineE M 1).symm z ∈ lineWeightCycles M n := by
  rw [lineE_cycle, LinearEquiv.apply_symm_apply]
  refine ⟨hz, ?_⟩
  have he : ((K).d 1 2).hom (((K).d 0 1).hom u) = 0 := by
    have hh := congrArg ModuleCat.Hom.hom ((K).d_comp_d 0 1 2)
    rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at hh
    exact LinearMap.congr_fun hh u
  have he' : b • D 1 z = 0 := by
    rw [← map_smul, h, ← lineE_d, he, map_zero]
  apply dividedDiffCochains_ext
  intro β
  apply smul_right_injective P hb
  dsimp only
  rw [← dividedDiffCochainsCoeff_smul', he', dividedDiffCochainsCoeff_zero, smul_zero]

private theorem lineGenerator (n : ℕ) {b : 𝓞 H} (hb : b ≠ 0) (y : ℕ → 𝓞 H)
    (hy : ∀ j, 1 ≤ j → j ≤ n → b * y j = lineDelta M n j) :
    ∃ z : lineWeightCycles M n, b • z.1 ∈ lineWeightBoundaries M n ∧
      b * lineLinearCoeff M n z = (n : 𝓞 H) ∧
      ∀ ν : NonzeroMultiIndex 1, ν.1 0 ≤ n → lineCoeff M n ν (lineE M 1 z.1) = y (ν.1 0) := by
  obtain ⟨u, hu, hd⟩ := lineBoundaryGen M n
  obtain ⟨z, hz, he⟩ := lineRealize M n y
  have h : b • z = lineE M 1 (((K).d 0 1).hom u) := by
    apply dividedDiffCochains_ext
    intro β
    rw [lineTuple β, hd, dividedDiffCochainsCoeff_smul']
    by_cases hk : (β 0).1 0 ≤ n
    · rw [he _ hk, smul_smul, hy _ (lineIdxPos _) hk]
    · have hβ : n < incrementWeight (fun _ : Fin 1 ↦ β 0) := by
        simpa only [incrementWeight_def, Fin.sum_univ_one] using lt_of_not_ge hk
      rw [(hz _).1 hβ, smul_zero, lineDelta, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
        Nat.cast_zero, zero_mul, zero_smul]
  let Z : lineWeightCycles M n := ⟨_, lineScaledCycle M hb hz u h⟩
  have hZ : lineE M 1 Z.1 = z := (lineE M 1).apply_symm_apply _
  refine ⟨Z, ⟨u, hu, (lineE M 1).injective ?_⟩, ?_, fun ν hν ↦ ?_⟩
  · rw [map_smul, hZ, h]
  · have hl := lineCoeffRead M (hd (unitIndex 0))
    rw [← h, map_smul, smul_eq_mul, lineDelta, unitIndex_val, Pi.single_eq_same,
      Nat.choose_one_right, scalarFactorial_one, mul_one] at hl
    exact (congrArg (fun q ↦ b * lineCoeff M n (unitIndex 0) q) hZ).trans hl
  · rw [hZ]
    exact lineCoeffRead M (he ν hν)

private theorem lineLinearPart {n : ℕ} (hn : 0 < n)
    (ψ : K ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) (polynomialChart H 1).ring.obj)
    (hψ : IsLinearPartMap M (polynomialChart H 1) ψ) (z : lineWeightCycles M n) :
    (ψ.f 1).hom z.1 = lineLinearCoeff M n z • lineDxClass (H := H) n := by
  let ω := exteriorPower.ιMulti P 1 (fun _ ↦ KaehlerDifferential.D (𝓞 H) P x)
  let u := lineE M 1 z.1
  have h : (ψ.f 1).hom ((lineE M 1).symm u) =
      linearPart M (AlgHom.id (𝓞 H) P) 1 u :=
    (isLinearPartMap_def M _ ψ).mp hψ 1 u
  have hu : (lineE M 1).symm u = z.1 := (lineE M 1).symm_apply_apply _
  have hz := ((lineE_cycle M n z.1).mp z.2).1
  rw [hu, linearPart_def, Fintype.sum_eq_single (fun _ ↦ (0 : Fin 1))
    (fun i hi ↦ (hi (Subsingleton.elim _ _)).elim)] at h
  have he : (ψ.f 1).hom z.1 = dividedDiffCochainsCoeff M u (fun _ ↦ unitIndex 0) • ω := h
  have hc : dividedDiffCochainsCoeff M u (fun _ ↦ unitIndex 0) =
      lineLinearCoeff M n z • x ^ (n - 1) := by
    have hh := lineCoeffSpec M hz (unitIndex 0)
    rw [unitIndex_val, Pi.single_eq_same] at hh
    exact hh
  rw [he, hc, smul_assoc]
  exact congrArg (lineLinearCoeff M n z • ·) (lineDxClass_def hn).symm

private theorem lineLocalComparison {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (t : ℕ)
    (hI : Ideal.span {((residueChar v ^ t : ℕ) : w.adicCompletionIntegers H)} =
      Ideal.span {π ^ (placeMinOrderA v t + placeDeltaV v)}) :
    let n := residueChar v ^ t
    ∃ ε : (w.adicCompletionIntegers H ⊗[𝓞 H] lineWeightH1 M n) →ₗ[w.adicCompletionIntegers H]
        (w.adicCompletionIntegers H ⧸ Ideal.span {(n : w.adicCompletionIntegers H)}),
      (∀ z : lineWeightCycles M n, ε (1 ⊗ₜ[𝓞 H] lineWeightClass M n z) =
        Ideal.Quotient.mk _ (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
          (lineLinearCoeff M n z))) ∧
        weightComparison π (placeMinOrderA v t) (placeDeltaV v) ε := by
  let n := residueChar v ^ t
  let b := c.pi v ^ placeMinOrderA v t
  let f := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
  have hp := primeGenerator_uniformizer c sg.liesOver
  have hb : Associated (π ^ placeMinOrderA v t) (f b) := by
    rw [show f b = _ from map_pow f (c.pi v) (placeMinOrderA v t)]
    exact Associated.pow_pow (IsDiscreteValuationRing.associated_of_irreducible _ hπ hp)
  have hb₀ : b ≠ 0 := by
    intro h
    exact (hb.ne_zero_iff.mp (pow_ne_zero _ hπ.ne_zero)) (by rw [h, map_zero])
  obtain ⟨y, k, hk, hkn, hs, hy⟩ := lineDeltaNormalize M sg t
  obtain ⟨z, hz, hl, he⟩ := lineGenerator M n hb₀ y hy
  let R := (lineWeightBoundaries M n).comap (lineWeightCycles M n).subtype
  refine lineTensorComparison R z (lineLinearCoeff M n) π hπ.ne_zero _ _ n b (y k) hs
    ?_ hb hz hl (lineLinearBoundary M n) hI
  intro u
  let μ := lineIdx k hk
  refine ⟨lineCoeff M n μ (lineE M 1 u.1), Subtype.ext ((lineE M 1).injective ?_)⟩
  obtain ⟨hu, huc⟩ := (lineE_cycle M n u.1).mp u.2
  obtain ⟨hz', hzc⟩ := (lineE_cycle M n z.1).mp z.2
  have h := lineProportional M (pow_pos (residueChar_prime v).pos t) hu huc hz' hzc μ hkn
  rw [he μ hkn] at h
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, map_smul]
  exact h

end LineCoordinates

/-- Paper: Complete Proposition III.4.5.5.2 ("The difference of the two exponents on the affine
line"), p. 355. Let `t ≥ J` and `n = p^t`. In polynomial weight `n` the first cohomology of the
(completed) ramified crystalline diagonal of the affine line is `V/ϖ^{e t - Δ_v}` (the weight-`n`
`H¹` of `frameDividedComplex`, tensored up to `V`), the first cohomology of the ordinary de Rham
complex is `V/ϖ^{e t}` (`V/(n)`, generated by the class of `x^{n-1} dx`, `lineDxClass`), and the map
induced by `ε`, the **restriction of the fixed linear-part map `ψ`** of (III.4.5.1.5) (it takes the
coefficient linear in an increment) is, in these coordinates, multiplication by `ϖ^{Δ_v}` up to a
unit (`weightComparison`).

The conclusion is stated for the map `ε₁ : V ⊗_B H¹_n → V/(n)` determined by `ψ` on classes of
cycles: for every weight-`n` cycle `z` there is a coefficient `r` with `ψ(z) = r · x^{n-1} dx`, and
`ε₁[z] = [r]`. The normalized line calculation enters the proof through `lineWeight_place`. -/
theorem placeWeightComparison_line {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (sg : LocalGround g v w) (π : w.adicCompletionIntegers H) (hπ : Irreducible π) {t : ℕ}
    (ht : placeIndexJ v ≤ t) :
    ∃ ε₁ : (w.adicCompletionIntegers H ⊗[𝓞 H] lineWeightH1 M (residueChar v ^ t)) →ₗ[w.adicCompletionIntegers H]
        (w.adicCompletionIntegers H ⧸ Ideal.span {((residueChar v ^ t : ℕ) : w.adicCompletionIntegers H)}),
      (∀ (ψ : frameDividedComplex M (polynomialChart H 1) ⟶
          KaehlerDifferential.deRhamComplex (𝓞 H) (polynomialChart H 1).ring.obj),
        IsLinearPartMap M (polynomialChart H 1) ψ →
        ∀ z : lineWeightCycles M (residueChar v ^ t), ∃ r : 𝓞 H,
          (ψ.f 1).hom z.1 = r • lineDxClass (H := H) (residueChar v ^ t) ∧
          ε₁ (1 ⊗ₜ[𝓞 H] lineWeightClass M (residueChar v ^ t) z) =
            Ideal.Quotient.mk _ (algebraMap (𝓞 H) (w.adicCompletionIntegers H) r)) ∧
      weightComparison π (placeMinOrderA v t) (placeDeltaV v) ε₁ := by
  have hline := lineWeight_place sg π hπ ht
  obtain ⟨_, _, _, _, _, _, hI⟩ := (lineWeight_def _ _ _ _ _).mp hline
  obtain ⟨ε, hε, hcomp⟩ := lineLocalComparison M sg π hπ t hI
  refine ⟨ε, fun ψ hψ z ↦ ⟨_, ?_, hε z⟩, hcomp⟩
  exact lineLinearPart M (pow_pos (residueChar_prime v).pos t) ψ hψ z

/-- Paper: Complete Proposition III.4.5.5.2 and Example III.4.5.5.3, p. 355. Joint witness at an inert
place above `3` (`e = 1`, `f = 2`, `J = 2`) in weight `9`: the linear-part map `ψ` induces a **nonzero**
map `ε : V ⊗ H¹₉ → V/(9)` which is multiplication by `π` up to a unit; the normalized boundary
`Δ₉/3` has linear coefficient `3`, nonzero modulo `9`. -/
theorem inertLineWitness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (g : Ground K K) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 K)) (_ : LocalGround g v v) (π : v.adicCompletionIntegers K),
      let V := v.adicCompletionIntegers K
      let A := polynomialChart K 1
      Irreducible π ∧ residueChar v = 3 ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 2 ∧ placeIndexJ v = 2 ∧ lineWeight π 3 1 2 2 ∧
      ∃ (ψ : frameDividedComplex M A ⟶ KaehlerDifferential.deRhamComplex (𝓞 K) A.ring.obj)
        (ε : (V ⊗[𝓞 K] lineWeightH1 M 9) →ₗ[V] (V ⧸ Ideal.span {(9 : V)})),
        IsLinearPartMap M A ψ ∧ ε ≠ 0 ∧ weightComparison π 1 1 ε ∧
        ∀ z : lineWeightCycles M 9, ∃ r : 𝓞 K,
          (ψ.f 1).hom z.1 = r • lineDxClass (H := K) 9 ∧
          ε (1 ⊗ₜ[𝓞 K] lineWeightClass M 9 z) =
            Ideal.Quotient.mk _ (algebraMap (𝓞 K) V r) := by
  let K := CyclotomicField 4 ℚ
  let : IsPrincipalIdealRing (𝓞 K) := w356_12_gaussian_pid
  let g : Ground K K := w356_12_self_ground
  obtain ⟨c⟩ := w356_12_self_generators g
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨v, hp, he, hf⟩ := w356_12_gaussian_three
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s⟩ := localGround_nonempty g hw
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hparams := placeParameters_unramified_higher_degree v he (hf ▸ Nat.lt_succ_self 1)
  rw [hf] at hparams
  have hJ : placeIndexJ v = 2 := congrArg Prod.fst hparams
  have hD : placeDeltaV v = 1 := congrArg (fun p ↦ p.2.2.2) hparams
  have ht : placeIndexJ v ≤ 2 := hJ.le
  have hA : placeMinOrderA v 2 = 1 := by
    rw [placeMinOrderA_eq v (by omega) (by omega) ht, he, hD]
  have hl := lineWeight_place s π hπ ht
  rw [hp, he, hf] at hl
  obtain ⟨ψ, hψ⟩ := exists_linearPartMap M (polynomialChart K 1)
  have h := placeWeightComparison_line M s π hπ ht
  rw [hp, hA, hD] at h
  obtain ⟨ε, hε, hcomp⟩ := h
  exact ⟨K, inferInstance, inferInstance, g, c, M, v, s, π, hπ, hp, he, hf, hJ, hl,
    ψ, ε, hψ, w356_12_weight_map_nonzero hπ hcomp, hcomp, hε ψ hψ⟩

end LineProposition

end Masullo.ADIII
