module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Imports

/-! Complete, Theorem III.4.4.1.1, p. 336, with the calculation on p. 338.
The degree-one local-field case of the integral Hodge–Tate fibre. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits
open Masullo.ADII.Scholze Masullo.ADII.Hab
open CochainComplex.DerivedExtensionScalars
open scoped BigOperators ChangeOfRings Simplicial TensorProduct
open scoped KaehlerDifferential

attribute [local instance] HasDerivedCategory.standard

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "Sdisc" => PowerSeries (𝓞 H)
local notation "O" => htFibreRing M v w
local notation "T" R => htTwistedAlgebra M v w R
local notation "Bar" l => HodgeTateBar O (htFibreUniformizer M v w) v.asIdeal.absNorm l

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. The right-hand side of (III.4.4.1.3)
with its multiplication by chart coefficients retained in the coefficient category. -/
@[expose] def htBarChartLinearComplex {π : O} {Q l : ℕ}
    (U : HodgeTateBar O π Q l) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    CochainComplex (ModuleCat.{0} (T R)) ℤ :=
  ((ModuleCat.extendScalars (algebraMap O (T R))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (hodgeTateBarComplex U)

/-- Restricting the chart coefficients recovers the cochain model of the printed right-hand side. -/
theorem htBarChartLinearComplex_restrictScalars {π : O} {Q l : ℕ}
    (U : HodgeTateBar O π Q l) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    ((ModuleCat.restrictScalars (algebraMap O (T R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (htBarChartLinearComplex M v w U R) =
        htBarChartComplex M v w U R := by rfl

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. An exterior comparison takes each ordered frame
wedge to the class of the cup product of the corresponding primitive coordinates. In the bar
model this is the product with one coordinate on each successive edge. The empty product is
the coefficient unit. -/
def IsHTBarExteriorComparison (R : CommAlgCat.{0} (𝓞 H)) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ)) : Prop :=
  let N := (RelativeAlgebra.cochains O).obj U.bar
  let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
  let B := htBarChartLinearComplex M v w U R
  let j := algebraMap O (T R)
  ∀ (n : ℕ) (I : Fin n ↪o Fin l),
    ∃ (z : N.X n) (a : B.cycles (n : ℤ)),
      U.embed ⦋n⦌ (inc.f n z) = ∏ k : Fin n, MvPolynomial.X (k, I k) ∧
      B.iCycles (n : ℤ) a = (1 : T R) ⊗ₜ[O,j]
        (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z ∧
      e n (exteriorPower.ιMulti (T R) n (fun k ↦ KaehlerDifferential.D O (T R)
        (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k)))))) =
          B.homologyπ (n : ℤ) a

/-- The exterior comparison is characterized by the ordered frame wedges,
including the unit in degree zero. -/
theorem isHTBarExteriorComparison_def (R : CommAlgCat.{0} (𝓞 H)) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ)) :
    IsHTBarExteriorComparison M v w R frame U e ↔
      let N := (RelativeAlgebra.cochains O).obj U.bar
      let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
      let B := htBarChartLinearComplex M v w U R
      let j := algebraMap O (T R)
      ∀ (n : ℕ) (I : Fin n ↪o Fin l),
        ∃ (z : N.X n) (a : B.cycles (n : ℤ)),
          U.embed ⦋n⦌ (inc.f n z) = ∏ k : Fin n, MvPolynomial.X (k, I k) ∧
          B.iCycles (n : ℤ) a = (1 : T R) ⊗ₜ[O,j]
            (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z ∧
          e n (exteriorPower.ιMulti (T R) n (fun k ↦ KaehlerDifferential.D O (T R)
            (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k)))))) =
              B.homologyπ (n : ℤ) a := by rfl

section

local notation "V" => w.adicCompletionIntegers H

private theorem completedFactorialAssociated (hw : w.asIdeal.LiesOver v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (n : ℕ) : Associated ((algebraMap (𝓞 H) V (c.pi v)) ^ qFactorialVal v.asIdeal.absNorm n)
      (n.factorial : V) := by
  let f := algebraMap (𝓞 H) V
  let d := f (c.pi v)
  let m := qFactorialVal v.asIdeal.absNorm n
  have hf := natFactorial_valuation g hw n
  rw [hram, one_mul, ← hdeg] at hf
  let hd := primeGenerator_uniformizer c hw
  have hval : Valued.v (algebraMap V (w.adicCompletion H) d) = WithZero.exp (-1 : ℤ) :=
    w.valued_algebraMap_eq_exp_neg_one_of_irreducible (K := H) (π := d) hd
  have hv : Valued.v ((d ^ m : V) : w.adicCompletion H) =
      Valued.v ((f (n.factorial : 𝓞 H) : V) : w.adicCompletion H) := by
    have hmap : ((d ^ m : V) : w.adicCompletion H) = (d : w.adicCompletion H) ^ m :=
      map_pow (w.adicCompletionIntegers H).subtype d m
    have hval' : Valued.v (d : w.adicCompletion H) = WithZero.exp (-1 : ℤ) := hval
    rw [hmap, map_pow, hval', ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
    exact hf.symm.trans (w.valuedAdicCompletion_eq_valuation (K := H) _).symm
  have ha : Associated (d ^ m) (f (n.factorial : 𝓞 H)) :=
    associated_of_dvd_dvd ((HeightOneSpectrum.adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.ge)
      ((HeightOneSpectrum.adicCompletionIntegers.integers H w).dvd_iff_le.mpr hv.le)
  rw [map_natCast] at ha
  exact ha

/-- Paper: Complete Theorem III.4.4.1.1, p. 338. The factorial and the
coherent-generator power differ by a unit on the integral fibre. -/
private theorem factorialAssociated (hw : w.asIdeal.LiesOver v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (n : ℕ) : Associated (htFibreUniformizer M v w ^ qFactorialVal v.asIdeal.absNorm n)
      (n.factorial : O) := by
  let d := algebraMap (𝓞 H) V (c.pi v)
  let m := qFactorialVal v.asIdeal.absNorm n
  have ha : Associated (d ^ m) (n.factorial : V) := completedFactorialAssociated (c := c) v w hw hram hdeg n
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  let j := (Ideal.Quotient.mk (Ideal.span {M.localDivisionFactor v w 1})).comp PowerSeries.C
  have hπ : e (htFibreUniformizer M v w) = j d := by
    rw [htFibreUniformizer, he, localDiscMap, PowerSeries.map_C]
    rfl
  have hj := ha.map (e.symm.toRingHom.comp j)
  change Associated (e.symm (j (d ^ m))) (e.symm (j (n.factorial : V))) at hj
  rw [map_pow, map_pow, ← hπ, e.symm_apply_apply, map_natCast, map_natCast] at hj
  exact hj

private theorem constantNotZero {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (P : Polynomial A)
    (hm : P.Monic) (hE : P.IsEisensteinAt (IsLocalRing.maximalIdeal A))
    (hdeg : 0 < P.natDegree) (a : A) (ha : a ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {(P : PowerSeries A)}) (PowerSeries.C a) ≠ 0 := by
  let hdist : P.IsDistinguishedAt (IsLocalRing.maximalIdeal A) := ⟨hE.isWeaklyEisensteinAt, hm⟩
  let e := hdist.algEquivQuotient
  intro hz
  have hz' : e (Ideal.Quotient.mk (Ideal.span {P}) (Polynomial.C a)) = 0 := by
    rw [← hz]
    exact e.commutes a
  have hz'' : Ideal.Quotient.mk (Ideal.span {P}) (Polynomial.C a) = 0 := e.injective (hz'.trans e.map_zero.symm)
  have hd : P ∣ Polynomial.C a := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz'')
  have := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr ha)
  rw [Polynomial.natDegree_C] at this
  omega

/-- The coherent generator survives on the first division fibre. -/
private theorem uniformizerNonzero (hw : w.asIdeal.LiesOver v.asIdeal) :
    htFibreUniformizer M v w ≠ 0 := by
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  intro hz
  have h := he (PowerSeries.C (c.pi v))
  rw [← htFibreUniformizer, hz, map_zero, localDiscMap, PowerSeries.map_C] at h
  obtain ⟨P, u, hm, hE, hdeg, hd⟩ := M.localDivisionFactor_exists_eisenstein hw 0
  have hdeg' : 0 < P.natDegree := by
    rw [hdeg, pow_zero, one_mul]
    have := IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm v
    omega
  have : IsAdicComplete (IsLocalRing.maximalIdeal V) V :=
    (HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers (K := H) w).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  have hspan : Ideal.span {M.localDivisionFactor v w 1} = Ideal.span {(P : PowerSeries V)} := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hd, Ideal.span_singleton_mul_left_unit u.isUnit]
  have hq := Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  rw [hspan] at hq
  exact constantNotZero P hm hE hdeg' _ (primeGenerator_uniformizer c hw).ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr hq)

end

section

variable {A : Type} [CommRing A] {π : A} {Q : ℕ}
local notation "Kloc" => Localization.Away π

private theorem away_factorial_unit
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A)) (n : ℕ) :
    IsUnit (n.factorial : Kloc) := by
  have h := (hf n).map (algebraMap A Kloc)
  rw [map_pow, map_natCast] at h
  exact h.isUnit ((IsLocalization.Away.algebraMap_isUnit (S := Kloc) π).pow _)

@[instance_reducible] private def awayRatAlgebra
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A)) : Algebra ℚ Kloc := by
  let f := Int.castRingHom Kloc
  refine (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := f) ?_).toAlgebra
  intro x
  have hx : (x : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp x.property
  have hpos := Int.natAbs_pos.mpr hx
  have hd := Nat.dvd_factorial hpos (le_refl (Int.natAbs x))
  have hu : IsUnit (Int.natAbs (x : ℤ) : Kloc) := by
    have h := map_dvd (Nat.castRingHom Kloc) hd
    exact isUnit_of_dvd_unit h (away_factorial_unit hf _)
  change IsUnit ((x : ℤ) : Kloc)
  -- explicit cases on integer instead of sign comparison
  generalize h : x.val = z at hu ⊢
  cases z with
  | ofNat n => exact hu
  | negSucc n => exact hu.neg

variable {ι : Type}
local notation "P" => MvPolynomial ι Kloc
local notation "DP" => DividedPowerAlgebra A (ι →₀ A)

open Classical in
private def dpEmbed
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A)) : DP →ₐ[A] P := by
  letI := awayRatAlgebra hf
  let h : DividedPowers (⊤ : Ideal P) := DividedPowers.RatAlgebra.dividedPowers ⊤
  let f : (ι →₀ A) →ₗ[A] P := Finsupp.basisSingleOne.constr A fun i => MvPolynomial.X i
  exact DividedPowerAlgebra.lift h f fun m => (Submodule.mem_top : f m ∈ (⊤ : Ideal P))

private theorem dpEmbed_dp (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A))
    (i : ι) (n : ℕ) : dpEmbed hf (DividedPowerAlgebra.dp A n (Finsupp.single i 1)) =
      MvPolynomial.C (Ring.inverse (n.factorial : Kloc)) * MvPolynomial.X i ^ n := by
  classical
  let := awayRatAlgebra hf
  dsimp only [dpEmbed]
  rw [DividedPowerAlgebra.lift_apply_dp, DividedPowers.RatAlgebra.dpow_apply, ite_eq_left]
  · have he : (Finsupp.basisSingleOne.constr A (fun i : ι => (MvPolynomial.X i : P)))
        (Finsupp.single i (1 : A)) = MvPolynomial.X i := Finsupp.basisSingleOne.constr_basis A _ i
    rw [he]
    congr 1
    rw [← mul_one (Ring.inverse (n.factorial : P))]
    apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ (IsUnit.natCast_factorial_of_algebra ℚ _)).mpr
    rw [← map_natCast (MvPolynomial.C : Kloc →+* P), ← map_mul,
      Ring.mul_inverse_cancel _ (away_factorial_unit hf _), map_one]
  · exact Submodule.mem_top

private theorem dpEmbed_basis (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A))
    (a : ι →₀ ℕ) :
    dpEmbed hf (DividedPowers.dividedPowerPolynomialMonomialBasis A ι a) =
      MvPolynomial.monomial a (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Kloc)) := by
  classical
  rw [DividedPowers.dividedPowerPolynomialMonomialBasis_apply,
    DividedPowers.dividedPowerPolynomialMonomial, Finsupp.prod, map_prod]
  simp only [dpEmbed_dp, Finset.prod_mul_distrib, ← map_prod, MvPolynomial.prod_X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one]

private theorem dpEmbed_injective [IsDomain A] (hπ : π ≠ 0)
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A)) :
    Function.Injective (dpEmbed (ι := ι) hf) := by
  classical
  let b := DividedPowers.dividedPowerPolynomialMonomialBasis A ι
  apply (injective_iff_map_eq_zero (dpEmbed (ι := ι) hf)).mpr
  intro x hx
  apply b.repr.injective
  ext a
  have he := congrArg (fun p : P => p.coeff a) hx
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum] at he
  simp only [map_smul, b, dpEmbed_basis, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at he
  have hsum : (∑ j ∈ (b.repr x).support, (b.repr x j) •
      (if j = a then ∏ i ∈ j.support, Ring.inverse ((j i).factorial : Kloc) else 0)) =
        (b.repr x a) • (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Kloc)) := by
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · intro j _ h; rw [ite_eq_right h, smul_zero]
    · intro h; rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  simp only [Finsupp.coe_zero, Pi.zero_apply] at he
  rw [hsum] at he
  have hunit : IsUnit (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Kloc)) :=
    Finset.prod_induction _ IsUnit (fun _ _ hx hy => hx.mul hy) isUnit_one (fun i _ => by
      rw [Ring.inverse_of_isUnit (away_factorial_unit hf (a i))]
      exact Units.isUnit _)
  rw [Algebra.smul_def] at he
  have hzero : algebraMap A Kloc (b.repr x a) = 0 := (hunit.mul_right_cancel (he.trans (zero_mul _).symm))
  rw [map_zero, Finsupp.zero_apply]
  exact (IsLocalization.injective (S := Kloc) (M := Submonoid.powers π)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hπ))) (hzero.trans (map_zero _).symm)

private theorem scaled_generator (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A))
    (i : ι) (n : ℕ) : ∃ u : Aˣ,
      (MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * MvPolynomial.X i ^ n : P) =
        (u : A) • dpEmbed hf (DividedPowerAlgebra.dp A n (Finsupp.single i 1)) := by
  obtain ⟨u, hu⟩ := hf n
  refine ⟨u, ?_⟩
  let q := qFactorialVal Q n
  let f := algebraMap A Kloc
  have he : f π ^ q * f u = (n.factorial : Kloc) := by
    simpa only [map_mul, map_pow, map_natCast] using congrArg f hu
  have hmul : (f π ^ q) * (IsLocalization.Away.invSelf π ^ q : Kloc) = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have hfac := away_factorial_unit hf n
  have h : (IsLocalization.Away.invSelf π ^ q : Kloc) = f u * Ring.inverse (n.factorial : Kloc) := by
    apply hfac.mul_left_cancel
    calc
      (n.factorial : Kloc) * IsLocalization.Away.invSelf π ^ q =
          f u * (f π ^ q * IsLocalization.Away.invSelf π ^ q) := by rw [← he]; ring
      _ = f u := by rw [hmul, mul_one]
      _ = (n.factorial : Kloc) * (f u * Ring.inverse (n.factorial : Kloc)) := by
        rw [mul_left_comm, Ring.mul_inverse_cancel _ hfac, mul_one]
  rw [dpEmbed_dp, Algebra.smul_def, h, MvPolynomial.algebraMap_apply, map_mul, mul_assoc]

private theorem dpEmbed_range (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A)) :
    (dpEmbed (ι := ι) hf).range = Algebra.adjoin A
      ({z | ∃ (i : ι) (n : ℕ), z =
        MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * MvPolynomial.X i ^ n} : Set (MvPolynomial ι Kloc)) := by
  classical
  let L := Algebra.adjoin A ({z | ∃ (i : ι) (n : ℕ), z =
        MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * MvPolynomial.X i ^ n} : Set (MvPolynomial ι Kloc))
  have hgen (i : ι) (n : ℕ) : dpEmbed hf (DividedPowerAlgebra.dp A n (Finsupp.single i 1)) ∈ L := by
    obtain ⟨u, hu⟩ := scaled_generator hf i n
    have hm : (MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * MvPolynomial.X i ^ n : P) ∈ L :=
      Algebra.subset_adjoin ⟨i, n, rfl⟩
    rw [hu] at hm
    have h := L.smul_mem hm (↑u⁻¹ : A)
    rwa [smul_smul, Units.inv_mul, one_smul] at h
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    let b := DividedPowers.dividedPowerPolynomialMonomialBasis A ι
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply L.sum_mem
    intro a _
    change dpEmbed hf ((b.repr x a) • b a) ∈ L
    rw [map_smul]
    apply L.smul_mem
    rw [show b a = DividedPowers.dividedPowerPolynomialMonomial A a from
        DividedPowers.dividedPowerPolynomialMonomialBasis_apply A a,
      DividedPowers.dividedPowerPolynomialMonomial, Finsupp.prod, map_prod]
    exact L.prod_mem fun i _ => hgen i (a i)
  · apply Algebra.adjoin_le
    rintro _ ⟨i,n,rfl⟩
    obtain ⟨u,hu⟩ := scaled_generator hf i n
    rw [hu]
    exact (dpEmbed hf).range.smul_mem ⟨_, rfl⟩ (u : A)

/-- Paper: Complete (III.4.4.1.2), p. 336, and the degree-one calculation on p. 338.
Each embedded bar algebra has the factorial-divided monomials as a basis. -/
private theorem bar_divided_basis [IsDomain A] (hπ : π ≠ 0)
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A))
    {l : ℕ} (U : HodgeTateBar A π Q l) (n : ℕ) :
    ∃ b : Module.Basis ((Fin n × Fin l) →₀ ℕ) A (U.bar.obj ⦋n⦌),
      ∀ a, U.embed ⦋n⦌ (b a) = MvPolynomial.monomial a
        (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Kloc)) := by
  let e := AlgEquiv.ofInjective (dpEmbed (ι := Fin n × Fin l) hf) (dpEmbed_injective hπ hf)
  let h := (dpEmbed_range (ι := Fin n × Fin l) hf).trans (U.lattice ⦋n⦌).symm
  let f := (e.trans (Subalgebra.equivOfEq _ _ h)).trans
    (AlgEquiv.ofInjective (U.embed ⦋n⦌) (U.inj ⦋n⦌)).symm
  have he (x) : U.embed ⦋n⦌ (f x) = dpEmbed hf x := by
    dsimp only [f, AlgEquiv.trans_apply]
    rw [← AlgEquiv.ofInjective_apply (U.embed ⦋n⦌) (U.inj ⦋n⦌), AlgEquiv.apply_symm_apply]
    rfl
  let b := (DividedPowers.dividedPowerPolynomialMonomialBasis A (Fin n × Fin l)).map f.toLinearEquiv
  refine ⟨b, fun a => ?_⟩
  rw [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, he, dpEmbed_basis]

end

section

open SimplexCategory Masullo.ADIV.PrimeComparison.HodgeTateCup Masullo.ADIV.PrimeComparison

variable {A : Type} [CommRing A] {π : A} {Q l : ℕ} (U : HodgeTateBar A π Q l)
local notation "N" => (Functor.obj (RelativeAlgebra.cochains A) (HodgeTateBar.bar U))
local notation "V" => (Functor.obj (RelativeAlgebra.modules A) (HodgeTateBar.bar U))
local notation "P" n => MvPolynomial (Fin n × Fin l) (Localization.Away π)
private theorem bar_has_X (hQ : 1 < Q) (n : ℕ) (i : Fin n × Fin l) :
    ∃ x : U.bar.obj ⦋n⦌, U.embed ⦋n⦌ x = MvPolynomial.X i := by
  have h : (MvPolynomial.X i : P n) ∈ (U.embed ⦋n⦌).range := by
    rw [U.lattice]
    apply Algebra.subset_adjoin
    refine ⟨i, 1, ?_⟩
    have hv : qFactorialVal Q 1 = 0 := by
      simp only [qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.div_eq_of_lt hQ]
    simp only [hv, pow_zero, MvPolynomial.C_1, one_mul, pow_one]
  exact h

private theorem embed_subinterval {m n : ℕ} (k : ℕ) (hk : k + m ≤ n)
    (x : U.bar.obj ⦋m⦌) :
    U.embed ⦋n⦌ (U.bar.map (subinterval k m hk) x) =
      MvPolynomial.rename (fun i : Fin m × Fin l => (⟨i.1.val+k, by change i.1.val + k < n; have := i.1.isLt; change i.1.val < m at this; omega⟩, i.2))
        (U.embed ⦋m⦌ x) := by
  rw [U.subdivision]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have hv (j : Fin (m+1)) : ((subinterval k m hk).toOrderHom j).val = j.val+k := rfl
  rw [Finset.sum_eq_single (⟨i.1.val+k, by have := i.1.isLt; change i.1.val < m at this; omega⟩ : Fin n)]
  · rw [ite_eq_left]
    simp only [Fin.le_def, Fin.lt_def, hv, Fin.val_castSucc, Fin.val_succ]
    omega
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    apply hj
    apply Fin.ext
    change j.val = i.1.val + k
    simp only [Fin.le_def, Fin.lt_def, hv, Fin.val_castSucc, Fin.val_succ] at h
    omega
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private theorem primitive_closed (x : U.bar.obj ⦋1⦌) (i : Fin l)
    (hx : U.embed ⦋1⦌ x = MvPolynomial.X (0, i)) :
    diagonalDifferential U.bar 1 x = 0 := by
  apply U.inj ⦋2⦌
  rw [diagonalDifferential_apply, map_sum, map_zero]
  simp only [map_zsmul, U.subdivision, hx, MvPolynomial.aeval_X, Fin.sum_univ_succ]
  -- Three faces: keep the second edge, split, keep the first edge.
  norm_num [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, Fin.le_def]

private theorem product_closed (n : ℕ) (I : Fin n → Fin l)
    (x : U.bar.obj ⦋n⦌) (hx : U.embed ⦋n⦌ x = ∏ k : Fin n, MvPolynomial.X (k, I k))
    (hQ : 1 < Q) : diagonalDifferential U.bar n x = 0 := by
  induction n with
  | zero =>
    have h : x = 1 := U.inj _ (by simpa only [map_one, Fin.prod_univ_zero] using hx)
    subst x
    simp [diagonalDifferential_apply, Fin.sum_univ_two]
  | succ n ih =>
    obtain ⟨y,hy⟩ : ∃ y : U.bar.obj ⦋n⦌,
        U.embed ⦋n⦌ y = ∏ k : Fin n, MvPolynomial.X (k, I k.castSucc) := by
      choose y hy using fun k : Fin n => bar_has_X U hQ n (k,I k.castSucc)
      exact ⟨∏ k, y k, by simp only [map_prod,hy]⟩
    obtain ⟨z,hz⟩ := bar_has_X U hQ 1 (0,I (Fin.last n))
    have he : x = aw U.bar (rfl : n+1 = n+1) y z := by
      apply U.inj ⦋n+1⦌
      rw [hx, aw, map_mul]
      change _ = U.embed ⦋n+1⦌ (U.bar.map _ y) * U.embed ⦋n+1⦌ (U.bar.map _ z)
      rw [embed_subinterval, embed_subinterval, hy, hz, map_prod, MvPolynomial.rename_X,
        Fin.prod_univ_castSucc]
      simp only [MvPolynomial.rename_X, Nat.add_zero, Fin.val_zero, Nat.zero_add]
      rfl
    rw [he, aw_leibniz, ih (fun k => I k.castSucc) y hy, primitive_closed U z _ hz]
    simp only [aw, map_zero, zero_mul, mul_zero, smul_zero, add_zero]

private theorem product_normalized (n : ℕ) (I : Fin n → Fin l)
    (x : U.bar.obj ⦋n⦌) (hx : U.embed ⦋n⦌ x = ∏ k : Fin n, MvPolynomial.X (k,I k)) :
    ∃ z : (N).X n, ((RelativeTotal.inclusion A).app V).f n z = x := by
  change ∃ z : RelativeTotal.term V n, _
  have hn : x ∈ RelativeTotal.term V n := by
    cases n with
    | zero =>
      change (x : (V).obj ⦋0⦌) ∈ (⊤ : Submodule A ((V).obj ⦋0⦌))
      trivial
    | succ n =>
      apply (RelativeTotal.mem_term V n _).mpr
      intro i
      change U.bar.map (σ i) x = 0
      apply U.inj ⦋n⦌
      rw [U.subdivision, hx, map_zero, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [MvPolynomial.aeval_X]
      have h1 : (σ i).toOrderHom i.castSucc = i := Fin.predAbove_castSucc_self i
      have h2 : (σ i).toOrderHom i.succ = i := Fin.predAbove_succ_self i
      rw [h1,h2]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => (not_lt_of_ge h.1) h.2
  exact ⟨⟨x, hn⟩, RelativeTotal.inclusion_val V n _⟩

/-- The successive primitive edge products belong to the normalized cochain cycles. -/
private theorem normalizedProductCycle (hQ : 1 < Q) (n : ℕ) (I : Fin n → Fin l) :
    ∃ z : (N).X n, U.embed ⦋n⦌ (((RelativeTotal.inclusion A).app V).f n z) =
      ∏ k, MvPolynomial.X (k, I k) ∧ (N).d n (n+1) z = 0 := by
  choose y hy using fun k : Fin n => bar_has_X U hQ n (k,I k)
  let x := ∏ k, y k
  have hx : U.embed ⦋n⦌ x = ∏ k, MvPolynomial.X (k,I k) := by simp only [x, map_prod,hy]
  obtain ⟨z,hz⟩ := product_normalized U n I x hx
  change RelativeTotal.term V n at z
  refine ⟨z, congrArg (U.embed ⦋n⦌) hz |>.trans hx, ?_⟩
  change (RelativeTotal.normalized V).d n (n+1) z = 0
  rw [RelativeTotal.normalized_d]
  apply Subtype.ext
  change (RelativeTotal.step V n z).val = 0
  rw [RelativeTotal.step_val]
  have h := product_closed U n I x hx hQ
  rw [diagonalDifferential_apply] at h
  have hz' : z.val = x := (RelativeTotal.inclusion_val V n z).symm.trans hz
  rw [hz']
  exact h

private theorem cycle_iff_int {B : Type} [CommRing B] (K : CochainComplex (ModuleCat.{0} B) ℤ)
    (i : ℤ) (x : K.X i) : K.d i (i+1) x = 0 ↔ ∃ z, K.iCycles i z = x := by
  let sc := ShortComplex.mk _ _ (K.iCycles_d i (i+1))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (sc.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1) (CochainComplex.next _ _))) x

private theorem baseChangedProductCycle (hQ : 1 < Q) (B : Type) [CommRing B] [Algebra A B]
    (n : ℕ) (I : Fin n → Fin l) :
    let j := algebraMap A B
    let C := ((ModuleCat.extendScalars j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (hodgeTateBarComplex U)
    ∃ (z : (N).X n) (a : C.cycles (n : ℤ)),
      U.embed ⦋n⦌ (((RelativeTotal.inclusion A).app V).f n z) = ∏ k, MvPolynomial.X (k,I k) ∧
      C.iCycles (n : ℤ) a = (1 : B) ⊗ₜ[A,j]
        ((N).extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z := by
  dsimp only
  obtain ⟨z,hz,hd⟩ := normalizedProductCycle U hQ n I
  let K := hodgeTateBarComplex U
  let j := algebraMap A B
  let C := ((ModuleCat.extendScalars j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let zi := ((N).extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z
  have hK : K.d (n : ℤ) ((n : ℤ)+1) zi = 0 := by
    change ((N).extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n : ℤ)+1) zi = 0
    rw [show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) by omega, HomologicalComplex.extend_d_eq _ _
      (ComplexShape.embeddingUpNat_f n) (ComplexShape.embeddingUpNat_f (n+1))]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    have he : ((N).extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).hom zi = z := by
      exact ConcreteCategory.congr_hom (((N).extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv_hom_id) z
    rw [he, hd, map_zero]
  have hC : C.d (n : ℤ) ((n : ℤ)+1) ((1 : B) ⊗ₜ[A,j] zi) = 0 := by
    change (ModuleCat.extendScalars j).map (K.d (n : ℤ) ((n : ℤ)+1)) ((1 : B) ⊗ₜ[A,j] zi) = 0
    refine (ModuleCat.ExtendScalars.map_tmul j (K.d (n : ℤ) ((n : ℤ)+1)) 1 zi).trans ?_
    rw [hK, TensorProduct.tmul_zero]
    rfl
  obtain ⟨a, ha⟩ := (cycle_iff_int C (n : ℤ) _).mp hC
  exact ⟨z, a, hz, ha⟩

end

section

private theorem negative (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    {π : O} {Q l : ℕ} (U : HodgeTateBar O π Q l)
    (i : ℤ) (hi : i < 0) :
    IsZero ((htBarChartLinearComplex M v w U R).homology i) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  let N := (RelativeAlgebra.cochains O).obj U.bar
  have hz := N.isZero_extend_X ComplexShape.embeddingUpNat i (fun j => by
    simp only [ComplexShape.embeddingUpNat_f]
    omega)
  exact (ModuleCat.extendScalars (algebraMap O (T R))).map_isZero hz

private theorem frameBasis {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {l : ℕ}
    (fr : MvPolynomial (Fin l) A →ₐ[A] R) (et : fr.toRingHom.Etale) :
    ∃ b : Module.Basis (Fin l) R Ω[R⁄A], ∀ i, b i = KaehlerDifferential.D A R (fr (MvPolynomial.X i)) := by
  let P := MvPolynomial (Fin l) A
  let : Algebra P R := fr.toRingHom.toAlgebra
  let : IsScalarTower A P R := IsScalarTower.of_algebraMap_eq fun a ↦ (fr.commutes a).symm
  let : Algebra.Etale P R := et.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis A (Fin l)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A P R)
  refine ⟨b, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

private theorem uniqueComparison (R : CommAlgCat.{0} (𝓞 H)) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (b : Module.Basis (Fin l) (T R) Ω[T R⁄O])
    (hb : ∀ i, b i = KaehlerDifferential.D O (T R)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))))
    (e e' : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ))
    (he : IsHTBarExteriorComparison M v w R frame U e)
    (he' : IsHTBarExteriorComparison M v w R frame U e') : e = e' := by
  rw [isHTBarExteriorComparison_def] at he he'
  funext n
  apply LinearEquiv.toLinearMap_injective
  apply (b.exteriorPower n).ext
  intro s
  let I := Set.powersetCard.ofFinEmbEquiv.symm s
  obtain ⟨z, a, hz, ha, h⟩ := he n I
  obtain ⟨z', a', hz', ha', h'⟩ := he' n I
  have hzz : z = z' := by
    apply Subtype.ext
    have hh := U.inj ⦋n⦌ (hz.trans hz'.symm)
    exact ((RelativeTotal.inclusion_val ((RelativeAlgebra.modules O).obj U.bar) n z).symm.trans
      hh).trans (RelativeTotal.inclusion_val ((RelativeAlgebra.modules O).obj U.bar) n z')
  subst z'
  have haa : a = a' := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((htBarChartLinearComplex M v w U R).iCycles (n : ℤ)))
    exact ha.trans ha'.symm
  subst a'
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  simp only [Function.comp_def, hb, LinearEquiv.coe_toLinearMap]
  exact h.trans h'.symm

private theorem existenceFromBasis (R : CommAlgCat.{0} (𝓞 H)) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (b : Module.Basis (Fin l) (T R) Ω[T R⁄O])
    (hb : ∀ i, b i = KaehlerDifferential.D O (T R)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))))
    (bc : ∀ n : ℕ, Module.Basis (Fin n ↪o Fin l) (T R)
      ((htBarChartLinearComplex M v w U R).homology (n : ℤ)))
    (hbc : let N := (RelativeAlgebra.cochains O).obj U.bar
      let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
      let B := htBarChartLinearComplex M v w U R
      let j := algebraMap O (T R)
      ∀ (n : ℕ) (I : Fin n ↪o Fin l), ∃ (z : N.X n) (a : B.cycles (n : ℤ)),
        U.embed ⦋n⦌ (inc.f n z) = ∏ k : Fin n, MvPolynomial.X (k, I k) ∧
        B.iCycles (n : ℤ) a = (1 : T R) ⊗ₜ[O,j]
          (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z ∧
        bc n I = B.homologyπ (n : ℤ) a) :
    (∃! e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ),
      IsHTBarExteriorComparison M v w R frame U e) ∧
    ∀ i : ℤ, i < 0 → IsZero ((htBarChartLinearComplex M v w U R).homology i) := by
  let bf := fun n => (b.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let e := fun n => (bf n).equiv (bc n) (Equiv.refl _)
  have hbf (n : ℕ) (I : Fin n ↪o Fin l) : bf n I =
      exteriorPower.ιMulti (T R) n (fun k ↦ KaehlerDifferential.D O (T R)
        (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k))))) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    congr 1
    exact funext fun k => hb (I k)
  have he : IsHTBarExteriorComparison M v w R frame U e := by
    rw [isHTBarExteriorComparison_def]
    dsimp only
    intro n I
    obtain ⟨z, a, hz, ha, h⟩ := hbc n I
    refine ⟨z, a, hz, ha, ?_⟩
    rw [← hbf]
    change (bf n).equiv (bc n) (Equiv.refl _) (bf n I) = _
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    exact h
  exact ⟨⟨e, he, fun e' he' => uniqueComparison M v w R frame U b hb e' e he' he⟩,
    negative M v w R U⟩

end

section

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
variable {π : A} {Q l : ℕ}

/-- Paper: Complete Theorem III.4.4.1.1, p. 338 (cut calculation).
In a divided monomial basis, normalized bar cochains split by total multidegree.
Splitting a positive edge exponent into two nonzero exponents inserts a cut with
its alternating sign. The one-direction contraction deletes the first cut, and
the multivariable calculation leaves the increasing words of distinct primitive
coordinates. This computation applies after extension to any coefficient algebra. -/
theorem htBar_dividedMonomialHomology_basis (U : HodgeTateBar A π Q l) (hπ : π ≠ 0)
    (hf : ∀ n, Associated (π ^ qFactorialVal Q n) (n.factorial : A))
    (bd : ∀ n : ℕ, Module.Basis ((Fin n × Fin l) →₀ ℕ) A (U.bar.obj ⦋n⦌))
    (hbd : ∀ n a, U.embed ⦋n⦌ (bd n a) = MvPolynomial.monomial a
      (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Localization.Away π)))
    (n : ℕ) :
    let N := (RelativeAlgebra.cochains A).obj U.bar
    let j := algebraMap A B
    let C := ((ModuleCat.extendScalars j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (hodgeTateBarComplex U)
    ∀ (z : (Fin n ↪o Fin l) → N.X n) (a : (Fin n ↪o Fin l) → C.cycles (n : ℤ)),
      (∀ I, U.embed ⦋n⦌ (((RelativeTotal.inclusion A).app
        ((RelativeAlgebra.modules A).obj U.bar)).f n (z I)) =
          ∏ k, MvPolynomial.X (k, I k)) →
      (∀ I, C.iCycles (n : ℤ) (a I) = (1 : B) ⊗ₜ[A,j]
        (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv (z I)) →
      LinearIndependent B (fun I => C.homologyπ (n : ℤ) (a I)) ∧
      Submodule.span B (Set.range (fun I => C.homologyπ (n : ℤ) (a I))) = ⊤ := by
  intro N j C z a hz ha
  have hi : Function.Injective (algebraMap A (Localization.Away π)) :=
    IsLocalization.injective (S := Localization.Away π) (M := Submonoid.powers π)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hπ))
  obtain ⟨v,hv,hd⟩ := HTCuts.normalized_basis U hi (away_factorial_unit hf) bd hbd
  refine HTCuts.classes_basis j N v hd n a (fun I => ?_)
  have h : z I = v n (HTCuts.atom ∘ I) := by
    apply Subtype.ext
    have hh := U.inj ⦋n⦌ ((hz I).trans (hv n I).symm)
    let V := (RelativeAlgebra.modules A).obj U.bar
    exact ((RelativeTotal.inclusion_val V n (z I)).symm.trans hh).trans
      (RelativeTotal.inclusion_val V n _)
  exact (ha I).trans (by rw [h])

end

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. Clause c5. At local degree one the
cohomology of the bar side of (III.4.4.1.3) is the exterior algebra of relative forms
degree by degree over the twisted chart. The equivalence is fixed by the ordered frame
wedges and the primitive bar coordinates. -/
theorem htBarChart_degreeOne_exterior (hw : w.asIdeal.LiesOver v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : Bar l) :
    (∃! e : ∀ n : ℕ, (⋀[T R.obj]^n Ω[T R.obj⁄O]) ≃ₗ[T R.obj]
      (htBarChartLinearComplex M v w U R.obj).homology (n : ℤ),
      IsHTBarExteriorComparison M v w R.obj frame U e) ∧
    ∀ i : ℤ, i < 0 → IsZero ((htBarChartLinearComplex M v w U R.obj).homology i) := by
  have := htFibreRing_isDomain M v hw
  have hπ := uniformizerNonzero M v w hw
  have hf := factorialAssociated M v w hw hram hdeg
  choose bd hbd using bar_divided_basis hπ hf U
  obtain ⟨fr, hfr, het⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
  obtain ⟨b, hb⟩ := frameBasis fr het
  have hframe (i : Fin l) : b i = KaehlerDifferential.D O (T R.obj)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))) := by rw [hb, hfr]
  let N := (RelativeAlgebra.cochains O).obj U.bar
  let B := htBarChartLinearComplex M v w U R.obj
  have hc (n : ℕ) (I : Fin n ↪o Fin l) : ∃ (z : N.X n) (a : B.cycles (n : ℤ)),
      U.embed ⦋n⦌ (((RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)).f n z) =
        ∏ k, MvPolynomial.X (k, I k) ∧
      B.iCycles (n : ℤ) a = (1 : T R.obj) ⊗ₜ[O,algebraMap O (T R.obj)]
        (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z :=
    baseChangedProductCycle U (IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm v) (T R.obj) n I
  choose z a hz ha using hc
  have hh (n : ℕ) := htBar_dividedMonomialHomology_basis (B := T R.obj) U hπ hf bd hbd n
    (z n) (a n) (hz n) (ha n)
  let bc (n : ℕ) : Module.Basis (Fin n ↪o Fin l) (T R.obj) (B.homology (n : ℤ)) :=
    Module.Basis.mk (hh n).1 (hh n).2.ge
  apply existenceFromBasis M v w R.obj frame U b hframe bc
  dsimp only
  intro n I
  exact ⟨z n I, a n I, hz n I, ha n I, Module.Basis.mk_apply _ _ _⟩

/-- Paper: Complete Theorem III.4.4.1.1, pp. 336, 338. The Adams representative of an ordered
cup product, with a coefficient at vertex zero and the factors on successive edges.
Both inputs and the result are cochains before reduction by the first division factor. -/
@[expose] def adamsFrameCupLift (R : CommAlgCat.{0} (𝓞 H)) (n : ℕ)
    (a : ((adamsComplexExtFunctor M).obj R).X 0)
    (b : Fin n → ((adamsComplexExtFunctor M).obj R).X 1) :
    ((adamsComplexExtFunctor M).obj R).X (n : ℤ) :=
  let A := (adamsCosimplicialFunctor M).obj R
  let vertex : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  let edge (k : Fin n) : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom
    ⟨fun i ↦ ⟨k.val + i.val, by omega⟩,
      fun i j hij ↦ Nat.add_le_add_left hij k.val⟩
  let read (m : ℕ) :
      ((adamsComplexExtFunctor M).obj R).X (m : ℤ) ≅
        ((RelativeAlgebra.modules Sdisc).obj A).obj ⦋m⦌ :=
    (((adamsComplexFunctor M).obj R).extendXIso ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f m)) ≪≫
        eqToIso (congrArg (fun K ↦ K.X m) (adamsComplexFunctor_obj M R))
  let a₀ : A.obj ⦋0⦌ := (read 0).hom a
  let b₁ (k : Fin n) : A.obj ⦋1⦌ := (read 1).hom (b k)
  let u : A.obj ⦋n⦌ := A.map vertex a₀ * ∏ k : Fin n, A.map (edge k) (b₁ k)
  (read n).inv u

section

open SimplexCategory Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup

variable {A : Type} [CommRing A] (E : SimplexCategory ⥤ CommAlgCat.{0} A)

private def cupWord (n : ℕ) (a : E.obj ⦋0⦌) (b : Fin n → E.obj ⦋1⦌) : E.obj ⦋n⦌ :=
  E.map (subinterval 0 0 (by omega : 0+0 ≤ n)) a *
    ∏ k : Fin n, E.map (subinterval k.val 1 (by omega)) (b k)

private theorem subinterval_comp_eq {a b c : ℕ} (i j : ℕ) (hi : i+a ≤ b) (hj : j+b ≤ c) :
    subinterval i a hi ≫ subinterval j b hj = subinterval (i+j) a (by omega) := by
  ext k : 3
  apply Fin.ext
  change k.val + i + j = k.val + (i+j)
  omega

private theorem subinterval_self (n : ℕ) : subinterval 0 n (by omega : 0+n ≤ n) = 𝟙 ⦋n⦌ := by
  ext k : 3
  apply Fin.ext
  rfl

private theorem cupWord_zero (a : E.obj ⦋0⦌) (b : Fin 0 → E.obj ⦋1⦌) :
    cupWord E 0 a b = a := by
  simp only [cupWord, Fin.prod_univ_zero, mul_one, subinterval_self]
  change E.map (𝟙 ⦋0⦌) a = a
  exact ConcreteCategory.congr_hom (E.map_id _) _

private theorem cupWord_one (b : Fin 1 → E.obj ⦋1⦌) : cupWord E 1 1 b = b 0 := by
  simp only [cupWord, map_one, one_mul, Fin.prod_univ_one, Fin.val_zero, subinterval_self]
  change E.map (𝟙 ⦋1⦌) (b 0) = b 0
  exact ConcreteCategory.congr_hom (E.map_id _) _

private theorem cupWord_succ (n : ℕ) (a : E.obj ⦋0⦌) (b : Fin (n+1) → E.obj ⦋1⦌) :
    cupWord E (n+1) a b = aw E (rfl : n+1 = n+1)
      (cupWord E n a (fun k => b k.castSucc)) (b (Fin.last n)) := by
  rw [cupWord, Fin.prod_univ_castSucc, aw, cupWord]
  change _ = E.map _ (_ * ∏ k : Fin n, E.map _ (b k.castSucc)) * E.map _ (b (Fin.last n))
  rw [map_mul, map_prod, ← mul_assoc]
  congr 1
  · congr 1
    · rw [← ConcreteCategory.comp_apply, ← E.map_comp, subinterval_comp_eq]
    · apply Finset.prod_congr rfl
      intro k _
      rw [← ConcreteCategory.comp_apply, ← E.map_comp, subinterval_comp_eq]
      rfl

private theorem cupWord_diff (n : ℕ) (a : E.obj ⦋0⦌) (b : Fin n → E.obj ⦋1⦌)
    (hb : ∀ k, diagonalDifferential E 1 (b k) = 0) :
    diagonalDifferential E n (cupWord E n a b) =
      cupWord E (n+1) 1 (Fin.cons (diagonalDifferential E 0 a) b) := by
  induction n with
  | zero => rw [cupWord_zero, cupWord_one, Fin.cons_zero]
  | succ n ih =>
    rw [cupWord_succ, aw_leibniz, ih _ (fun k => hb k.castSucc), hb,
      cupWord_succ E (n+1) 1 (Fin.cons (diagonalDifferential E 0 a) b)]
    simp only [aw, map_zero, mul_zero, smul_zero, add_zero]
    congr 1
    apply congrArg ((E.map (subinterval 0 (n+1) (by omega : 0+(n+1) ≤ n+1+1))).hom)
    apply congrArg (cupWord E (n+1) 1)
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k => rfl

private theorem cupWord_divided_diff (n : ℕ) (a : E.obj ⦋0⦌) (b : Fin n → E.obj ⦋1⦌)
    (hb : ∀ k, diagonalDifferential E 1 (b k) = 0) (t : A) (da : E.obj ⦋1⦌)
    (ha : diagonalDifferential E 0 a = t • da) :
    diagonalDifferential E n (cupWord E n a b) =
      t • cupWord E (n+1) 1 (Fin.cons da b) := by
  rw [cupWord_diff E n a b hb, ha, cupWord, cupWord]
  simp only [map_one, one_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  change (E.map _).hom (t • da) * _ = _
  rw [map_smul, smul_mul_assoc]

end

section

open SimplexCategory Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup

variable (R : CommAlgCat.{0} (𝓞 H))
local notation "C" => (Functor.obj (adamsComplexExtFunctor M) R)
local notation "E" => (Functor.obj (adamsCosimplicialFunctor M) R)

private def adamsRead (n : ℕ) : (C).X (n : ℤ) ≅
    ((RelativeAlgebra.modules Sdisc).obj E).obj ⦋n⦌ :=
  (((adamsComplexFunctor M).obj R).extendXIso ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n)) ≪≫
      eqToIso (congrArg (fun K ↦ K.X n) (adamsComplexFunctor_obj M R))

private theorem readExtended_d {A : Type} [CommRing A]
    (D : SimplexCategory ⥤ CommAlgCat.{0} A)
    (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (hK : K = (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} A)).obj
      (D ⋙ forget₂ (CommAlgCat.{0} A) (AlgCat.{0} A) ⋙ forget₂ (AlgCat.{0} A) (ModuleCat.{0} A)))
    (n : ℕ) (a : (K.extend ComplexShape.embeddingUpNat).X (n : ℤ)) :
    let read (k : ℕ) := K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f k) ≪≫
      eqToIso (congrArg (fun L ↦ L.X k) hK)
    (read (n+1)).hom ((K.extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) =
      diagonalDifferential D n ((read n).hom a) := by
  subst K
  dsimp only
  rw [HomologicalComplex.extend_d_eq _ _ (ComplexShape.embeddingUpNat_f n)
    (ComplexShape.embeddingUpNat_f (n+1))]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id, ModuleCat.comp_apply]
  erw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  exact affineCochains_d_apply D n _

private theorem adamsRead_d (n : ℕ) (a : (C).X (n : ℤ)) :
    (adamsRead M R (n+1)).hom ((C).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) =
      diagonalDifferential E n ((adamsRead M R n).hom a) :=
  readExtended_d E ((adamsComplexFunctor M).obj R) (adamsComplexFunctor_obj M R) n a

private theorem adamsRead_cup (n : ℕ) (a : (C).X 0) (b : Fin n → (C).X 1) :
    (adamsRead M R n).hom (adamsFrameCupLift M R n a b) =
      cupWord E n ((adamsRead M R 0).hom a) (fun k => (adamsRead M R 1).hom (b k)) := by
  let vertex : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  let edge (k : Fin n) : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom
    ⟨fun i ↦ ⟨k.val + i.val, by omega⟩, fun i j hij ↦ Nat.add_le_add_left hij k.val⟩
  have hv : vertex = subinterval 0 0 (by omega) := by
    ext i : 3
    apply Fin.ext
    exact (Fin.eq_zero i).symm ▸ rfl
  have he (k : Fin n) : edge k = subinterval k.val 1 (by omega) := by
    ext i : 3
    apply Fin.ext
    change k.val + i.val = i.val + k.val
    omega
  let x : (E).obj ⦋n⦌ := (E).map vertex ((adamsRead M R 0).hom a) *
    ∏ k : Fin n, (E).map (edge k) ((adamsRead M R 1).hom (b k))
  calc
    _ = x := ConcreteCategory.congr_hom (adamsRead M R n).inv_hom_id x
    _ = _ := by
      dsimp only [x, cupWord]
      rw [hv]
      simp only [he]

/-- Paper: Complete Theorem III.4.4.1.1, p. 338. The actual unit of the degree-zero Adams
algebra read as a cochain. It supplies the coefficient in a pure product of divided boundaries. -/
def adamsUnitLift : (C).X 0 := (adamsRead M R 0).inv (1 : (E).obj ⦋0⦌)

private theorem adamsFrameCupLift_divided_d (n : ℕ) (a : (C).X 0) (b : Fin n → (C).X 1)
    (hb : ∀ k, (C).d 1 2 (b k) = 0) (t : Sdisc) (da : (C).X 1)
    (ha : (C).d 0 1 a = t • da) :
    (C).d (n : ℤ) ((n+1 : ℕ) : ℤ) (adamsFrameCupLift M R n a b) =
      t • adamsFrameCupLift M R (n+1) (adamsUnitLift M R) (Fin.cons da b) := by
  apply (ModuleCat.mono_iff_injective (adamsRead M R (n+1)).hom).mp inferInstance
  rw [adamsRead_d, map_smul, adamsRead_cup, adamsRead_cup]
  have hcl (k : Fin n) : diagonalDifferential E 1 ((adamsRead M R 1).hom (b k)) = 0 := by
    refine (adamsRead_d M R 1 (b k)).symm.trans ?_
    exact (congrArg (fun z : (C).X 2 => (adamsRead M R 2).hom z) (hb k)).trans (map_zero _)
  have hac : diagonalDifferential E 0 ((adamsRead M R 0).hom a) =
      t • (adamsRead M R 1).hom da := by
    refine (adamsRead_d M R 0 a).symm.trans ?_
    exact (congrArg (fun z : (C).X 1 => (adamsRead M R 1).hom z) ha).trans (map_smul _ _ _)
  rw [cupWord_divided_diff E n _ _ hcl t _ hac]
  have hunit : (adamsRead M R 0).hom (adamsUnitLift M R) = (1 : (E).obj ⦋0⦌) :=
    ConcreteCategory.congr_hom (adamsRead M R 0).inv_hom_id _
  erw [hunit]
  congr 1
  apply congrArg (cupWord E (n+1) 1)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ k => rfl

end

section

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : A)
variable (K : CochainComplex (ModuleCat.{0} A) ℤ)
local notation "G" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ))
local notation "L" => (Functor.obj G K)
local notation "W" h => (Functor.obj G (bockstein t K h))

/-- Transport the differential of a specialized Bockstein quotient using the
representative formula for its homology isomorphism. -/
private theorem specializedBockstein_class_d (ht : ∀ i, IsSMulRegular (K.X i) t)
    (ρ : ∀ i : ℤ, (W ht).X i ≅ (L).homology i)
    (hρ : ∀ (i : ℤ) (x : decalageCycles t K i),
      ∃ z : (L).cycles i, (L).iCycles i z = (1 : B) ⊗ₜ[A,f] x.val ∧
        (ρ i).hom ((1 : B) ⊗ₜ[A,f] (Submodule.Quotient.mk (p := bocksteinRel t K i) x)) =
          (L).homologyπ i z)
    (i : ℤ) (x : K.X i) (y : K.X (i+1)) (hd : K.d i (i+1) x = t • y)
    (z : (L).cycles i) (z' : (L).cycles (i+1))
    (hz : (L).iCycles i z = (1 : B) ⊗ₜ[A,f] x)
    (hz' : (L).iCycles (i+1) z' = (1 : B) ⊗ₜ[A,f] y) :
    (W ht).d i (i+1) ((ρ i).inv ((L).homologyπ i z)) =
      (ρ (i+1)).inv ((L).homologyπ (i+1) z') := by
  let a : decalageCycles t K i := ⟨x, (mem_decalageCycles_iff t K i x).mpr ⟨y,hd.symm⟩⟩
  let b := decalageD t K ht i a
  have hby : b.val = y := ht (i+1) ((smul_decalageDiv t K ht i a).trans hd)
  obtain ⟨u,hu,hρu⟩ := hρ i a
  obtain ⟨u',hu',hρu'⟩ := hρ (i+1) b
  have hzu : u = z := (ModuleCat.mono_iff_injective ((L).iCycles i)).mp inferInstance (hu.trans hz.symm)
  have hz'u' : u' = z' := (ModuleCat.mono_iff_injective ((L).iCycles (i+1))).mp inferInstance (by rw [hu',hby,hz'])
  subst u
  subst u'
  let qa : (W ht).X i := (1 : B) ⊗ₜ[A,f] (Submodule.Quotient.mk (p := bocksteinRel t K i) a)
  let qb : (W ht).X (i+1) := (1 : B) ⊗ₜ[A,f] (Submodule.Quotient.mk (p := bocksteinRel t K (i+1)) b)
  have ha : (ρ i).inv ((L).homologyπ i z) = qa :=
    (congrArg (fun x : (L).homology i => (ρ i).inv x) hρu.symm).trans
      (ConcreteCategory.congr_hom (ρ i).hom_inv_id qa)
  have hb : (ρ (i+1)).inv ((L).homologyπ (i+1) z') = qb :=
    (congrArg (fun x : (L).homology (i+1) => (ρ (i+1)).inv x) hρu'.symm).trans
      (ConcreteCategory.congr_hom (ρ (i+1)).hom_inv_id qb)
  calc
    _ = (W ht).d i (i+1) qa := congrArg (fun x : (W ht).X i => (W ht).d i (i+1) x) ha
    _ = qb := (ModuleCat.ExtendScalars.map_tmul f ((bockstein t K ht).d i (i+1)) 1 _).trans
      (congrArg (fun q => (1 : B) ⊗ₜ[A,f] q) (bockstein_d_mk t K ht i a))
    _ = _ := hb.symm

end

section

private theorem chartTmul (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    (s : twistedHtFibreRing M v w) (r : R) :
    (s ⊗ₜ[𝓞 H] r : T R) = (twistedHtFibreRingEquiv M v w s) • htTwistedAlgebra.coord M v w r := by
  rw [Algebra.smul_def]
  change _ = ((twistedHtFibreRingEquiv M v w).symm
    (twistedHtFibreRingEquiv M v w s) ⊗ₜ[𝓞 H] (1 : R)) * ((1 : twistedHtFibreRing M v w) ⊗ₜ[𝓞 H] r)
  rw [RingEquiv.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Coefficient multiples of the frame wedges by elements of the original chart
span the relative exterior powers as modules over the fibre ring. -/
private theorem weightedFrame_ext (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    {l n : ℕ} (b : Module.Basis (Fin l) (T R) Ω[T R⁄O])
    (x : Fin l → R) (hb : ∀ i, b i = KaehlerDifferential.D O (T R) (htTwistedAlgebra.coord M v w (x i)))
    {P : Type} [AddCommGroup P] [Module O P]
    (f g : (⋀[T R]^n Ω[T R⁄O]) →ₗ[O] P)
    (h : ∀ (I : Fin n ↪o Fin l) (r : R),
      f (htTwistedAlgebra.coord M v w r • exteriorPower.ιMulti (T R) n
        (fun k => KaehlerDifferential.D O (T R) (htTwistedAlgebra.coord M v w (x (I k))))) =
      g (htTwistedAlgebra.coord M v w r • exteriorPower.ιMulti (T R) n
        (fun k => KaehlerDifferential.D O (T R) (htTwistedAlgebra.coord M v w (x (I k)))))) : f = g := by
  let bf := (b.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have hbf (I : Fin n ↪o Fin l) : bf I = exteriorPower.ιMulti (T R) n
      (fun k => KaehlerDifferential.D O (T R) (htTwistedAlgebra.coord M v w (x (I k)))) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    congr 1
    exact funext fun k => hb (I k)
  have hs (I : Fin n ↪o Fin l) (t : T R) : f (t • bf I) = g (t • bf I) := by
    let u : (T R) →ₗ[O] (⋀[T R]^n Ω[T R⁄O]) :=
      { toFun := fun t => t • bf I
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a b => smul_assoc a b _ }
    change f (u t) = g (u t)
    induction t using TensorProduct.inductionOn with
    | tmul a r =>
      have hu := congrArg u (chartTmul M v w R a r)
      have hu' : u (twistedHtFibreRingEquiv M v w a • htTwistedAlgebra.coord M v w r) =
          (twistedHtFibreRingEquiv M v w a) • (htTwistedAlgebra.coord M v w r • bf I) :=
        u.map_smul _ _
      erw [hu, hu', f.map_smul, g.map_smul, hbf, h]
    | add a z ha hz =>
      erw [u.map_add, f.map_add, g.map_add, ha, hz]
  apply LinearMap.ext
  intro ω
  rw [← bf.linearCombination_repr ω, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => hs I _

end

section

/-- The exterior comparison after restriction of scalars to the fibre ring. -/
def htBarExteriorClassMap (R : Type) [CommRing R] [Algebra (𝓞 H) R] {l : ℕ} (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ)) (n : ℕ) :
    (KaehlerDifferential.deRhamComplex O (T R)).X n ⟶ (htBarChartComplex M v w U R).homology (n : ℤ) := by
  let L := htBarChartLinearComplex M v w U R
  let J := ModuleCat.restrictScalars (algebraMap O (T R))
  let res := (L.sc (n : ℤ)).mapHomologyIso J
  let f : ModuleCat.of (T R) (⋀[T R]^n Ω[T R⁄O]) ⟶ L.homology (n : ℤ) := ModuleCat.ofHom (e n).toLinearMap
  exact J.map f ≫ res.inv ≫ eqToHom (congrArg (fun K ↦ K.homology (n : ℤ))
    (htBarChartLinearComplex_restrictScalars M v w U R))

/-- Value of the exterior comparison in the coefficient category of the fibre. -/
theorem htBarExteriorClassMap_apply (R : Type) [CommRing R] [Algebra (𝓞 H) R] {l : ℕ} (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ)) (n : ℕ)
    (ω : (⋀[T R]^n Ω[T R⁄O])) :
    htBarExteriorClassMap M v w R U e n ω =
      ((((htBarChartLinearComplex M v w U R).sc (n : ℤ)).mapHomologyIso
        (ModuleCat.restrictScalars (algebraMap O (T R)))).inv ≫
        eqToHom (congrArg (fun K ↦ K.homology (n : ℤ))
          (htBarChartLinearComplex_restrictScalars M v w U R))) (e n ω) := by rfl

end

section

local notation "t" => M.divisionFactor v 1

private theorem htFibre_flatFactor :
    ∃ q : (Sdisc ⧸ Ideal.span {t}) →+* O,
      q.Flat ∧ q.comp (Ideal.Quotient.mk _) = toHtFibreRing M v w := by
  let I : Ideal Sdisc := Ideal.span {t}
  let L := htLocalizedDisc w
  have hI : I.map (algebraMap Sdisc L) = htFibreIdeal M v w := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let q₀ := algebraMap (Sdisc ⧸ I) (L ⧸ I.map (algebraMap Sdisc L))
  let e := Ideal.quotEquivOfEq hI
  refine ⟨e.toRingHom.comp q₀, ?_, ?_⟩
  · have hflat : q₀.Flat := RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (L ⧸ I.map (algebraMap Sdisc L))
        (Algebra.algebraMapSubmonoid (Sdisc ⧸ I) (discUnitMonoid w)))
    exact hflat.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  · ext x
    rfl

private theorem htFibre_divisionFactor_regular : IsRegular t := by
  apply isRegular_iff_ne_zero.mpr
  intro ht
  have hc := M.divisionFactor_constantCoeff v 0
  rw [Nat.zero_add, ht, map_zero, pow_zero, RingOfIntegers.mapAlgEquiv_one_apply] at hc
  have h := c.generates v
  rw [← hc, Ideal.span_singleton_zero] at h
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot h.symm

private theorem htDerivedComparison
    (K : CochainComplex (ModuleCat.{0} Sdisc) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (toHtFibreRing M v w)).comparison.app K) := by
  obtain ⟨q, hflat, hq⟩ := htFibre_flatFactor M v w
  rw [← hq]
  apply isIso_baseChange_comparison_comp_flat _ q hflat
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
    (htFibre_divisionFactor_regular M v) K hK

private theorem htBocksteinReduction
    (K : CochainComplex (ModuleCat.{0} Sdisc) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    let f := toHtFibreRing M v w
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
    let A := G.obj K
    let W := bockstein t K hK
    ∃ ρ : ∀ i : ℤ, (G.obj W).X i ≅ A.homology i,
      ∀ (i : ℤ) (x : decalageCycles t K i),
        ∃ z : A.cycles i, A.iCycles i z = (1 : O) ⊗ₜ[Sdisc,f] x.val ∧
          (ρ i).hom ((1 : O) ⊗ₜ[Sdisc,f]
            (Submodule.Quotient.mk (p := bocksteinRel t K i) x)) = A.homologyπ i z := by
  intro f G A W
  choose ρ hρ using bockstein_flat_specialization t K hK f (htFibre_flatFactor M v w)
  exact ⟨ρ, hρ⟩

end

section

open HomologicalComplex Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup

variable (R : CommAlgCat.{0} (𝓞 H))
local notation "C" => (Functor.obj (adamsComplexExtFunctor M) R)
local notation "E" => (Functor.obj (adamsCosimplicialFunctor M) R)
local notation "f" => toHtFibreRing M v w
local notation "t" => M.divisionFactor v 1
local notation "G" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ))
local notation "A" => (Functor.obj G C)

/-- The specialized differential on the reduced Adams complex, in degrees zero and one. -/
private theorem adamsBeta :
    ∃ β : (A).homology 0 ⟶ (A).homology 1,
      ∀ (x : (C).X 0) (y : (C).X 1), (C).d 0 1 x = t • y →
        ∀ (z : (A).cycles 0) (z' : (A).cycles 1), (A).iCycles 0 z = (1 : O) ⊗ₜ[Sdisc,f] x →
          (A).iCycles 1 z' = (1 : O) ⊗ₜ[Sdisc,f] y →
            β ((A).homologyπ 0 z) = (A).homologyπ 1 z' := by
  have hreg := adamsComplexExt_divisionFactor_regular M R v 1
  obtain ⟨ρ,hρ⟩ := htBocksteinReduction M v w C hreg
  let W := bockstein t C hreg
  refine ⟨(ρ 0).inv ≫ ((G).obj W).d 0 1 ≫ (ρ 1).hom, ?_⟩
  intro x y hxy z z' hz hz'
  have h := specializedBockstein_class_d f t C hreg ρ hρ 0 x y hxy z z' hz hz'
  exact (congrArg (fun a => (ρ 1).hom a) h).trans
    (ConcreteCategory.congr_hom (ρ 1).inv_hom_id _)

private theorem edge_comparison {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ))
    (he : IsHTBarExteriorComparison M v w R frame U e)
    (b : Module.Basis (Fin l) (T R) Ω[T R⁄O])
    (hb : ∀ i, b i = KaehlerDifferential.D O (T R)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))))
    (u : Fin l → U.bar.obj ⦋1⦌) (hu : ∀ i, U.embed ⦋1⦌ (u i) = MvPolynomial.X (0,i)) :
    let N := (RelativeAlgebra.cochains O).obj U.bar
    let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
    let B := htBarChartLinearComplex M v w U R
    ∀ (n : ℕ) (I : Fin n ↪o Fin l), ∃ (x : N.X n) (a : B.cycles (n : ℤ)),
      inc.f n x = edges U.bar n (u ∘ I) ∧
      B.iCycles (n : ℤ) a = (1 : T R) ⊗ₜ[O,algebraMap O (T R)]
        (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv x ∧
      e n (exteriorPower.ιMulti (T R) n (b ∘ I)) = B.homologyπ (n : ℤ) a := by
  intro N inc B n I
  obtain ⟨x,a,hx,ha,h⟩ := (isHTBarExteriorComparison_def M v w R frame U e).mp he n I
  refine ⟨x,a,?_,ha,?_⟩
  · apply U.inj ⦋n⦌
    refine hx.trans ?_
    rw [edges, map_prod]
    apply Finset.prod_congr rfl
    intro k _
    change MvPolynomial.X _ = U.embed ⦋n⦌ (U.bar.map _ (u (I k)))
    rw [embed_subinterval, hu, MvPolynomial.rename_X]
    congr 1
    exact Prod.ext (Fin.ext (zero_add k.val).symm) rfl
  · simpa only [Function.comp_def, hb] using h

private theorem adamsWordComparison {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (U : Bar l)
    (e : ∀ n : ℕ, (⋀[T R]^n Ω[T R⁄O]) ≃ₗ[T R]
      (htBarChartLinearComplex M v w U R).homology (n : ℤ))
    (he : IsHTBarExteriorComparison M v w R frame U e)
    (Y : CosimplicialObject (CommAlgCat.{0} (T R)))
    (η : U.bar ⋙ htAlgebraBaseChange O (T R) ⟶ Y)
    (d : HTCups.Reduction f E Y)
    (hq : QuasiIso (htChartAlternatingMap U.bar η))
    (b : R → (C).X 1) (hb : ∀ i, (C).d 0 1 (vertexPower M v R i) = t • b i)
    (hv : ∀ i, d.ρ 0 ((htAdamsTermIso M R 0).hom (vertexPower M v R i)) =
      algebraMap (T R) (Y.obj ⦋0⦌) (htTwistedAlgebra.coord M v w i))
    (hprim : ∀ (i : Fin l) (z : U.bar.obj ⦋1⦌), U.embed ⦋1⦌ z = MvPolynomial.X (0,i) →
      d.ρ 1 ((htAdamsTermIso M R 1).hom (b (frame (MvPolynomial.X i)))) =
        (η.app ⦋1⦌).hom ((1 : T R) ⊗ₜ[O] z))
    (bf : Module.Basis (Fin l) (T R) Ω[T R⁄O])
    (hbf : ∀ i, bf i = KaehlerDifferential.D O (T R)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))))
    (h2 : ∀ x : (⋀[T R]^2 Ω[T R⁄O]), x + x = 0 → x = 0)
    (n : ℕ) (s : T R) (a : (C).X 0)
    (ha : d.ρ 0 ((htAdamsTermIso M R 0).hom a) = algebraMap (T R) (Y.obj ⦋0⦌) s)
    (xs : Fin n → R) :
    let p := HTCups.Reduction.comparison ((adamsComplexFunctor M).obj R) d (adamsComplexFunctor_obj M R)
    ∃ z : (A).cycles (n : ℤ),
      (A).iCycles (n : ℤ) z = (1 : O) ⊗ₜ[Sdisc,f] adamsFrameCupLift M R n a (fun k => b (xs k)) ∧
      homologyMap p.inv (n : ℤ) ((A).homologyπ (n : ℤ) z) =
        homologyMap (htChartAlternatingMap U.bar η) (n : ℤ)
          (htBarExteriorClassMap M v w R U e n (s • exteriorPower.ιMulti (T R) n
            (fun k => KaehlerDifferential.D O (T R) (htTwistedAlgebra.coord M v w (xs k))))) := by
  obtain ⟨β,hβ⟩ := adamsBeta M v w R
  choose u hu using fun i : Fin l => bar_has_X U v.one_lt_absNorm 1 (0,i)
  intro p
  rw [htBarExteriorClassMap_apply]
  exact HTCups.Reduction.cup_classes ((adamsComplexFunctor M).obj R) U.bar η d
    (adamsComplexFunctor_obj M R) t β hβ (adamsRead_d M R 0)
    (adamsComplexExt_divisionFactor_regular M R v 1 2) _ (HTCups.coord_span M v w R (chartTmul M v w R))
    (vertexPower M v R) b hb hv hq bf h2 (fun i => frame (MvPolynomial.X i)) hbf u
    (fun i => hprim i (u i) (hu i)) e (edge_comparison M v w R frame U e he bf hbf u hu)
    n s a ha xs _ (adamsRead_cup M R n a (fun k => b (xs k)))

end

/-- Paper: Complete Theorem III.4.4.1.1, pp. 336–338.
The Witt-vector descent identifies the vertex powers with the twisted chart
coefficients and the divided differences with their differentials. The comparison
preserves products, so the corresponding classes of the lifts of weighted and
pure cup products are transported by the same derived isomorphism. -/
theorem adamsFrameCupLift_transport (hw : w.asIdeal.LiesOver v.asIdeal)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : Bar l) (e : ∀ n : ℕ, (⋀[T R.obj]^n Ω[T R.obj⁄O]) ≃ₗ[T R.obj]
      (htBarChartLinearComplex M v w U R.obj).homology (n : ℤ))
    (he : IsHTBarExteriorComparison M v w R.obj frame U e) :
    let f := toHtFibreRing M v w
    let t := M.divisionFactor v 1
    let C := (adamsComplexExtFunctor M).obj R.obj
    let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let B := htBarChartComplex M v w U R.obj
    ∃ (α : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B) (b : R.obj → C.X 1),
      let h := fun i : ℤ ↦ DerivedCategory.homologyFunctor (ModuleCat.{0} O) i
      let q := fun i : ℤ ↦ DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) i
      let αH := fun i : ℤ ↦ (q i).symm.app A ≪≫ (h i).mapIso α ≪≫ (q i).app B
      (∀ r, C.d 0 1 (vertexPower M v R.obj r) = t • b r) ∧
      (∀ (n : ℕ) (I : Fin n ↪o Fin l) (r : R.obj),
        let xs : Fin n → R.obj := fun k => frame (MvPolynomial.X (I k))
        ∃ z : A.cycles (n : ℤ),
          A.iCycles (n : ℤ) z = (1 : O) ⊗ₜ[Sdisc,f]
            adamsFrameCupLift M R.obj n (vertexPower M v R.obj r) (fun k => b (xs k)) ∧
          (αH (n : ℤ)).hom (A.homologyπ (n : ℤ) z) =
            htBarExteriorClassMap M v w R.obj U e n (htTwistedAlgebra.coord M v w r •
              exteriorPower.ιMulti (T R.obj) n (fun k => KaehlerDifferential.D O (T R.obj)
                (htTwistedAlgebra.coord M v w (xs k))))) ∧
      (∀ (n : ℕ) (I : Fin n ↪o Fin l) (r : R.obj),
        let xs : Fin n → R.obj := fun k => frame (MvPolynomial.X (I k))
        let ys : Fin (n+1) → R.obj := Fin.cons r xs
        ∃ z : A.cycles ((n+1 : ℕ) : ℤ),
          A.iCycles ((n+1 : ℕ) : ℤ) z = (1 : O) ⊗ₜ[Sdisc,f]
            adamsFrameCupLift M R.obj (n+1) (adamsUnitLift M R.obj) (fun k => b (ys k)) ∧
          (αH ((n+1 : ℕ) : ℤ)).hom (A.homologyπ ((n+1 : ℕ) : ℤ) z) =
            htBarExteriorClassMap M v w R.obj U e (n+1)
              (exteriorPower.ιMulti (T R.obj) (n+1) (fun k => KaehlerDifferential.D O (T R.obj)
                (htTwistedAlgebra.coord M v w (ys k))))) := by
  intro f t C A B
  obtain ⟨fr,hfr,het⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
  obtain ⟨bf,hbf⟩ := frameBasis fr het
  have hframe (i : Fin l) : bf i = KaehlerDifferential.D O (T R.obj)
      (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))) := by rw [hbf, hfr]
  have hflat := HTCups.flat_of_frame fr het
  have := htFibreRing_isDomain M v hw
  have h2 := HTCups.no_two_torsion_exterior
    (HTCups.two_ne_zero_fibre M v w hw (uniformizerNonzero M v w hw)) bf
  choose b hb using HTCups.boundary M v R.obj
  obtain ⟨Y,η,d,hq,hv,hedge⟩ := HTCups.chart M v w hw R l frame et U hflat
    (HTCups.coord_span M v w R.obj (chartTmul M v w R.obj)) (fun i => by
      refine ⟨(adamsRead M R.obj 1).hom (b i), ?_⟩
      have h := adamsRead_d M R.obj 0 (vertexPower M v R.obj i)
      erw [Masullo.ADIV.PrimeComparison.diagonalDifferential_apply, Fin.sum_univ_two] at h
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
        ← sub_eq_add_neg] at h
      refine h.symm.trans ?_
      exact (congrArg (fun z : C.X 1 => (adamsRead M R.obj 1).hom z) (hb i)).trans (map_smul _ _ _))
  have hword := adamsWordComparison M v w R.obj frame U e he Y η d hq b hb hv
    (fun i z hz => hedge i _ z (hb _) hz) bf hframe h2
  let p := HTCups.Reduction.comparison ((adamsComplexFunctor M).obj R.obj) d
    (adamsComplexFunctor_obj M R.obj)
  obtain ⟨α,hα⟩ := HTCups.transport_exists (htChartAlternatingMap U.bar η) hq p
  refine ⟨α,b,hb,?_,?_⟩
  · intro n I r xs
    obtain ⟨z,hz,hz'⟩ := hword n _ _ (hv r) xs
    exact ⟨z,hz,hα _ _ _ hz'⟩
  · intro n I r xs ys
    have hu : (htAdamsTermIso M R.obj 0).hom (adamsUnitLift M R.obj) =
        (1 : ((adamsCosimplicialFunctor M).obj R.obj).obj ⦋0⦌) :=
      ConcreteCategory.congr_hom (adamsRead M R.obj 0).inv_hom_id _
    obtain ⟨z,hz,hz'⟩ := hword (n+1) 1 (adamsUnitLift M R.obj)
      (by erw [hu, map_one, map_one]) ys
    rw [one_smul] at hz'
    exact ⟨z,hz,hα _ _ _ hz'⟩

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. Clause c6. Under the degree-one hypothesis,
the Bockstein for the specified generator `t = d_{v,1}` is the ordinary de Rham differential
under the exterior identification of c5. The bar comparison is pinned by the images of
coefficient multiples of the ordered cup products of divided boundaries. The degreewise
comparison with the Bockstein complex sends the class of each lift to its reduction. -/
theorem htBarChart_degreeOne_exterior_bockstein (hw : w.asIdeal.LiesOver v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : Bar l) :
    let f := toHtFibreRing M v w
    let t := M.divisionFactor v 1
    let C := (adamsComplexExtFunctor M).obj R.obj
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
    let D := derivedExtensionScalarsGeneral.{0,0,0} f
    let A := G.obj C
    let W := bockstein t C (adamsComplexExt_divisionFactor_regular M R.obj v 1)
    let B := htBarChartComplex M v w U R.obj
    let L := htBarChartLinearComplex M v w U R.obj
    let J := ModuleCat.restrictScalars (algebraMap O (T R.obj))
    let res := fun n : ℕ ↦ (L.sc (n : ℤ)).mapHomologyIso J
    let Ω := KaehlerDifferential.deRhamComplex O (T R.obj)
    IsIso (D.comparison.app C) ∧
    ∃ (e : ∀ n : ℕ, (⋀[T R.obj]^n Ω[T R.obj⁄O]) ≃ₗ[T R.obj] L.homology (n : ℤ))
      (α : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B)
      (ρ : ∀ i : ℤ, (G.obj W).X i ≅ A.homology i),
      let h := fun i : ℤ ↦ DerivedCategory.homologyFunctor (ModuleCat.{0} O) i
      let q := fun i : ℤ ↦ DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) i
      let αH := fun i : ℤ ↦ (q i).symm.app A ≪≫ (h i).mapIso α ≪≫ (q i).app B
      let eO := fun (n : ℕ) (ω : (⋀[T R.obj]^n Ω[T R.obj⁄O])) ↦
        ((res n).inv ≫ eqToHom (congrArg (fun K ↦ K.homology (n : ℤ))
          (htBarChartLinearComplex_restrictScalars M v w U R.obj))) (e n ω)
      IsHTBarExteriorComparison M v w R.obj frame U e ∧
      (∀ (n : ℕ) (I : Fin n ↪o Fin l) (r : R.obj),
        ∃ (b : Fin n → C.X 1) (z : A.cycles (n : ℤ)),
          (∀ k : Fin n, C.d 0 1 (vertexPower M v R.obj (frame (MvPolynomial.X (I k)))) =
            t • b k) ∧
          A.iCycles (n : ℤ) z = (1 : O) ⊗ₜ[Sdisc,f]
            adamsFrameCupLift M R.obj n (vertexPower M v R.obj r) b ∧
          (αH (n : ℤ)).hom (A.homologyπ (n : ℤ) z) =
            eO n (htTwistedAlgebra.coord M v w r •
              exteriorPower.ιMulti (T R.obj) n (fun k ↦ KaehlerDifferential.D O (T R.obj)
                (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k))))))) ∧
      (∀ (i : ℤ) (x : decalageCycles t C i),
        ∃ z : A.cycles i, A.iCycles i z = (1 : O) ⊗ₜ[Sdisc,f] x.val ∧
          (ρ i).hom ((1 : O) ⊗ₜ[Sdisc,f]
            (Submodule.Quotient.mk (p := bocksteinRel t C i) x)) = A.homologyπ i z) ∧
      ∀ (n : ℕ) (ω : Ω.X n),
        let i := (n : ℤ)
        let j := ((n + 1 : ℕ) : ℤ)
        eO (n + 1) (Ω.d n (n + 1) ω) =
          (αH j).hom ((ρ j).hom
            ((G.obj W).d i j ((ρ i).inv ((αH i).inv (eO n ω))))) := by
  intro f t C G D A W B L J res Ω
  have hreg : ∀ i, IsSMulRegular (C.X i) t := adamsComplexExt_divisionFactor_regular M R.obj v 1
  obtain ⟨⟨e, he, _⟩, _⟩ := htBarChart_degreeOne_exterior M v w hw hram hdeg R l frame et U
  obtain ⟨α, b, hb, hweighted, hpure⟩ := adamsFrameCupLift_transport M v w hw R l frame et U e he
  obtain ⟨ρ, hρ⟩ := htBocksteinReduction M v w C hreg
  refine ⟨htDerivedComparison M v w C hreg, e, α, ρ, ?_⟩
  intro h q αH eO
  refine ⟨he, ?_, hρ, ?_⟩
  · intro n I r
    let xs : Fin n → R.obj := fun k => frame (MvPolynomial.X (I k))
    obtain ⟨z, hz, hzh⟩ := hweighted n I r
    refine ⟨fun k => b (xs k), z, fun k => hb (xs k), hz, ?_⟩
    exact hzh.trans (htBarExteriorClassMap_apply M v w R.obj U e n _)
  · intro n ω
    let i : ℤ := n
    let j : ℤ := ((n+1 : ℕ) : ℤ)
    let F₀ := htBarExteriorClassMap M v w R.obj U e n
    let F₁ := htBarExteriorClassMap M v w R.obj U e (n+1)
    let lhs : Ω.X n ⟶ B.homology j := Ω.d n (n+1) ≫ F₁
    let rhs : Ω.X n ⟶ B.homology j := F₀ ≫ (αH i).inv ≫ (ρ i).inv ≫
      (G.obj W).d i j ≫ (ρ j).hom ≫ (αH j).hom
    obtain ⟨fr, hfr, het⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
    obtain ⟨bf, hbf⟩ := frameBasis fr het
    have hframe (k : Fin l) : bf k = KaehlerDifferential.D O (T R.obj)
        (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X k))) := by rw [hbf, hfr]
    have hcl (x : R.obj) : C.d 1 2 (b x) = 0 := by
      apply hreg 2
      change t • C.d 1 2 (b x) = t • (0 : C.X 2)
      rw [smul_zero, ← map_smul, ← hb, ← ModuleCat.comp_apply, C.d_comp_d]
      rfl
    have hsymbols (I : Fin n ↪o Fin l) (r : R.obj) :
        lhs.hom (htTwistedAlgebra.coord M v w r • exteriorPower.ιMulti (T R.obj) n
          (fun k => KaehlerDifferential.D O (T R.obj)
            (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k)))))) =
        rhs.hom (htTwistedAlgebra.coord M v w r • exteriorPower.ιMulti (T R.obj) n
          (fun k => KaehlerDifferential.D O (T R.obj)
            (htTwistedAlgebra.coord M v w (frame (MvPolynomial.X (I k)))))) := by
      let xs : Fin n → R.obj := fun k => frame (MvPolynomial.X (I k))
      let η : Ω.X n := htTwistedAlgebra.coord M v w r • exteriorPower.ιMulti (T R.obj) n
        (fun k => KaehlerDifferential.D O (T R.obj) (htTwistedAlgebra.coord M v w (xs k)))
      let ys : Fin (n+1) → R.obj := Fin.cons r xs
      let θ : Ω.X (n+1) := exteriorPower.ιMulti (T R.obj) (n+1)
        (fun k => KaehlerDifferential.D O (T R.obj) (htTwistedAlgebra.coord M v w (ys k)))
      obtain ⟨z, hz, hzh⟩ := hweighted n I r
      obtain ⟨z', hz', hz'h⟩ := hpure n I r
      have hd := adamsFrameCupLift_divided_d M R.obj n (vertexPower M v R.obj r)
        (fun k => b (xs k)) (fun k => hcl (xs k)) t (b r) (hb r)
      let bs : Fin (n+1) → C.X 1 := Fin.cons (b r) (fun k => b (xs k))
      have hy (k : Fin (n+1)) : bs k = b (ys k) := by
        cases k using Fin.cases <;> rfl
      change _ = t • adamsFrameCupLift M R.obj (n+1) (adamsUnitLift M R.obj) bs at hd
      rw [show bs = fun k => b (ys k) from funext hy] at hd
      have hd' : C.d i (i+1) (adamsFrameCupLift M R.obj n (vertexPower M v R.obj r) (fun k => b (xs k))) =
          t • adamsFrameCupLift M R.obj (n+1) (adamsUnitLift M R.obj) (fun k => b (ys k)) := by
        exact hd
      have hstep := specializedBockstein_class_d f t C hreg ρ hρ i _ _ hd' z z' hz hz'
      have hΩ : Ω.d n (n+1) η = θ := by
        simpa only [η, θ, ys, Fin.cons_zero, Fin.cons_succ] using
          KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := O) (B := T R.obj) n
            (fun k => htTwistedAlgebra.coord M v w (ys k))
      have hα : (αH i).inv (F₀ η) = A.homologyπ i z :=
        (congrArg (fun x => (αH i).inv x) hzh.symm).trans
          (ConcreteCategory.congr_hom (αH i).hom_inv_id (A.homologyπ i z))
      have hρ' : (ρ j).hom ((G.obj W).d i j ((ρ i).inv (A.homologyπ i z))) =
          A.homologyπ j z' :=
        (congrArg (fun x => (ρ j).hom x) hstep).trans
          (ConcreteCategory.congr_hom (ρ j).inv_hom_id (A.homologyπ j z'))
      change lhs η = rhs η
      calc
        lhs η = F₁ θ := congrArg F₁ hΩ
        _ = (αH j).hom (A.homologyπ j z') := hz'h.symm
        _ = rhs η := by
          change (αH j).hom (A.homologyπ j z') =
            (αH j).hom ((ρ j).hom ((G.obj W).d i j ((ρ i).inv ((αH i).inv (F₀ η)))))
          rw [hα, hρ']
    have heq := weightedFrame_ext M v w R.obj bf
      (fun k => frame (MvPolynomial.X k)) hframe lhs.hom rhs.hom hsymbols
    have hh := LinearMap.congr_fun heq ω
    change F₁ (Ω.d n (n+1) ω) =
      (αH j).hom ((ρ j).hom ((G.obj W).d i j ((ρ i).inv ((αH i).inv (F₀ ω))))) at hh
    exact hh

section

private theorem w355_11_frameBasis {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {l : ℕ} (fr : MvPolynomial (Fin l) A →ₐ[A] R) (et : fr.toRingHom.Etale) :
    ∃ b : Module.Basis (Fin l) R Ω[R⁄A],
      ∀ i, b i = KaehlerDifferential.D A R (fr (MvPolynomial.X i)) := by
  exact frameBasis fr et


private theorem w355_11_topWedge {A R : Type} [CommRing A] [CommRing R] [Nontrivial R]
    [Algebra A R] (fr : MvPolynomial (Fin 2) A →ₐ[A] R) (et : fr.toRingHom.Etale) :
    exteriorPower.ιMulti R 2 (fun i => KaehlerDifferential.D A R (fr (MvPolynomial.X i))) ≠ 0 := by
  obtain ⟨b, hb⟩ := w355_11_frameBasis fr et
  let I : Fin 2 ↪o Fin 2 := RelEmbedding.refl _
  have h := (b.exteriorPower 2).ne_zero (Set.powersetCard.ofFinEmbEquiv I)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply] at h
  simpa only [Function.comp_def, hb, I, RelEmbedding.refl_apply] using h

private theorem w355_11_deRham_nonzero {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (x : Fin 2 → R)
    (hx : exteriorPower.ιMulti R 2 (fun i => KaehlerDifferential.D A R (x i)) ≠ 0) :
    ((KaehlerDifferential.deRhamComplex A R).extend ComplexShape.embeddingUpNat).d 1 2 ≠ 0 := by
  let K := KaehlerDifferential.deRhamComplex A R
  have hK : K.d 1 2 ≠ 0 := by
    intro h
    have hh := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := A) (B := R) 1 x
    change (K.d 1 2).hom _ = _ at hh
    rw [h] at hh
    exact hx (hh.symm.trans (by rw [ModuleCat.hom_zero]; rfl))
  intro h
  apply hK
  have hd := K.extend_d_eq ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 1)
    (ComplexShape.embeddingUpNat_f 2)
  have hz : (K.extend ComplexShape.embeddingUpNat).d ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 0 := h
  rw [hz] at hd
  apply (cancel_epi (K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 1)).hom).mp
  apply (cancel_mono (K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 2)).inv).mp
  rw [comp_zero, zero_comp, Category.assoc]
  exact hd.symm

end

/-- Joint witness on the polynomial plane over the rational ground at 3. The linear
bar coordinates have a nonzero cup product in degree two, and the Bockstein from
degree one to degree two is nonzero. -/
theorem htBarChart_degreeOne_exterior_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (R : (smoothBAlgebras ℚ).FullSubcategory)
      (frame : MvPolynomial (Fin 2) (𝓞 ℚ) →ₐ[𝓞 ℚ] R.obj),
      let O₃ := htFibreRing M v v
      let R₃ := htTwistedAlgebra M v v R.obj
      let t := M.divisionFactor v 1
      let f := toHtFibreRing M v v
      let C := (adamsComplexExtFunctor M).obj R.obj
      let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
      v.asIdeal.LiesOver v.asIdeal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.absNorm = residueChar v ∧ residueChar v = 3 ∧
      t = ∑ k ∈ Finset.range 3, (1 - PowerSeries.X) ^ k ∧
      Function.Bijective frame ∧ frame.toRingHom.Etale ∧
      ∃ (U : HodgeTateBar O₃ (htFibreUniformizer M v v) v.asIdeal.absNorm 2)
        (e : ∀ n : ℕ, (⋀[R₃]^n Ω[R₃⁄O₃]) ≃ₗ[R₃]
          (htBarChartLinearComplex M v v U R.obj).homology (n : ℤ)),
        IsHTBarExteriorComparison M v v R.obj frame U e ∧
        e 2 (exteriorPower.ιMulti R₃ 2 (fun i ↦ KaehlerDifferential.D O₃ R₃
          (htTwistedAlgebra.coord M v v (frame (MvPolynomial.X i))))) ≠ 0 ∧
        (G.obj (bockstein t C (adamsComplexExt_divisionFactor_regular M R.obj v 1))).d
          1 2 ≠ 0 := by
  classical
  obtain ⟨g, c, v, s, M, ϖ, hϖ, _, hp, hQ, hram, _, ht, _⟩ :=
    multiplicativeGroup_divisionSeries_witness 3 Nat.prime_three
  have hw : v.asIdeal.LiesOver v.asIdeal := s.liesOver
  let P := MvPolynomial (Fin 2) (𝓞 ℚ)
  let R : (smoothBAlgebras ℚ).FullSubcategory :=
    ⟨CommAlgCat.of (𝓞 ℚ) P, (⟨inferInstance, inferInstance⟩ : Algebra.Smooth (𝓞 ℚ) P)⟩
  let frame : P →ₐ[𝓞 ℚ] R.obj := AlgHom.id _ _
  have hframe : Function.Bijective frame := Function.bijective_id
  have et : frame.toRingHom.Etale := RingHom.Etale.of_bijective hframe
  have hdeg := hQ.trans hp.symm
  obtain ⟨U⟩ := exists_hodgeTateBar M v hw 2
  obtain ⟨⟨e, he, _⟩, _⟩ := htBarChart_degreeOne_exterior M v v hw hram hdeg R 2 frame et U
  have : IsDomain (htFibreRing M v v) := htFibreRing_isDomain M v hw
  have : Nontrivial (twistedHtFibreRing M v v) :=
    (twistedHtFibreRingEquiv M v v).symm.injective.nontrivial
  have : Nontrivial (htTwistedAlgebra M v v P) :=
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) (𝓞 ℚ)
      (twistedHtFibreRing M v v)).symm.injective.nontrivial
  obtain ⟨fr, hfr, hEt⟩ := htTwistedAlgebra_frame_etale M v v hw R 2 frame et
  have hx : exteriorPower.ιMulti (htTwistedAlgebra M v v R.obj) 2
      (fun i => KaehlerDifferential.D (htFibreRing M v v) (htTwistedAlgebra M v v R.obj)
        (htTwistedAlgebra.coord M v v (frame (MvPolynomial.X i)))) ≠ 0 := by
    simpa only [hfr] using w355_11_topWedge fr hEt
  obtain ⟨β⟩ := adamsComplex_integralHodgeTate_degreeOne_bockstein M v v hw s ϖ hϖ
    hram hdeg R 2 frame et
  rw [adamsBocksteinFunctor_obj] at β
  refine ⟨g, c, M, v, R, frame, hw, hram, hdeg, hp, ht, hframe, et, U, e, he, ?_, ?_⟩
  · intro hz
    exact hx ((e 2).injective (hz.trans (map_zero (e 2)).symm))
  · intro hd
    have hn := w355_11_deRham_nonzero (A := htFibreRing M v v)
      (fun i => htTwistedAlgebra.coord M v v (frame (MvPolynomial.X i))) hx
    apply hn
    apply (cancel_epi (β.hom.f 1)).mp
    have hc := β.hom.comm 1 2
    exact hc.trans ((congrArg (fun d => d ≫ β.hom.f 2) hd).trans
      (zero_comp.trans comp_zero.symm))

end Masullo.ADIII
