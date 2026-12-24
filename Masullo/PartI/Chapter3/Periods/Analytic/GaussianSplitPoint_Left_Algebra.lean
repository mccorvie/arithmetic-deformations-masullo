module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Tests
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Left_Algebra_Imports

/-!
# Split Kummer points and canonical lifts on the Gaussian algebra at p = 3

Paper: Complete Theorem I.3.5.3.2, p. 104; BS Theorem 17.2, p. 117.
Constructs compatible 3-power Kummer root systems over algebraically closed `c.C`
for both split points `z ↦ ±i` of `A = ℤ[1/2][i]`, the resulting continuous homomorphisms
`kummerPointPlus, kummerPointMinus : Completed c (coeff c Gaussian.frame) (periodUnits c Gaussian.frame s) →+* 𝒪[c.C]`,
their Witt lifts `wittPointPlus, wittPointMinus`, canonical Teichmüller square roots `IPlus, IMinus`
of `-1` in `Ainf c` and `Localization.Away (periodMu c)`, and Hensel lifts `qTestLift` on every
pointed q-PD test.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.GaussianSplit

open CategoryTheory Opposite Polynomial Ideal
open TauCeti TauCeti.Perfectoid TauCeti.Huber TauCeti.QCrys
open Masullo.Foundations.PrismaticSite
open EtaleKummerTower EnlargedKummer ProEtale IntegralQPeriod
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

local instance (priority := high) splitGaussInt : Algebra ℤ GaussA := Ring.toIntAlgebra _

section BasicArithmetic

private theorem z_sq_add_one : gaussZ ^ 2 + 1 = 0 := by
  have e := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial B₂))
  rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e

theorem z_mul_z : gaussZ * gaussZ = -1 := by
  rw [← pow_two]
  exact eq_neg_of_add_eq_zero_left z_sq_add_one

/-- At `p = 3`, `2` is a unit in `𝒪[c.C]`. -/
theorem two_isUnit_O {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (hp : p.val = 3) :
    IsUnit (2 : 𝒪[c.C]) := by
  by_contra h2
  have h3 : ¬IsUnit (3 : 𝒪[c.C]) := by
    simpa only [hp, Nat.cast_ofNat] using c.nonunit.out
  have hm2 : (2 : 𝒪[c.C]) ∈ IsLocalRing.maximalIdeal 𝒪[c.C] :=
    (IsLocalRing.mem_maximalIdeal _).mpr h2
  have hm3 : (3 : 𝒪[c.C]) ∈ IsLocalRing.maximalIdeal 𝒪[c.C] :=
    (IsLocalRing.mem_maximalIdeal _).mpr h3
  have hm1 : (1 : 𝒪[c.C]) ∈ IsLocalRing.maximalIdeal 𝒪[c.C] := by
    have : (3 : 𝒪[c.C]) - 2 = 1 := by norm_num
    rw [← this]
    exact sub_mem hm3 hm2
  exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top
    ((Ideal.eq_top_iff_one _).mpr hm1)

private theorem two_isUnit_wittZMod : IsUnit (2 : WittVector 3 (ZMod 3)) := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (2 : WittVector 3 (ZMod 3)) ≠ 0
  rw [map_ofNat]
  exact h20

private theorem teichmuller_neg_one_zmod :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    WittVector.teichmuller 3 (-1 : ZMod 3) = -1 := by
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsq : WittVector.teichmuller 3 (-1 : ZMod 3) *
      WittVector.teichmuller 3 (-1 : ZMod 3) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have hfac : (WittVector.teichmuller 3 (-1 : ZMod 3) - 1) *
      (WittVector.teichmuller 3 (-1 : ZMod 3) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exfalso
    have h0 := congrArg (fun w : WittVector 3 (ZMod 3) => w.coeff 0) (sub_eq_zero.mp h)
    rw [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
    exact hne h0
  · exact eq_neg_of_add_eq_zero_left h

/-- In any Witt ring `W_q(S)` over a characteristic-3 ring `S` (`q = 3`), `2` is a unit. -/
theorem two_isUnit_witt {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {S : Type*} [CommRing S] [CharP S q] :
    IsUnit (2 : WittVector q S) := by
  subst hq
  have h := two_isUnit_wittZMod.map (WittVector.map (ZMod.castHom (dvd_refl 3) S))
  rwa [map_ofNat] at h

/-- In any Witt ring `W_q(S)` over a characteristic-3 ring `S` (`q = 3`), `[−1] = −1`. -/
theorem teichmuller_neg_one {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {S : Type*} [CommRing S] [CharP S q] :
    WittVector.teichmuller q (-1 : S) = -1 := by
  subst hq
  let φ : WittVector 3 (ZMod 3) →+* WittVector 3 S :=
    WittVector.map (ZMod.castHom (dvd_refl 3) S)
  have h := congrArg φ teichmuller_neg_one_zmod
  have hl : φ (WittVector.teichmuller 3 (-1 : ZMod 3)) = WittVector.teichmuller 3 (-1 : S) := by
    dsimp only [φ]
    rw [WittVector.map_teichmuller]
    congr 1
    rw [map_neg, map_one]
  have hr : φ (-1 : WittVector 3 (ZMod 3)) = (-1 : WittVector 3 S) := by
    rw [map_neg, map_one]
  exact hl.symm.trans (h.trans hr)

/-- `2` is a unit in `Ainf c` at `p = 3`. -/
theorem two_isUnit_Ainf {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (hp : p.val = 3) :
    IsUnit (2 : Ainf c) := by
  have : CharP (PreTilt 𝒪[c.C] p.val) p.val := inferInstance
  exact two_isUnit_witt hp

/-- Existence of a square root of `-1` in `𝒪[c.C]`. -/
theorem exists_sqrt_neg_one_O {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    ∃ iO : 𝒪[c.C], iO ^ 2 = -1 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial c.C).degree ≠ 0 := by
    have h1 : (Polynomial.X ^ 2 + 1 : Polynomial c.C).degree = ((2 : ℕ) : WithBot ℕ) := by
      simpa only [map_one] using degree_X_pow_add_C (n := 2) (by decide) (1 : c.C)
    rw [h1]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial c.C) hdeg
  rw [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  have hsq : r ^ 2 = -1 := eq_neg_of_add_eq_zero_left hr
  have hmem : r ∈ 𝒪[c.C] := by
    rw [Valuation.mem_integer_iff]
    by_contra hlt
    push Not at hlt
    have hmul : (1 : NNReal) < Valued.v (r ^ 2) := by
      rw [map_pow, pow_two]
      exact lt_trans hlt (lt_mul_of_one_lt_left (zero_lt_one.trans hlt) hlt)
    rw [hsq, Valuation.map_neg, map_one] at hmul
    exact lt_irrefl _ hmul
  exact ⟨⟨r, hmem⟩, Subtype.ext hsq⟩

/-- Chosen square root of `-1` in `𝒪[c.C]`. -/
def iPlusO {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : 𝒪[c.C] :=
  (exists_sqrt_neg_one_O c).choose

/-- Opposite square root of `-1` in `𝒪[c.C]`. -/
def iMinusO {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : 𝒪[c.C] :=
  -iPlusO c

theorem iPlusO_sq {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : iPlusO c ^ 2 = -1 :=
  (exists_sqrt_neg_one_O c).choose_spec

theorem iMinusO_sq {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : iMinusO c ^ 2 = -1 := by
  rw [iMinusO, neg_sq]
  exact iPlusO_sq c

theorem iPlusO_ne_iMinusO {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (hp : p.val = 3) :
    iPlusO c ≠ iMinusO c := by
  intro h
  have h2i : (2 : 𝒪[c.C]) * iPlusO c = 0 := by
    rw [iMinusO] at h
    linear_combination h
  have hi_unit : IsUnit (iPlusO c) :=
    isUnit_iff_exists_inv.mpr ⟨-iPlusO c, by rw [mul_neg, ← pow_two, iPlusO_sq, neg_neg]⟩
  exact ((two_isUnit_O c hp).mul hi_unit).ne_zero h2i

end BasicArithmetic

section SplitPoints

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) Gaussian.algebra)
local notation "A₀" => Stage(q, c, Gaussian.frame.d, Gaussian.frame.torus, 0)
local notation "FibreR" => GenericRing q Model

/-- Evaluation homomorphism `A = ℤ[1/2][i] →+* 𝒪[c.C]` sending `z ↦ σ`. -/
def gaussianPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : GaussA →+* O :=
  let h2 : IsUnit ((algebraMap ℤ O) (((2 : ℕ+) : ℕ) : ℤ)) := by
    change IsUnit ((algebraMap ℤ O) 2)
    rw [map_ofNat]
    exact two_isUnit_O c hp
  let b : B₂ →+* O := IsLocalization.Away.lift (S := B₂) _ h2
  AdjoinRoot.lift b σ (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hσ, neg_add_cancel])

theorem gaussianPoint_z (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    gaussianPoint c hp σ hσ gaussZ = σ := by
  unfold gaussianPoint
  exact AdjoinRoot.lift_root _

private theorem stageZeroPoint_comm (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℤ) :
    RingHom.id O (algebraMap ℤ O n) = gaussianPoint c hp σ hσ (algebraMap ℤ GaussA n) :=
  DFunLike.congr_fun (RingHom.ext_int ((RingHom.id O).comp (algebraMap ℤ O))
    ((gaussianPoint c hp σ hσ).comp (algebraMap ℤ GaussA))) n

/-- Stage-zero point `Stage(q, c, 0, torus, 0) →+* 𝒪[c.C]` sending scalars by `id` and `z ↦ σ`. -/
def stageZeroPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : A₀ →+* O :=
  ((EtaleKummerTower.zeroSquare c Gaussian.frame.d Gaussian.frame.torus).lift
    (RingHom.id O) (gaussianPoint c hp σ hσ) (stageZeroPoint_comm c hp σ hσ)).choose

theorem stageZeroPoint_coeff (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (a : O) :
    stageZeroPoint c hp σ hσ (EnlargedKummer.coeff c Gaussian.frame a) = a := by
  have h := ((EtaleKummerTower.zeroSquare c Gaussian.frame.d Gaussian.frame.torus).lift
    (RingHom.id O) (gaussianPoint c hp σ hσ) (stageZeroPoint_comm c hp σ hσ)).choose_spec.1 a
  have hc : EnlargedKummer.coeff c Gaussian.frame a =
      EtaleKummerTower.toric q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
        Gaussian.frame.torus (algebraMap O _ a) := by
    rw [← EnlargedKummer.evaluate_coeff q 0 (EnlargedKummer.coeff c Gaussian.frame)
      (EnlargedKummer.frameUnits c Gaussian.frame) a, EnlargedKummer.frame_evaluate]
  rw [hc]
  exact h

theorem stageZeroPoint_functions (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : GaussA) :
    stageZeroPoint c hp σ hσ
      (EtaleKummerTower.functions q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
        Gaussian.frame.torus x) = gaussianPoint c hp σ hσ x :=
  ((EtaleKummerTower.zeroSquare c Gaussian.frame.d Gaussian.frame.torus).lift
    (RingHom.id O) (gaussianPoint c hp σ hσ) (stageZeroPoint_comm c hp σ hσ)).choose_spec.2 x

/-- Completed model point `Model →+* 𝒪[c.C]` induced by `stageZeroPoint`. -/
def modelPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : Model →+* O :=
  (stageZeroPoint c hp σ hσ).comp (EnlargedKummer.formalEquiv c Gaussian.frame).symm.toRingHom

theorem stageZeroPoint_eq (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : A₀) :
    stageZeroPoint c hp σ hσ x = modelPoint c hp σ hσ (EnlargedKummer.formalEquiv c Gaussian.frame x) := by
  change stageZeroPoint c hp σ hσ x =
    stageZeroPoint c hp σ hσ ((EnlargedKummer.formalEquiv c Gaussian.frame).symm
      (EnlargedKummer.formalEquiv c Gaussian.frame x))
  rw [RingEquiv.symm_apply_apply]

/-- Structural scalar homomorphism `𝒪[c.C] →+* Model`. -/
@[expose] def modelCoeff : O →+* Model :=
  algebraMap (QBase.period c).V Model

theorem formalEquiv_coeff_eq (a : O) :
    EnlargedKummer.formalEquiv c Gaussian.frame (EnlargedKummer.coeff c Gaussian.frame a) =
      modelCoeff c a := by
  rw [EnlargedKummer.formalEquiv_eq, ← EnlargedKummer.evaluate_coeff q 0
    (EnlargedKummer.coeff c Gaussian.frame) (EnlargedKummer.frameUnits c Gaussian.frame) a,
    EnlargedKummer.frame_evaluate]
  exact EtaleKummerTower.groundEquiv_coeff c Gaussian.frame.d Gaussian.frame.torus a

theorem modelPoint_coeff (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (a : O) :
    modelPoint c hp σ hσ (modelCoeff c a) = a := by
  rw [← formalEquiv_coeff_eq c a, ← stageZeroPoint_eq, stageZeroPoint_coeff]

theorem modelPoint_input (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : GaussA) :
    modelPoint c hp σ hσ (integralInput (.period c) Gaussian.algebra x) =
      gaussianPoint c hp σ hσ x := by
  rw [← EnlargedKummer.formalEquiv_functions c Gaussian.frame x, ← stageZeroPoint_eq,
    stageZeroPoint_functions]

/-- The orthogonal idempotent in `Model` supported at `σ`. -/
def modelIdempotent (hp : p.val = 3) (σ : O) : Model :=
  let u2 := (two_isUnit_O c hp).unit
  modelCoeff c (↑u2⁻¹ : O) *
    (1 - modelCoeff c σ * integralInput (.period c) Gaussian.algebra gaussZ)

theorem modelPoint_idempotent_self (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    modelPoint c hp σ hσ (modelIdempotent c hp σ) = 1 := by
  unfold modelIdempotent
  rw [map_mul, map_sub, map_one, map_mul, modelPoint_coeff, modelPoint_coeff,
    modelPoint_input, gaussianPoint_z, ← pow_two, hσ, sub_neg_eq_add]
  have h11 : (1 : O) + 1 = 2 := by norm_num
  rw [h11]
  exact Units.inv_mul (two_isUnit_O c hp).unit

theorem modelPoint_idempotent_other (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    modelPoint c hp (-σ) (by rw [neg_sq]; exact hσ) (modelIdempotent c hp σ) = 0 := by
  unfold modelIdempotent
  rw [map_mul, map_sub, map_one, map_mul, modelPoint_coeff, modelPoint_coeff,
    modelPoint_input, gaussianPoint_z, mul_neg, ← pow_two, hσ, neg_neg, sub_self, mul_zero]

private theorem model_idempotent_decomp (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (y : Model) :
    y = modelCoeff c (modelPoint c hp σ hσ y) * modelIdempotent c hp σ +
      modelCoeff c (modelPoint c hp (-σ) (by rw [neg_sq]; exact hσ) y) *
        modelIdempotent c hp (-σ) := by
  have : IsAdicComplete (Ideal.span {(q : Model)}) Model :=
    Masullo.Foundations.PrismaticSite.affineModel_complete c Gaussian.algebra
  let e1 := modelIdempotent c hp σ
  let e2 := modelIdempotent c hp (-σ)
  let r1 := (modelCoeff c).comp (modelPoint c hp σ hσ)
  let r2 := (modelCoeff c).comp (modelPoint c hp (-σ) (by rw [neg_sq]; exact hσ))
  let ι : GaussA →+* Model := integralInput (.period c) Gaussian.algebra
  have hz : ι gaussZ ^ 2 = -1 := by
    rw [pow_two, ← map_mul, z_mul_z, map_neg, map_one]
  have h2inv : modelCoeff c (↑(two_isUnit_O c hp).unit⁻¹ : O) * 2 = 1 := by
    rw [← map_ofNat (modelCoeff c), ← map_mul (modelCoeff c), (two_isUnit_O c hp).val_inv_mul,
      map_one]
  have he12 : e1 * e2 = 0 := by
    dsimp only [e1, e2, modelIdempotent]
    have hdiff : (1 - modelCoeff c σ * ι gaussZ) * (1 - modelCoeff c (-σ) * ι gaussZ) = 0 := by
      have hs : modelCoeff c σ ^ 2 = -1 := by
        rw [← map_pow (modelCoeff c), hσ, map_neg, map_one]
      rw [map_neg (modelCoeff c)]
      linear_combination -(modelCoeff c σ ^ 2) * hz + hs
    calc modelCoeff c (↑(two_isUnit_O c hp).unit⁻¹ : O) * (1 - modelCoeff c σ * ι gaussZ) *
          (modelCoeff c (↑(two_isUnit_O c hp).unit⁻¹ : O) * (1 - modelCoeff c (-σ) * ι gaussZ))
        = (modelCoeff c (↑(two_isUnit_O c hp).unit⁻¹ : O)) ^ 2 *
          ((1 - modelCoeff c σ * ι gaussZ) * (1 - modelCoeff c (-σ) * ι gaussZ)) := by ring
      _ = 0 := by rw [hdiff, mul_zero]
  have hsum : e1 + e2 = 1 := by
    dsimp only [e1, e2, modelIdempotent]
    rw [map_neg (modelCoeff c)]
    linear_combination h2inv
  have he1sq : e1 * e1 = e1 := by linear_combination e1 * hsum - he12
  have he2sq : e2 * e2 = e2 := by linear_combination e2 * hsum - he12
  let f : Model →+* Model :=
    { toFun := fun x => r1 x * e1 + r2 x * e2
      map_one' := by rw [map_one, map_one, one_mul, one_mul, hsum]
      map_zero' := by rw [map_zero, map_zero, zero_mul, zero_mul, add_zero]
      map_add' := fun x y => by rw [map_add, map_add]; ring
      map_mul' := fun x y => by
        rw [map_mul, map_mul]
        calc r1 x * r1 y * e1 + r2 x * r2 y * e2
            = (r1 x * r1 y) * (e1 * e1) + (r1 x * r2 y + r2 x * r1 y) * (e1 * e2) +
                (r2 x * r2 y) * (e2 * e2) := by rw [he1sq, he2sq, he12, mul_zero, add_zero]
          _ = (r1 x * e1 + r2 x * e2) * (r1 y * e1 + r2 y * e2) := by ring }
  have hf : ∀ x : Model, f x = modelCoeff c (modelPoint c hp σ hσ x) * e1 +
      modelCoeff c (modelPoint c hp (-σ) (by rw [neg_sq]; exact hσ) x) * e2 := fun _ => rfl
  suffices h : (EnlargedKummer.formalEquiv c Gaussian.frame).toRingHom =
      f.comp (EnlargedKummer.formalEquiv c Gaussian.frame).toRingHom by
    have hy := DFunLike.congr_fun h ((EnlargedKummer.formalEquiv c Gaussian.frame).symm y)
    have h1 : y = f y := by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] using hy
    exact h1.trans (hf y)
  apply (EtaleKummerTower.zeroSquare c Gaussian.frame.d Gaussian.frame.torus).ext
  · intro a
    change EnlargedKummer.formalEquiv c Gaussian.frame
        (EtaleKummerTower.toric q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
          Gaussian.frame.torus (algebraMap O _ a)) =
      f (EnlargedKummer.formalEquiv c Gaussian.frame
        (EtaleKummerTower.toric q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
          Gaussian.frame.torus (algebraMap O _ a)))
    have hc : EtaleKummerTower.toric q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
        Gaussian.frame.torus (algebraMap O _ a) = EnlargedKummer.coeff c Gaussian.frame a := by
      rw [← EnlargedKummer.evaluate_coeff q 0 (EnlargedKummer.coeff c Gaussian.frame)
        (EnlargedKummer.frameUnits c Gaussian.frame) a, EnlargedKummer.frame_evaluate]
    rw [hc, formalEquiv_coeff_eq, hf, modelPoint_coeff, modelPoint_coeff]
    linear_combination -modelCoeff c a * hsum
  · intro b
    change EnlargedKummer.formalEquiv c Gaussian.frame
        (EtaleKummerTower.functions q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
          Gaussian.frame.torus b) =
      f (EnlargedKummer.formalEquiv c Gaussian.frame
        (EtaleKummerTower.functions q (EtaleKummerTower.stageMap c Gaussian.frame.d 0)
          Gaussian.frame.torus b))
    rw [EnlargedKummer.formalEquiv_functions]
    suffices hEq : ι = f.comp ι from DFunLike.congr_fun hEq b
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
      exact RingHom.ext_int _ _
    · rw [RingHom.comp_apply, hf]
      have hm1 : modelPoint c hp σ hσ (ι gaussZ) = σ :=
        (modelPoint_input c hp σ hσ gaussZ).trans (gaussianPoint_z c hp σ hσ)
      have hm2 : modelPoint c hp (-σ) (by rw [neg_sq]; exact hσ) (ι gaussZ) = -σ :=
        (modelPoint_input c hp (-σ) (by rw [neg_sq]; exact hσ) gaussZ).trans
          (gaussianPoint_z c hp (-σ) (by rw [neg_sq]; exact hσ))
      rw [hm1, hm2]
      dsimp only [e1, e2, modelIdempotent]
      have hs : modelCoeff c σ ^ 2 = -1 := by
        rw [← map_pow (modelCoeff c), hσ, map_neg, map_one]
      rw [map_neg (modelCoeff c)]
      linear_combination -ι gaussZ * h2inv +
        2 * modelCoeff c (↑(two_isUnit_O c hp).unit⁻¹ : O) * ι gaussZ * hs

/-- Splitting `Model ≃+* 𝒪[c.C] × 𝒪[c.C]` via the two square roots `σ` and `-σ`. -/
def modelSplitEquiv (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : Model ≃+* O × O :=
  let hneg : (-σ) ^ 2 = -1 := by rw [neg_sq]; exact hσ
  RingEquiv.ofBijective ((modelPoint c hp σ hσ).prod (modelPoint c hp (-σ) hneg))
    ⟨fun x y hxy => by
      have h1 : modelPoint c hp σ hσ x = modelPoint c hp σ hσ y := congrArg Prod.fst hxy
      have h2 : modelPoint c hp (-σ) hneg x = modelPoint c hp (-σ) hneg y := congrArg Prod.snd hxy
      rw [model_idempotent_decomp c hp σ hσ x, model_idempotent_decomp c hp σ hσ y, h1, h2],
     fun ⟨a, b⟩ => ⟨modelCoeff c a * modelIdempotent c hp σ +
        modelCoeff c b * modelIdempotent c hp (-σ), Prod.ext (by
          change modelPoint c hp σ hσ _ = a
          rw [map_add, map_mul, map_mul, modelPoint_coeff, modelPoint_coeff,
            modelPoint_idempotent_self, show modelPoint c hp σ hσ (modelIdempotent c hp (-σ)) = 0 by
              have h := modelPoint_idempotent_other c hp (-σ) hneg
              simpa only [neg_neg] using h, mul_one, mul_zero, add_zero]) (by
          change modelPoint c hp (-σ) hneg _ = b
          rw [map_add, map_mul, map_mul, modelPoint_coeff, modelPoint_coeff,
            modelPoint_idempotent_other c hp σ hσ, modelPoint_idempotent_self c hp (-σ) hneg,
            mul_zero, mul_one, zero_add])⟩⟩

private theorem prime_isUnit_C : IsUnit ((q : ℕ) : c.C) :=
  isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (KummerTorus.prime_norm c).1)

/-- Generic-fibre evaluation `FibreR →+* c.C` extending `modelPoint` after inverting `p`. -/
def fibrePoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : FibreR →+* c.C :=
  IsLocalization.Away.lift (S := FibreR) ((q : ℕ) : Model)
    (show IsUnit ((algebraMap O c.C).comp (modelPoint c hp σ hσ) ((q : ℕ) : Model)) by
      rw [RingHom.comp_apply, map_natCast, map_natCast]
      exact prime_isUnit_C c)

theorem fibrePoint_model (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : Model) :
    fibrePoint c hp σ hσ (algebraMap Model FibreR x) = (modelPoint c hp σ hσ x).val :=
  IsLocalization.Away.lift_eq (S := FibreR) ((q : ℕ) : Model) _ x

theorem fibrePoint_surjective (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    Function.Surjective (fibrePoint c hp σ hσ) := by
  intro y
  have hp0 : ((q : ℕ) : c.C) ≠ 0 := (prime_isUnit_C c).ne_zero
  have hpnorm : ‖((q : ℕ) : c.C)‖ < 1 := (KummerTorus.prime_norm c).2
  have h0 : Filter.Tendsto (fun n : ℕ => ‖((q : ℕ) : c.C)‖ ^ n * ‖y‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hpnorm).mul_const ‖y‖
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  have hmem : ((q : ℕ) : c.C) ^ n * y ∈ O := by
    rw [Valuation.mem_integer_iff]
    have hlt := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _))] at hlt
    change ‖((q : ℕ) : c.C) ^ n * y‖₊ ≤ 1
    exact_mod_cast (show ‖((q : ℕ) : c.C) ^ n * y‖ ≤ 1 by rw [norm_mul, norm_pow]; exact hlt.le)
  let a : O := ⟨((q : ℕ) : c.C) ^ n * y, hmem⟩
  let invq : FibreR := IsLocalization.Away.invSelf (S := FibreR) ((q : ℕ) : Model)
  refine ⟨algebraMap Model FibreR (modelCoeff c a) * invq ^ n, ?_⟩
  rw [map_mul, map_pow, fibrePoint_model, modelPoint_coeff]
  have hinv : fibrePoint c hp σ hσ invq = ((q : ℕ) : c.C)⁻¹ := by
    apply mul_left_cancel₀ hp0
    rw [mul_inv_cancel₀ hp0, ← map_natCast (fibrePoint c hp σ hσ), ← map_mul]
    have hmul : ((q : ℕ) : FibreR) * invq = 1 := by
      rw [← map_natCast (algebraMap Model FibreR)]
      exact IsLocalization.Away.mul_invSelf (S := FibreR) ((q : ℕ) : Model)
    rw [hmul, map_one]
  rw [hinv]
  change (((q : ℕ) : c.C) ^ n * y) * (((q : ℕ) : c.C)⁻¹) ^ n = y
  rw [inv_pow, mul_comm (((q : ℕ) : c.C) ^ n), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hp0), mul_one]

/-- `c.C` via `fibrePoint c hp σ hσ` is the away localization of `FibreR` at the idempotent `e_σ`. -/
theorem fibrePoint_isLocalization (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    let := (fibrePoint c hp σ hσ).toAlgebra
    IsLocalization.Away (algebraMap Model FibreR (modelIdempotent c hp σ)) c.C := by
  let := (fibrePoint c hp σ hσ).toAlgebra
  have hneg : (-σ) ^ 2 = -1 := by rw [neg_sq]; exact hσ
  have he : fibrePoint c hp σ hσ (algebraMap Model FibreR (modelIdempotent c hp σ)) = 1 := by
    rw [fibrePoint_model, modelPoint_idempotent_self]; rfl
  refine IsLocalization.Away.mk (algebraMap Model FibreR (modelIdempotent c hp σ))
    (by change IsUnit (fibrePoint c hp σ hσ _); rw [he]; exact isUnit_one)
    (fun y => by
      obtain ⟨x, rfl⟩ := fibrePoint_surjective c hp σ hσ y
      refine ⟨0, x, ?_⟩
      change fibrePoint c hp σ hσ x * (fibrePoint c hp σ hσ _) ^ 0 = fibrePoint c hp σ hσ x
      rw [pow_zero, mul_one])
    (fun x y hxy => by
      refine ⟨1, ?_⟩
      rw [pow_one]
      have hker : ∀ w : FibreR, fibrePoint c hp σ hσ w = 0 →
          algebraMap Model FibreR (modelIdempotent c hp σ) * w = 0 := by
        intro w hw
        obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hmk⟩ := IsLocalization.surj (.powers ((q : ℕ) : Model)) w
        have hqu : IsUnit (algebraMap Model FibreR ((q : ℕ) : Model) ^ k) :=
          (IsLocalization.Away.algebraMap_isUnit (S := FibreR) ((q : ℕ) : Model)).pow k
        apply hqu.mul_left_cancel
        rw [mul_zero, mul_comm (algebraMap Model FibreR ((q : ℕ) : Model) ^ k)]
        have hmul : algebraMap Model FibreR (modelIdempotent c hp σ) * w *
            algebraMap Model FibreR ((q : ℕ) : Model) ^ k =
            algebraMap Model FibreR (modelIdempotent c hp σ * m) := by
          rw [mul_assoc, ← map_pow, hmk, map_mul]
        rw [hmul]
        have hm0 : modelPoint c hp σ hσ m = 0 := by
          have h1 := congrArg (fibrePoint c hp σ hσ) hmk
          rw [map_mul, hw, zero_mul, fibrePoint_model] at h1
          exact Subtype.ext h1.symm
        have hm_idem : modelIdempotent c hp σ * m = 0 := by
          apply (modelSplitEquiv c hp σ hσ).injective
          rw [map_zero]
          apply Prod.ext
          · change modelPoint c hp σ hσ (modelIdempotent c hp σ * m) = 0
            rw [map_mul, hm0, mul_zero]
          · change modelPoint c hp (-σ) hneg (modelIdempotent c hp σ * m) = 0
            rw [map_mul, modelPoint_idempotent_other c hp σ hσ, zero_mul]
        rw [hm_idem, map_zero]
      have hsub := hker (x - y) (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
      rw [mul_sub] at hsub
      exact sub_eq_zero.mp hsub)

theorem fibrePoint_finite (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    (fibrePoint c hp σ hσ).Finite :=
  RingHom.Finite.of_surjective (fibrePoint c hp σ hσ) (fibrePoint_surjective c hp σ hσ)

theorem fibrePoint_etale (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    (fibrePoint c hp σ hσ).Etale := by
  let := (fibrePoint c hp σ hσ).toAlgebra
  have := fibrePoint_isLocalization c hp σ hσ
  exact RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (algebraMap Model FibreR (modelIdempotent c hp σ)))

end SplitPoints

section KummerPoints

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) Gaussian.algebra)
local notation "A₀" => Stage(q, c, Gaussian.frame.d, Gaussian.frame.torus, 0)
local notation "b" => EnlargedKummer.coeff c Gaussian.frame
local notation "U" => EnlargedKummer.periodUnits c (E := Gaussian.algebra) Gaussian.frame s
local notation "AuxS" n:max => Aux(q, c, b, U, n)
local notation "GenK" n:max => Kn(q, c, b, U, n)
local notation "LimL" => GenericLimit c b U
local notation "CompB" => Completed c b U
local notation "FibreR" => GenericRing q Model

private theorem exists_prime_root_unit (u : Oˣ) : ∃ v : Oˣ, v ^ q = u := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  have hpos : 0 < q := (Fact.out : Nat.Prime q).pos
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq u.val hpos
  have hu : IsUnit a := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a ^ (q - 1) * u⁻¹.val, ?_⟩
    calc a * (a ^ (q - 1) * u⁻¹.val) = (a ^ (q - 1) * a) * u⁻¹.val := by ring
      _ = a ^ q * u⁻¹.val := by rw [← pow_succ, Nat.sub_add_cancel hpos]
      _ = u.val * u⁻¹.val := by rw [ha]
      _ = 1 := Units.mul_inv u
  refine ⟨hu.unit, Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using ha

/-- Inductively chosen compatible `p`-power root sequence of a unit in `𝒪[c.C]`. -/
def rootSeq (u : Oˣ) : ℕ → Oˣ
  | 0 => u
  | n + 1 => (exists_prime_root_unit c (rootSeq u n)).choose

theorem rootSeq_zero (u : Oˣ) : rootSeq c u 0 = u := by
  rw [rootSeq]

theorem rootSeq_succ (u : Oˣ) (n : ℕ) : rootSeq c u (n + 1) ^ q = rootSeq c u n :=
  (exists_prime_root_unit c (rootSeq c u n)).choose_spec

theorem rootSeq_pow (u : Oˣ) (n : ℕ) : rootSeq c u n ^ (q ^ n) = u := by
  induction n with
  | zero => rw [pow_zero, pow_one, rootSeq_zero]
  | succ n ih =>
    rw [pow_succ', pow_mul, rootSeq_succ, ih]

/-- Selected `p`-power roots of the period units at level `n`. -/
def unitRootChoice (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1)
    (n : ℕ) (i : Fin s.val.card) : Oˣ :=
  rootSeq c (Units.map (stageZeroPoint c hp σ hσ).toMonoidHom (U i)) n

theorem unitRootChoice_pow (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1)
    (n : ℕ) (i : Fin s.val.card) :
    (unitRootChoice c s hp σ hσ n i).val ^ (q ^ n) = stageZeroPoint c hp σ hσ (U i).val := by
  rw [← Units.val_pow_eq_pow_val, unitRootChoice, rootSeq_pow]
  rfl

/-- Finite-level integral Kummer point `Aux(q, c, b, U, n) →+* 𝒪[c.C]`. -/
def auxPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) : AuxS n →+* O :=
  EnlargedKummer.liftRoots c b U n (stageZeroPoint c hp σ hσ)
    (unitRootChoice c s hp σ hσ n) (unitRootChoice_pow c s hp σ hσ n)

theorem auxPoint_base (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : A₀) :
    auxPoint c s hp σ hσ n (EnlargedKummer.base c b U n x) = stageZeroPoint c hp σ hσ x :=
  EnlargedKummer.liftRoots_base c b U n _ _ _ x

theorem auxPoint_root (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (i : Fin s.val.card) :
    auxPoint c s hp σ hσ n (EnlargedKummer.unitRoot c b U n i) =
      (unitRootChoice c s hp σ hσ n i).val :=
  EnlargedKummer.liftRoots_root c b U n _ _ _ i

private theorem auxPoint_advance_succ (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) :
    (auxPoint c s hp σ hσ (n + 1)).comp (EnlargedKummer.advance c b U n.le_succ) =
      auxPoint c s hp σ hσ n := by
  apply EnlargedKummer.aux_ext c b U n
  · intro x
    rw [RingHom.comp_apply, advance_base, auxPoint_base, auxPoint_base]
  · intro i
    rw [RingHom.comp_apply, advance_root, map_pow, auxPoint_root, auxPoint_root,
      ← Units.val_pow_eq_pow_val, unitRootChoice, unitRootChoice, rootSeq_succ]

private theorem auxPoint_advance_add (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1)
    (m k : ℕ) :
    (auxPoint c s hp σ hσ (m + k)).comp (EnlargedKummer.advance c b U (Nat.le_add_right m k)) =
      auxPoint c s hp σ hσ m := by
  induction k with
  | zero =>
    apply RingHom.ext
    intro y
    change auxPoint c s hp σ hσ m (EnlargedKummer.advance c b U (le_refl m) y) =
      auxPoint c s hp σ hσ m y
    rw [advance_id]
  | succ k ih =>
    have hstep : EnlargedKummer.advance c b U (Nat.le_add_right m (k + 1)) =
        (EnlargedKummer.advance c b U (m + k).le_succ).comp
          (EnlargedKummer.advance c b U (Nat.le_add_right m k)) := by
      apply RingHom.ext
      intro y
      exact (advance_comp c b U (Nat.le_add_right m k) (m + k).le_succ y).symm
    have hsucc : (auxPoint c s hp σ hσ (m + (k + 1))).comp
        (EnlargedKummer.advance c b U (m + k).le_succ) = auxPoint c s hp σ hσ (m + k) :=
      auxPoint_advance_succ c s hp σ hσ (m + k)
    rw [hstep, ← RingHom.comp_assoc, hsucc, ih]

theorem auxPoint_advance (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1)
    {m n : ℕ} (h : m ≤ n) (x : AuxS m) :
    auxPoint c s hp σ hσ n (EnlargedKummer.advance c b U h x) = auxPoint c s hp σ hσ m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact DFunLike.congr_fun (auxPoint_advance_add c s hp σ hσ m k) x

/-- Finite-level generic Kummer point `Kn(q, c, b, U, n) →+* c.C`. -/
def genericPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) : GenK n →+* c.C :=
  IsLocalization.Away.lift (S := GenK n) ((q : ℕ) : AuxS n)
    (show IsUnit ((algebraMap O c.C).comp (auxPoint c s hp σ hσ n) ((q : ℕ) : AuxS n)) by
      rw [RingHom.comp_apply, map_natCast, map_natCast]
      exact prime_isUnit_C c)

theorem genericPoint_apply (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : AuxS n) :
    genericPoint c s hp σ hσ n (algebraMap (AuxS n) (GenK n) x) =
      (auxPoint c s hp σ hσ n x).val :=
  IsLocalization.Away.lift_eq (S := GenK n) ((q : ℕ) : AuxS n) _ x

theorem genericPoint_transition (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1)
    {m n : ℕ} (h : m ≤ n) (x : GenK m) :
    genericPoint c s hp σ hσ n (transitionK c b U m n h x) = genericPoint c s hp σ hσ m x := by
  suffices (genericPoint c s hp σ hσ n).comp (transitionK c b U m n h) =
      genericPoint c s hp σ hσ m from DFunLike.congr_fun this x
  apply EnlargedKummer.generic_ext q
  intro y
  rw [RingHom.comp_apply, transitionK_apply, genericPoint_apply, genericPoint_apply,
    auxPoint_advance]

theorem genericPoint_periodMap (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) :
    (genericPoint c s hp σ hσ n).comp (periodMap c Gaussian.frame s n) =
      fibrePoint c hp σ hσ := by
  apply EnlargedKummer.generic_ext q
  intro x
  change genericPoint c s hp σ hσ n (periodMap c Gaussian.frame s n (algebraMap Model FibreR x)) =
    fibrePoint c hp σ hσ (algebraMap Model FibreR x)
  rw [fibrePoint_model]
  have h1 : periodMap c Gaussian.frame s n (algebraMap Model FibreR x) =
      algebraMap (AuxS n) (GenK n) (EnlargedKummer.base c b U n
        ((EnlargedKummer.formalEquiv c Gaussian.frame).symm x)) := by
    have h2 := periodMap_model c Gaussian.frame s n x
    apply intoK_injective c b U n
    rw [h2, ← modelToK_base c b U n, modelToK_apply]
  rw [h1, genericPoint_apply, auxPoint_base, stageZeroPoint_eq, RingEquiv.apply_symm_apply]

/-- Generic direct-limit point `GenericLimit c b U →+* c.C`. -/
def limitPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : LimL →+* c.C :=
  EnlargedKummer.descK c b U (genericPoint c s hp σ hσ) (fun _ _ h x =>
    genericPoint_transition c s hp σ hσ h x)

theorem limitPoint_intoK (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : GenK n) :
    limitPoint c s hp σ hσ (intoK c b U n x) = genericPoint c s hp σ hσ n x :=
  EnlargedKummer.descK_into c b U _ _ n x

theorem limitPoint_modelToK (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : AuxS n) :
    limitPoint c s hp σ hσ (modelToK c b U n x) = (auxPoint c s hp σ hσ n x).val := by
  rw [modelToK_apply, limitPoint_intoK, genericPoint_apply]

theorem limitPoint_base (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : A₀) :
    limitPoint c s hp σ hσ (algebraMap A₀ LimL x) = (stageZeroPoint c hp σ hσ x).val := by
  rw [← modelToK_base c b U 0, limitPoint_modelToK, auxPoint_base]

/-- Integral-closure point `plus c b U →+* 𝒪[c.C]`. -/
def plusPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : plus c b U →+* O :=
  ((limitPoint c s hp σ hσ).comp (plus c b U).val.toRingHom).codRestrict O (fun x => by
    have hint : IsIntegral O (limitPoint c s hp σ hσ x.val) := by
      have hx : IsIntegral A₀ x.val := (mem_plus c b U x.val).mp x.property
      have hcomp : (limitPoint c s hp σ hσ).comp (algebraMap A₀ LimL) =
          (algebraMap O c.C).comp (stageZeroPoint c hp σ hσ) := by
        apply RingHom.ext
        intro a
        exact limitPoint_base c s hp σ hσ a
      exact hx.map_of_comp_eq (stageZeroPoint c hp σ hσ) (limitPoint c s hp σ hσ) hcomp.symm
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hr' : r.val = limitPoint c s hp σ hσ x.val := hr
    exact hr' ▸ r.property)

theorem plusPoint_val (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : plus c b U) :
    (plusPoint c s hp σ hσ x).val = limitPoint c s hp σ hσ x.val := by rfl

theorem plusPoint_toPlus (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : AuxS n) :
    plusPoint c s hp σ hσ (toPlus c b U n x) = auxPoint c s hp σ hσ n x := by
  apply Subtype.ext
  rw [plusPoint_val, toPlus_val, limitPoint_modelToK]

/-- Paper: Complete I.3.5.3.2, p. 104; BS Theorem 17.2, p. 117.
Continuous `𝒪[c.C]`-algebra point on the enlarged Kummer algebra `Completed c b U`
extending `z ↦ σ` with compatible `p`-power roots of all period units. -/
def kummerPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) : CompB →+* O :=
  EtaleKummerTower.extendTo q (plusPoint c s hp σ hσ)

theorem kummerPoint_finish (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : plus c b U) :
    kummerPoint c s hp σ hσ (finish c b U x) = plusPoint c s hp σ hσ x := by
  rw [finish_def]
  exact EtaleKummerTower.extendTo_apply q (plusPoint c s hp σ hσ) x

theorem kummerPoint_stage (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (n : ℕ) (x : AuxS n) :
    kummerPoint c s hp σ hσ (toCompleted c b U n x) = auxPoint c s hp σ hσ n x := by
  rw [toCompleted_apply, kummerPoint_finish, plusPoint_toPlus]

theorem kummerPoint_modelToTower (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (x : Model) :
    kummerPoint c s hp σ hσ (modelToTower c Gaussian.frame s x) = modelPoint c hp σ hσ x := by
  change kummerPoint c s hp σ hσ (toCompleted c b U 0
    (EnlargedKummer.base c b U 0 ((EnlargedKummer.formalEquiv c Gaussian.frame).symm x))) = _
  rw [kummerPoint_stage, auxPoint_base, stageZeroPoint_eq]
  exact congrArg (modelPoint c hp σ hσ)
    ((EnlargedKummer.formalEquiv c Gaussian.frame).apply_symm_apply x)

theorem kummerPoint_towerBase (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) (a : O) :
    kummerPoint c s hp σ hσ (towerBase c b U a) = a := by
  rw [towerBase_eq c b U 0 a, kummerPoint_stage, auxPoint_base, stageZeroPoint_coeff]

/-- Positive split Kummer point (`z ↦ +i`). -/
def kummerPointPlus (hp : p.val = 3) : CompB →+* O :=
  kummerPoint c s hp (iPlusO c) (iPlusO_sq c)

/-- Negative split Kummer point (`z ↦ -i`). -/
def kummerPointMinus (hp : p.val = 3) : CompB →+* O :=
  kummerPoint c s hp (iMinusO c) (iMinusO_sq c)

/-- Witt-vector lift of `kummerPoint` to `Ainf c`. -/
def wittPoint (hp : p.val = 3) (σ : O) (hσ : σ ^ 2 = -1) :
    letI := Gaussian.nonunit c hp s
    WittVector q (PreTilt CompB q) →+* Ainf c :=
  letI := Gaussian.nonunit c hp s
  EtaleKummerTower.periodMap q (kummerPoint c s hp σ hσ)

/-- Positive split Witt evaluation `W(PreTilt CompB q) →+* Ainf c`. -/
def wittPointPlus (hp : p.val = 3) :
    letI := Gaussian.nonunit c hp s
    WittVector q (PreTilt CompB q) →+* Ainf c :=
  wittPoint c s hp (iPlusO c) (iPlusO_sq c)

/-- Negative split Witt evaluation `W(PreTilt CompB q) →+* Ainf c`. -/
def wittPointMinus (hp : p.val = 3) :
    letI := Gaussian.nonunit c hp s
    WittVector q (PreTilt CompB q) →+* Ainf c :=
  wittPoint c s hp (iMinusO c) (iMinusO_sq c)

end KummerPoints

section TeichmullerRoots

private def zSeq (n : ℕ) : GaussA :=
  ((-1 : ℤ) ^ n) • gaussZ

private theorem zSeq_zero : zSeq 0 = gaussZ := by
  dsimp only [zSeq]
  rw [pow_zero, one_zsmul]

private theorem zSeq_succ (n : ℕ) : zSeq (n + 1) ^ 3 = zSeq n := by
  dsimp only [zSeq]
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_pow]
  have h1 : ((((-1 : ℤ) ^ (n + 1)) : ℤ) : GaussA) ^ 3 = -((((-1 : ℤ) ^ n) : ℤ) : GaussA) := by
    rw [← Int.cast_pow, ← Int.cast_neg]
    congr 1
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ (-1 : ℤ) (k + 1), mul_pow, show (-1 : ℤ) ^ 3 = -1 by decide, ih, pow_succ]
      ring
  have h3 : gaussZ ^ 3 = -gaussZ := by
    calc gaussZ ^ 3 = (gaussZ * gaussZ) * gaussZ := by ring
      _ = (-1) * gaussZ := by rw [z_mul_z]
      _ = -gaussZ := by ring
  rw [h1, h3, neg_mul_neg]

private theorem zSeq_sq (n : ℕ) : zSeq n ^ 2 = -1 := by
  dsimp only [zSeq]
  rw [zsmul_eq_mul, mul_pow]
  have h1 : ((((-1 : ℤ) ^ n) : ℤ) : GaussA) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, Int.cast_one]
  have h2 : gaussZ ^ 2 = -1 := by
    calc gaussZ ^ 2 = gaussZ * gaussZ := by ring
      _ = -1 := z_mul_z
  rw [h1, h2, one_mul]

/-- Canonical tilted square root of `-1` in `PreTilt R q` (`q = 3`) for any ring `R` receiving `A`. -/
def tiltZ {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) : PreTilt R q :=
  PreTilt.ofRoots (fun n => f (zSeq n)) (fun n => by rw [← map_pow, hq, zSeq_succ])

theorem tiltZ_coeff {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) (n : ℕ) :
    PreTilt.coeff n (tiltZ hq f) =
      Ideal.Quotient.mk (Ideal.span {((q : ℕ) : R)}) (f (((-1 : ℤ) ^ n) • gaussZ)) :=
  PreTilt.coeff_ofRoots (fun n => f (zSeq n)) _ n

theorem tiltZ_sq {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) :
    tiltZ hq f * tiltZ hq f = -1 := by
  apply PreTilt.ext
  intro n
  rw [map_mul, map_neg, map_one, tiltZ_coeff, ← map_mul, ← pow_two, ← map_pow]
  change Ideal.Quotient.mk _ (f (zSeq n ^ 2)) = _
  rw [zSeq_sq, map_neg, map_one, map_neg, map_one]

theorem tiltZ_natural {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R S : Type} [CommRing R] [CommRing S]
    [Fact ¬IsUnit ((q : ℕ) : R)] [Fact ¬IsUnit ((q : ℕ) : S)] (f : GaussA →+* R) (g : R →+* S) :
    PreTilt.map q g (tiltZ hq f) = tiltZ hq (g.comp f) := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, tiltZ_coeff, tiltZ_coeff, ModP.map_mk, RingHom.comp_apply]

/-- Canonical Teichmüller square root of `-1` in `W_q(PreTilt R q)` (`q = 3`). -/
def teichZ {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) :
    WittVector q (PreTilt R q) :=
  WittVector.teichmuller q (tiltZ hq f)

theorem teichZ_mul_self {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) :
    teichZ hq f * teichZ hq f = -1 := by
  rw [teichZ, ← map_mul, tiltZ_sq]
  have : CharP (PreTilt R q) q := inferInstance
  exact teichmuller_neg_one hq

theorem teichZ_natural {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R S : Type} [CommRing R] [CommRing S]
    [Fact ¬IsUnit ((q : ℕ) : R)] [Fact ¬IsUnit ((q : ℕ) : S)] (f : GaussA →+* R) (g : R →+* S) :
    EtaleKummerTower.periodMap q g (teichZ hq f) = teichZ hq (g.comp f) := by
  rw [teichZ, teichZ, EtaleKummerTower.periodMap_teich, tiltZ_natural]

theorem teichZ_theta {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)]
    [IsAdicComplete (Ideal.span {((q : ℕ) : R)}) R] (f : GaussA →+* R) :
    WittVector.fontaineTheta R q (teichZ hq f) = f gaussZ := by
  rw [teichZ, WittVector.fontaineTheta_teichmuller, tiltZ, PreTilt.untilt_ofRoots, zSeq_zero]

/-- Canonical unital ring homomorphism `A →+* W_q(PreTilt R q)` (`q = 3`) sending `z ↦ teichZ f`. -/
def wittGaussianHom {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) :
    GaussA →+* WittVector q (PreTilt R q) :=
  let h2 : IsUnit ((algebraMap ℤ (WittVector q (PreTilt R q))) (((2 : ℕ+) : ℕ) : ℤ)) := by
    change IsUnit ((algebraMap ℤ (WittVector q (PreTilt R q))) 2)
    rw [map_ofNat]
    have : CharP (PreTilt R q) q := inferInstance
    exact two_isUnit_witt hq
  let b : B₂ →+* WittVector q (PreTilt R q) := IsLocalization.Away.lift (S := B₂) _ h2
  AdjoinRoot.lift b (teichZ hq f) (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, pow_two, teichZ_mul_self, neg_add_cancel])

theorem wittGaussianHom_z {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)] (f : GaussA →+* R) :
    wittGaussianHom hq f gaussZ = teichZ hq f := by
  unfold wittGaussianHom
  exact AdjoinRoot.lift_root _

theorem wittGaussianHom_natural {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R S : Type} [CommRing R] [CommRing S]
    [Fact ¬IsUnit ((q : ℕ) : R)] [Fact ¬IsUnit ((q : ℕ) : S)] (f : GaussA →+* R) (g : R →+* S) :
    (EtaleKummerTower.periodMap q g).comp (wittGaussianHom hq f) =
      wittGaussianHom hq (g.comp f) := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
    exact RingHom.ext_int _ _
  · rw [RingHom.comp_apply, wittGaussianHom_z, wittGaussianHom_z, teichZ_natural]

theorem wittGaussianHom_theta {q : ℕ} [Fact q.Prime] (hq : q = 3)
    {R : Type} [CommRing R] [Fact ¬IsUnit ((q : ℕ) : R)]
    [IsAdicComplete (Ideal.span {((q : ℕ) : R)}) R] (f : GaussA →+* R) :
    (WittVector.fontaineTheta R q).comp (wittGaussianHom hq f) = f := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
    exact RingHom.ext_int _ _
  · rw [RingHom.comp_apply, wittGaussianHom_z, teichZ_theta]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Square root of `-1` in `Ainf c` lifting `σ ∈ 𝒪[c.C]`. -/
def IOf (hp : p.val = 3) (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) : Ainf c :=
  teichZ hp (gaussianPoint c hp σ hσ)

/-- Positive square root `IPlus ∈ Ainf c` with `IPlus * IPlus = -1`. -/
def IPlus (hp : p.val = 3) : Ainf c :=
  IOf c hp (iPlusO c) (iPlusO_sq c)

/-- Negative square root `IMinus ∈ Ainf c` with `IMinus * IMinus = -1`. -/
def IMinus (hp : p.val = 3) : Ainf c :=
  IOf c hp (iMinusO c) (iMinusO_sq c)

theorem IOf_mul_self (hp : p.val = 3) (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    IOf c hp σ hσ * IOf c hp σ hσ = -1 :=
  teichZ_mul_self hp _

theorem IOf_theta (hp : p.val = 3) (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    WittVector.fontaineTheta 𝒪[c.C] p.val (IOf c hp σ hσ) = σ :=
  (teichZ_theta hp _).trans (gaussianPoint_z c hp σ hσ)

theorem IPlus_sq (hp : p.val = 3) : IPlus c hp * IPlus c hp = -1 :=
  IOf_mul_self c hp (iPlusO c) (iPlusO_sq c)

theorem IMinus_sq (hp : p.val = 3) : IMinus c hp * IMinus c hp = -1 :=
  IOf_mul_self c hp (iMinusO c) (iMinusO_sq c)

theorem IPlus_ne_IMinus (hp : p.val = 3) : IPlus c hp ≠ IMinus c hp := by
  intro h
  have hθ := congrArg (WittVector.fontaineTheta 𝒪[c.C] p.val) h
  rw [IPlus, IMinus, IOf_theta, IOf_theta] at hθ
  exact iPlusO_ne_iMinusO c hp hθ

/-- Compatibility of `wittPoint` with the Teichmüller lift of `A →+* Completed c b U`. -/
theorem wittPoint_wittGaussianHom [PeriodPair c] (hp : p.val = 3)
    (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))
    (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) (x : GaussA) :
    letI := Gaussian.nonunit c hp s
    wittPoint c s hp σ hσ
      (wittGaussianHom hp ((modelToTower c Gaussian.frame s).comp
        (integralInput (.period c) Gaussian.algebra)) x) =
      wittGaussianHom hp (gaussianPoint c hp σ hσ) x := by
  let := Gaussian.nonunit c hp s
  change (EtaleKummerTower.periodMap p.val (kummerPoint c s hp σ hσ)).comp
    (wittGaussianHom hp ((modelToTower c Gaussian.frame s).comp
      (integralInput (.period c) Gaussian.algebra))) x = _
  rw [wittGaussianHom_natural]
  congr 2
  apply RingHom.ext
  intro y
  change kummerPoint c s hp σ hσ
    (modelToTower c Gaussian.frame s (integralInput (.period c) Gaussian.algebra y)) =
    gaussianPoint c hp σ hσ y
  rw [kummerPoint_modelToTower, modelPoint_input]

theorem wittPoint_one [PeriodPair c] (hp : p.val = 3)
    (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))
    (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    letI := Gaussian.nonunit c hp s
    wittPoint c s hp σ hσ 1 = 1 :=
  letI := Gaussian.nonunit c hp s
  map_one _

theorem wittPoint_teichZ [PeriodPair c] (hp : p.val = 3)
    (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))
    (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    letI := Gaussian.nonunit c hp s
    wittPoint c s hp σ hσ
      (teichZ hp ((modelToTower c Gaussian.frame s).comp
        (integralInput (.period c) Gaussian.algebra))) = IOf c hp σ hσ := by
  let := Gaussian.nonunit c hp s
  have h := wittPoint_wittGaussianHom c hp s σ hσ gaussZ
  rw [wittGaussianHom_z, wittGaussianHom_z] at h
  exact h

/-- Canonical ring map `Ainf c →+* Localization.Away (periodMu c)`. -/
def toLocMu [PeriodPair c] :
    Ainf c →+* Localization.Away (periodMu c) :=
  (algebraMap (ULift.{1} (Ainf c)) (Localization.Away (periodMu c))).comp
    ULift.ringEquiv.symm.toRingHom

/-- Image of `IOf c hp σ hσ` in `Localization.Away (periodMu c)`. -/
def IOfLoc [PeriodPair c] (hp : p.val = 3) (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    Localization.Away (periodMu c) :=
  toLocMu c (IOf c hp σ hσ)

/-- Positive square root of `-1` in `Localization.Away (periodMu c)`. -/
def IPlus_loc [PeriodPair c] (hp : p.val = 3) : Localization.Away (periodMu c) :=
  toLocMu c (IPlus c hp)

/-- Negative square root of `-1` in `Localization.Away (periodMu c)`. -/
def IMinus_loc [PeriodPair c] (hp : p.val = 3) : Localization.Away (periodMu c) :=
  toLocMu c (IMinus c hp)

theorem IOfLoc_mul_self [PeriodPair c] (hp : p.val = 3) (σ : 𝒪[c.C]) (hσ : σ ^ 2 = -1) :
    IOfLoc c hp σ hσ * IOfLoc c hp σ hσ = -1 := by
  rw [IOfLoc, ← map_mul, IOf_mul_self, map_neg, map_one]

theorem IPlus_loc_sq [PeriodPair c] (hp : p.val = 3) : IPlus_loc c hp * IPlus_loc c hp = -1 :=
  IOfLoc_mul_self c hp (iPlusO c) (iPlusO_sq c)

theorem IMinus_loc_sq [PeriodPair c] (hp : p.val = 3) : IMinus_loc c hp * IMinus_loc c hp = -1 :=
  IOfLoc_mul_self c hp (iMinusO c) (iMinusO_sq c)

end TeichmullerRoots

section QTestHensel

private theorem isUnit_one_add_of_mem_jacobson {R : Type*} [CommRing R] {x : R}
    (hx : x ∈ Ring.jacobson R) : IsUnit (1 + x) := by
  by_contra hnu
  have hne : Ideal.span ({1 + x} : Set R) ≠ ⊤ := by
    intro htop
    exact hnu (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have h1x : 1 + x ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hxM : x ∈ M := by
    rw [Ring.jacobson_eq_sInf_isMaximal] at hx
    exact (Ideal.mem_sInf.mp hx) hMmax
  have h1 : (1 : R) ∈ M := by
    have : (1 : R) = (1 + x) - x := by ring
    rw [this]
    exact sub_mem h1x hxM
  exact hMmax.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

private theorem isUnit_of_add_mem_jacobson {R : Type*} [CommRing R] {K : Ideal R}
    [IsAdicComplete K R] {u d : R} (hu : IsUnit u) (hd : d ∈ K) :
    IsUnit (u + d) := by
  have hJ : K ≤ Ring.jacobson R := IsAdicComplete.le_jacobson K
  have h1 : IsUnit (1 + ↑hu.unit⁻¹ * d) :=
    isUnit_one_add_of_mem_jacobson (hJ (K.mul_mem_left _ hd))
  have heq : u + d = u * (1 + ↑hu.unit⁻¹ * d) := by
    rw [mul_add, mul_one, ← mul_assoc, hu.mul_val_inv, one_mul]
  rw [heq]
  exact hu.mul h1

private theorem isUnit_of_pow3_mem {R : Type*} [CommRing R] {K : Ideal R}
    [IsAdicComplete K R] {u d : R} (hu : IsUnit u) (hd : d ^ 3 ∈ K) :
    IsUnit (u + d) := by
  let w := ↑hu.unit⁻¹ * d
  have hw3 : w ^ 3 ∈ K := by
    dsimp only [w]
    rw [mul_pow]
    exact K.mul_mem_left _ hd
  have h1w3 : IsUnit (1 + w ^ 3) := isUnit_of_add_mem_jacobson isUnit_one hw3
  have h1w : IsUnit (1 + w) := by
    have hfac : (1 + w) * (1 - w + w ^ 2) = 1 + w ^ 3 := by ring
    exact isUnit_of_mul_isUnit_left (hfac.symm ▸ h1w3)
  have heq : u + d = u * (1 + w) := by
    dsimp only [w]
    rw [mul_add, mul_one, ← mul_assoc, hu.mul_val_inv, one_mul]
  rw [heq]
  exact hu.mul h1w

/-- Newton iteration step `y ↦ (y - y⁻¹) / 2` solving `y^2 + 1 = 0`. -/
private theorem hensel_sqrt_neg_one {R : Type} [CommRing R] {K J : Ideal R}
    [IsAdicComplete K R] (h2 : IsUnit (2 : R))
    (hJ3 : ∀ x ∈ J, x ^ 3 ∈ K) {y₀ : R} (hy₀ : y₀ ^ 2 + 1 ∈ J) :
    ∃! y : R, y ^ 2 + 1 = 0 ∧ y - y₀ ∈ J := by
  have huniq : ∀ y y' : R, y ^ 2 + 1 = 0 → y' ^ 2 + 1 = 0 → y - y' ∈ J → y = y' := by
    intro y y' hy hy' hdiff
    have hyu : IsUnit y :=
      isUnit_iff_exists_inv.mpr ⟨-y, by linear_combination -hy⟩
    have h2yu : IsUnit (2 * y) := h2.mul hyu
    have hsum : y + y' = 2 * y + (-(y - y')) := by ring
    have hsumu : IsUnit (y + y') := by
      rw [hsum]
      apply isUnit_of_pow3_mem (K := K) h2yu
      have hneg : (-(y - y')) ^ 3 = -((y - y') ^ 3) := by ring
      rw [hneg]
      exact K.neg_mem (hJ3 _ hdiff)
    have hprod : (y - y') * (y + y') = 0 := by linear_combination hy - hy'
    exact sub_eq_zero.mp (hsumu.mul_left_eq_zero.mp hprod)
  have hstep : ∀ x : R, x ^ 2 + 1 ∈ J →
      ∃ x' : R, x' ^ 2 + 1 ∈ J ∧ x' - x ∈ J ∧
        (x ^ 2 + 1) ^ 2 ∣ (x' ^ 2 + 1) ∧
        ∀ {I : Ideal R}, (x ^ 2 + 1) ∈ I → x' - x ∈ I ∧ x' ^ 2 + 1 ∈ I ^ 2 := by
    intro x hx
    have hxu : IsUnit x := by
      have hx2u : IsUnit (x ^ 2) := by
        rw [show x ^ 2 = (-1 : R) + (x ^ 2 + 1) by ring]
        exact isUnit_of_pow3_mem (K := K) isUnit_one.neg (hJ3 _ hx)
      exact isUnit_iff_exists_inv.mpr ⟨x * ↑hx2u.unit⁻¹, by
        rw [← mul_assoc, ← pow_two]
        exact hx2u.mul_val_inv⟩
    let u2 := h2.unit
    let ux := hxu.unit
    let e := x ^ 2 + 1
    let x' := ↑u2⁻¹ * (x - ↑ux⁻¹)
    have h2inv : (↑u2⁻¹ : R) * 2 = 1 := h2.val_inv_mul
    have hxinv : (↑ux⁻¹ : R) * x = 1 := hxu.val_inv_mul
    have hdiff : x' - x = -(↑u2⁻¹ * ↑ux⁻¹) * e := by
      dsimp only [x', e]
      have h1 : x * (↑u2⁻¹ * (x - ↑ux⁻¹) - x) = x * (-(↑u2⁻¹ * ↑ux⁻¹) * (x ^ 2 + 1)) := by
        calc x * (↑u2⁻¹ * (x - ↑ux⁻¹) - x)
            = ↑u2⁻¹ * (x ^ 2 - (↑ux⁻¹ * x)) - (↑u2⁻¹ * 2) * x ^ 2 := by rw [h2inv]; ring
          _ = ↑u2⁻¹ * (x ^ 2 - 1) - ↑u2⁻¹ * (2 * x ^ 2) := by rw [hxinv]; ring
          _ = -↑u2⁻¹ * (x ^ 2 + 1) := by ring
          _ = -↑u2⁻¹ * (↑ux⁻¹ * x) * (x ^ 2 + 1) := by rw [hxinv, mul_one]
          _ = x * (-(↑u2⁻¹ * ↑ux⁻¹) * (x ^ 2 + 1)) := by ring
      exact hxu.mul_left_cancel h1
    have herr : x' ^ 2 + 1 = (↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2) * e ^ 2 := by
      dsimp only [x', e]
      have h1 : x ^ 2 * ((↑u2⁻¹ * (x - ↑ux⁻¹)) ^ 2 + 1) =
          x ^ 2 * ((↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2) * (x ^ 2 + 1) ^ 2) := by
        have hsq : x * ↑ux⁻¹ = 1 := by rw [mul_comm, hxinv]
        have h2sq : (↑u2⁻¹ : R) ^ 2 * 4 = 1 := by
          calc (↑u2⁻¹ : R) ^ 2 * 4 = ((↑u2⁻¹ : R) * 2) ^ 2 := by ring
            _ = 1 := by rw [h2inv, one_pow]
        calc x ^ 2 * ((↑u2⁻¹ * (x - ↑ux⁻¹)) ^ 2 + 1)
            = ↑u2⁻¹ ^ 2 * (x ^ 2 - (x * ↑ux⁻¹)) ^ 2 + (↑u2⁻¹ ^ 2 * 4) * x ^ 2 := by rw [h2sq]; ring
          _ = ↑u2⁻¹ ^ 2 * (x ^ 2 - 1) ^ 2 + ↑u2⁻¹ ^ 2 * (4 * x ^ 2) := by rw [hsq]; ring
          _ = ↑u2⁻¹ ^ 2 * (x ^ 2 + 1) ^ 2 := by ring
          _ = ↑u2⁻¹ ^ 2 * (x * ↑ux⁻¹) ^ 2 * (x ^ 2 + 1) ^ 2 := by rw [hsq, one_pow, mul_one]
          _ = x ^ 2 * ((↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2) * (x ^ 2 + 1) ^ 2) := by ring
      exact (hxu.pow 2).mul_left_cancel h1
    refine ⟨x', ?_, ?_, ⟨↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2, by rw [herr, mul_comm]⟩, ?_⟩
    · rw [herr, show (↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2) * e ^ 2 = ((↑u2⁻¹ ^ 2 * ↑ux⁻¹ ^ 2) * e) * e by ring]
      exact J.mul_mem_left _ hx
    · rw [hdiff]
      exact J.mul_mem_left _ hx
    · intro I hI
      refine ⟨by rw [hdiff]; exact I.mul_mem_left _ hI, ?_⟩
      rw [herr]
      have hI2 : e ^ 2 ∈ I ^ 2 := by
        rw [pow_two, pow_two]
        exact Ideal.mul_mem_mul hI hI
      exact (I ^ 2).mul_mem_left _ hI2
  obtain ⟨y₁, hy₁J, hy₁d, hdvd₁, _⟩ := hstep y₀ hy₀
  obtain ⟨y₂, hy₂J, hy₂d, hdvd₂, _⟩ := hstep y₁ hy₁J
  have he₂K : y₂ ^ 2 + 1 ∈ K := by
    obtain ⟨c₁, hc₁⟩ := hdvd₁
    obtain ⟨c₂, hc₂⟩ := hdvd₂
    have h4 : (y₀ ^ 2 + 1) ^ 4 ∣ y₂ ^ 2 + 1 := by
      refine ⟨c₁ ^ 2 * c₂, ?_⟩
      rw [hc₂, hc₁]
      ring
    obtain ⟨c, hc⟩ := h4
    rw [hc, show (y₀ ^ 2 + 1) ^ 4 = (y₀ ^ 2 + 1) ^ 3 * (y₀ ^ 2 + 1) by ring]
    exact K.mul_mem_right _ (K.mul_mem_right _ (hJ3 _ hy₀))
  let seq : ℕ → {x : R // x ^ 2 + 1 ∈ J} :=
    Nat.rec ⟨y₂, hy₂J⟩ fun _ p =>
      ⟨(hstep p.1 p.2).choose, (hstep p.1 p.2).choose_spec.1⟩
  have hseq_K : ∀ n : ℕ, (seq n).1 ^ 2 + 1 ∈ K ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      change y₂ ^ 2 + 1 ∈ K ^ 1
      rwa [pow_one]
    | succ n ih =>
      have hI := (hstep (seq n).1 (seq n).2).choose_spec.2.2.2 ih
      have hle : (K ^ (n + 1)) ^ 2 ≤ K ^ (n + 2) := by
        rw [← pow_mul]
        exact Ideal.pow_le_pow_right (by omega)
      exact hle hI.2
  have hseq_step : ∀ n : ℕ, (seq (n + 1)).1 - (seq n).1 ∈ K ^ (n + 1) := fun n =>
    ((hstep (seq n).1 (seq n).2).choose_spec.2.2.2 (hseq_K n)).1
  have hseq_mod : ∀ {m n : ℕ}, m ≤ n →
      (seq n).1 ≡ (seq m).1 [SMOD (K ^ (m + 1) • (⊤ : Submodule R R))] := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => rw [add_zero]
    | succ k ih =>
      have h1 : (seq (m + k + 1)).1 ≡ (seq (m + k)).1
          [SMOD (K ^ (m + 1) • (⊤ : Submodule R R))] := by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (by omega) (hseq_step (m + k))
      exact h1.trans ih
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := K) (inferInstance : IsPrecomplete K R)
    (f := fun n => (seq n).1) (fun {m n} hmn => by
      have hm := (hseq_mod (m := m) (n := n) hmn).symm
      have hle : K ^ (m + 1) • (⊤ : Submodule R R) ≤ K ^ m • (⊤ : Submodule R R) := by
        simp only [smul_eq_mul, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (Nat.le_succ m)
      exact SModEq.mono hle hm)
  have hy_sq : y ^ 2 + 1 = 0 := by
    apply IsHausdorff.haus (I := K) inferInstance
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hyn : y - (seq n).1 ∈ K ^ n := by
      have h := hy n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      have hneg := neg_mem h
      rwa [neg_sub] at hneg
    have heq : y ^ 2 + 1 = (y - (seq n).1) * (y + (seq n).1) + ((seq n).1 ^ 2 + 1) := by ring
    rw [heq]
    exact add_mem (Ideal.mul_mem_right _ _ hyn)
      (Ideal.pow_le_pow_right (Nat.le_succ n) (hseq_K n))
  have hy_J : y - y₀ ∈ J := by
    have hy_sub_y2 : y - y₂ ∈ K := by
      have h1 := hy 1
      rw [SModEq.sub_mem, pow_one, smul_eq_mul, Ideal.mul_top] at h1
      have h10 : (seq 1).1 - (seq 0).1 ∈ K := by
        have hs := hseq_step 0
        rwa [pow_one] at hs
      have hsum : (seq 0).1 - y = ((seq 0).1 - (seq 1).1) + ((seq 1).1 - y) := by ring
      have hmem : y₂ - y ∈ K := by
        change (seq 0).1 - y ∈ K
        rw [hsum]
        exact add_mem (by rw [← neg_sub]; exact K.neg_mem h10) h1
      simpa only [neg_sub] using K.neg_mem hmem
    have hy2u : IsUnit y₂ := by
      have hx2u : IsUnit (y₂ ^ 2) := by
        rw [show y₂ ^ 2 = (-1 : R) + (y₂ ^ 2 + 1) by ring]
        exact isUnit_of_add_mem_jacobson isUnit_one.neg he₂K
      exact isUnit_iff_exists_inv.mpr ⟨y₂ * ↑hx2u.unit⁻¹, by
        rw [← mul_assoc, ← pow_two]
        exact hx2u.mul_val_inv⟩
    have hsumu : IsUnit (y + y₂) := by
      rw [show y + y₂ = 2 * y₂ + (y - y₂) by ring]
      exact isUnit_of_add_mem_jacobson (h2.mul hy2u) hy_sub_y2
    have hprod : (y - y₂) * (y + y₂) = -(y₂ ^ 2 + 1) := by linear_combination hy_sq
    have hyy2J : y - y₂ ∈ J := by
      have : y - y₂ = ↑hsumu.unit⁻¹ * (-(y₂ ^ 2 + 1)) := by
        rw [← hprod, mul_comm (y - y₂), ← mul_assoc, hsumu.val_inv_mul, one_mul]
      rw [this]
      exact J.mul_mem_left _ (J.neg_mem hy₂J)
    have hsum : y - y₀ = (y - y₂) + (y₂ - y₁) + (y₁ - y₀) := by ring
    rw [hsum]
    exact add_mem (add_mem hyy2J hy₂d) hy₁d
  exact ⟨y, ⟨hy_sq, hy_J⟩, fun y' ⟨hy'sq, hy'J⟩ =>
    huniq y' y hy'sq hy_sq
      (by rw [show y' - y = (y' - y₀) - (y - y₀) by ring]; exact sub_mem hy'J hy_J)⟩

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

private theorem qTest_existsUnique_z (hp : p.val = 3)
    (E : ((qPoints (.period c)).obj (op Gaussian.algebra)).Elements) :
    ∃! y : E.obj.U.right.obj.carrier,
      y ^ 2 + 1 = 0 ∧
      Ideal.Quotient.mk E.obj.J y =
        qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val
          (integralInput (.period c) Gaussian.algebra gaussZ) := by
  let R := E.obj.U.right.obj.carrier
  let qR := E.obj.U.hom.hom.toRingHom (QBase.period c).q
  let K : Ideal R := Ideal.span {((p.val : ℕ) : R)} ⊔ E.obj.U.right.obj.prism.ideal
  have hcomp : IsAdicComplete K R :=
    Masullo.ADIV.PrimeComparison.boundedPrism_complete
      E.obj.U.right.obj.prism E.obj.U.right.property ⟨_, E.obj.pair.prismIdeal⟩
  have h2 : IsUnit (2 : R) := by
    have h2A : IsUnit (2 : (QBase.period c).P.obj.carrier) := two_isUnit_Ainf c hp
    have h := h2A.map E.obj.U.hom.hom.toRingHom
    rwa [map_ofNat] at h
  have hJ3 : ∀ x ∈ E.obj.J, x ^ 3 ∈ K := by
    intro x hx
    have hf : qInteger qR p.val ∣ DeltaRing.frobenius p.val R x :=
      mem_frobeniusPreimageIdeal.mp (E.obj.pair.frobenius hx)
    obtain ⟨w, hw⟩ := hf
    have hfeq : x ^ p.val = qInteger qR p.val * w - (p.val : R) * DeltaRing.delta p.val x := by
      have h := DeltaRing.frobenius_apply (p := p.val) x
      rw [hw] at h
      linear_combination -h
    rw [← hp, hfeq]
    refine sub_mem (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ?_)
    · rw [E.obj.pair.prismIdeal]
      exact Ideal.mul_mem_right w _ (Ideal.mem_span_singleton_self _)
    · exact Ideal.mul_mem_right (DeltaRing.delta p.val x) _
        (Ideal.mem_span_singleton_self ((p.val : ℕ) : R))
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (I := E.obj.J)
    (qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val
      (integralInput (.period c) Gaussian.algebra gaussZ))
  have hy₀J : y₀ ^ 2 + 1 ∈ E.obj.J := by
    let φ : GaussA →+* ((QTest.residues (.period c)).obj E.obj) :=
      (qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val).toRingHom.comp
        (integralInput (.period c) Gaussian.algebra)
    have hφz : φ gaussZ = Ideal.Quotient.mk E.obj.J y₀ := hy₀.symm
    have hφ0 : φ gaussZ ^ 2 + 1 = 0 := by
      have h := congrArg φ z_sq_add_one
      rwa [map_add, map_pow, map_one, map_zero] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_one, ← hφz]
    exact hφ0
  obtain ⟨y, ⟨hysq, hyJ⟩, huniq⟩ := hensel_sqrt_neg_one (K := K) (J := E.obj.J) h2 hJ3 hy₀J
  refine ⟨y, ⟨hysq, (Ideal.Quotient.eq.mpr hyJ).trans hy₀⟩, ?_⟩
  rintro y' ⟨hy'sq, hy'eq⟩
  exact huniq y' ⟨hy'sq, Ideal.Quotient.eq.mp (hy'eq.trans hy₀.symm)⟩

/-- Paper: Complete I.3.5.3.2, p. 104. Canonical unital ring lift
`A = ℤ[1/2][i] →+* E.obj.U.right.obj.carrier` on every pointed q-PD test `E` of `Gaussian.algebra`,
uniquely determined by lifting the residue point `E.val`. -/
def qTestLift (hp : p.val = 3)
    (E : ((qPoints (.period c)).obj (op Gaussian.algebra)).Elements) :
    GaussA →+* E.obj.U.right.obj.carrier :=
  let h2 : IsUnit ((algebraMap ℤ E.obj.U.right.obj.carrier) (((2 : ℕ+) : ℕ) : ℤ)) := by
    change IsUnit ((algebraMap ℤ E.obj.U.right.obj.carrier) 2)
    rw [map_ofNat]
    have h2A : IsUnit (2 : (QBase.period c).P.obj.carrier) := two_isUnit_Ainf c hp
    have h := h2A.map E.obj.U.hom.hom.toRingHom
    rwa [map_ofNat] at h
  let b : B₂ →+* E.obj.U.right.obj.carrier := IsLocalization.Away.lift (S := B₂) _ h2
  AdjoinRoot.lift b (qTest_existsUnique_z c hp E).choose (by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    exact (qTest_existsUnique_z c hp E).choose_spec.1.1)

theorem qTestLift_reduce (hp : p.val = 3)
    (E : ((qPoints (.period c)).obj (op Gaussian.algebra)).Elements) (x : GaussA) :
    Ideal.Quotient.mk E.obj.J (qTestLift c hp E x) =
      qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val
        (integralInput (.period c) Gaussian.algebra x) := by
  suffices (Ideal.Quotient.mk E.obj.J).comp (qTestLift c hp E) =
      (qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val).toRingHom.comp
        (integralInput (.period c) Gaussian.algebra) from DFunLike.congr_fun this x
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
    exact RingHom.ext_int _ _
  · change Ideal.Quotient.mk E.obj.J (qTestLift c hp E gaussZ) =
      qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val
        (integralInput (.period c) Gaussian.algebra gaussZ)
    unfold qTestLift
    rw [AdjoinRoot.lift_root]
    exact (qTest_existsUnique_z c hp E).choose_spec.1.2

theorem qTestLift_unique (hp : p.val = 3)
    (E : ((qPoints (.period c)).obj (op Gaussian.algebra)).Elements)
    (g : GaussA →+* E.obj.U.right.obj.carrier)
    (hg : ∀ x : GaussA, Ideal.Quotient.mk E.obj.J (g x) =
      qPointHom (.period c) (R := Gaussian.algebra) (E := E.obj) E.val
        (integralInput (.period c) Gaussian.algebra x)) :
    g = qTestLift c hp E := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (.powers (((2 : ℕ+) : ℕ) : ℤ))
    exact RingHom.ext_int _ _
  · unfold qTestLift
    rw [AdjoinRoot.lift_root]
    apply (qTest_existsUnique_z c hp E).choose_spec.2
    refine ⟨?_, hg gaussZ⟩
    rw [pow_two, ← map_mul, z_mul_z, map_neg, map_one, neg_add_cancel]

theorem qTestLift_natural (hp : p.val = 3)
    {E F : ((qPoints (.period c)).obj (op Gaussian.algebra)).Elements} (f : E ⟶ F) :
    f.hom.map.right.hom.toRingHom.comp (qTestLift c hp E) = qTestLift c hp F := by
  apply qTestLift_unique
  intro x
  rw [RingHom.comp_apply, ← QTest.modJ_mk (.period c) f.hom, qTestLift_reduce]
  exact congrArg (fun u : ((qPoints (.period c)).obj (op Gaussian.algebra)).obj F.obj =>
    qPointHom (.period c) (R := Gaussian.algebra) (E := F.obj) u
      (integralInput (.period c) Gaussian.algebra x)) f.map_val

attribute [local instance] periodNerve_nonunit

/-- On the zeroth geometric Witt test `powerTest c Gaussian.frame s 0`,
`qTestLift` is the canonical Teichmüller homomorphism `wittGaussianHom`. -/
theorem qTestLift_powerTest (hp : p.val = 3)
    (s : Set.Ici (Gaussian.frame.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c Gaussian.frame)
      (periodUnits c (E := Gaussian.algebra) Gaussian.frame s))] :
    qTestLift c hp (powerTest c (E := Gaussian.algebra) Gaussian.frame s 0) =
      wittGaussianHom hp ((toPower c (E := Gaussian.algebra) Gaussian.frame s 0).comp
        (integralInput (.period c) Gaussian.algebra)) := by
  symm
  refine qTestLift_unique c hp (powerTest c (E := Gaussian.algebra) Gaussian.frame s 0)
    (wittGaussianHom hp ((toPower c (E := Gaussian.algebra) Gaussian.frame s 0).comp
      (integralInput (.period c) Gaussian.algebra))) ?_
  intro x
  refine (powerTest_reduce c (E := Gaussian.algebra) Gaussian.frame s 0 _ _).mpr ?_
  let C₀ := (completedColimit (ProEtale.analyticData
    (affineGeneric c Gaussian.algebra)
    (affineGeneric_isLocallyNoetherianAnalytic c Gaussian.algebra))
    (analyticPlus (affineGeneric c Gaussian.algebra)) p.val).obj
    (op (periodFibrePowers c (E := Gaussian.algebra) Gaussian.frame s 0).Z)
  have : IsAdicComplete (Ideal.span {((p.val : ℕ) : C₀)}) C₀ :=
    KummerTorus.complete p.val _
  have hθ := wittGaussianHom_theta hp ((toPower c (E := Gaussian.algebra) Gaussian.frame s 0).comp
    (integralInput (.period c) Gaussian.algebra))
  exact DFunLike.congr_fun hθ x

end QTestHensel

end Masullo.Foundations.PrismaticSite.AOmega.GaussianSplit
