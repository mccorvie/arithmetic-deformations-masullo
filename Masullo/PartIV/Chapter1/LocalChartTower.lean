module

public import Masullo.PartIV.Chapter1.ParameterSpecialization
public import Masullo.PartIII.Chapter4.DivisionSeries
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartIV.Chapter1.LocalChartTower_Imports

/-! Complete IV.1.4 (2026-12-13), the completed division tower (p. 385). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

/-- Paper: Complete IV.1.4.1, p. 385. A finite place of H over p and a choice of
uniformizer in V. The logarithmic normalization of its valuation is one. -/
structure ChartPlace (H : Type u) [Field H] [NumberField H] where
  w : HeightOneSpectrum (𝓞 H)
  p : ℕ
  prime : p.Prime
  above : (p : 𝓞 H) ∈ w.asIdeal
  π : w.adicCompletionIntegers H
  uniformizer : Valued.v (π : w.adicCompletion H) = WithZero.exp (-1 : ℤ)

/-- Paper: Complete IV.1.4.1, p. 385. Every finite place admits the
local data used in the chart constructions. -/
theorem chartPlace_exists {H : Type u} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) :
    ∃ v : ChartPlace H, v.w = w ∧ v.p = residueChar w := by
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective H (WithZero.exp (-1 : ℤ))
  have hV : π ∈ w.adicCompletionIntegers H := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hπ, WithZero.exp_le_one_iff]
    decide
  have hp : (residueChar w : 𝓞 H) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (𝓞 H ⧸ w.asIdeal) (residueChar w)
  exact ⟨⟨w, residueChar w, residueChar_prime w, hp, ⟨π, hV⟩, hπ⟩, rfl, rfl⟩

section Completion

variable {V : Type u} [CommRing V]

/-- Paper: Complete IV.1.4.1, p. 385. On functions, pass from level i to j by
iterating substitution of the transition series. Used for [p] and for X^p. -/
@[expose] def towerTransition (f : PowerSeries V) (i j : ℕ) (_ : i ≤ j) :
    PowerSeries V → PowerSeries V := (fun y : PowerSeries V ↦ y.subst f)^[j - i]

/-- Paper: Complete IV.1.4.1, p. 385. The union of the finite stages before completion. -/
def DiscUnion (f : PowerSeries V) :=
  Ring.DirectLimit (fun _ : ℕ ↦ PowerSeries V) (towerTransition f)

instance instCommRingDiscUnion (f : PowerSeries V) : CommRing (DiscUnion f) :=
  inferInstanceAs (CommRing (Ring.DirectLimit (fun _ : ℕ ↦ PowerSeries V) (towerTransition f)))

/-- The inclusion of a finite stage in the colimit. -/
def discStage (f : PowerSeries V) (i : ℕ) : PowerSeries V →+* DiscUnion f :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ PowerSeries V) (towerTransition f) i

/-- Paper: Complete IV.1.4.1, p. 385. The ideal of definition uses the initial
coordinate as well as the uniformizer. -/
@[expose] def discIdeal (π : V) (f : PowerSeries V) : Ideal (DiscUnion f) :=
  Ideal.span {discStage f 0 (PowerSeries.C π), discStage f 0 PowerSeries.X}

/-- Paper: Complete (IV.1.4.1.1), p. 385. The adic completion of the direct limit
on functions. Taking f = X^p gives the completed fractional power series ring. -/
@[expose] def CompletedTower (π : V) (f : PowerSeries V) :=
  AdicCompletion (discIdeal π f) (DiscUnion f)

instance instCommRingCompletedTower (π : V) (f : PowerSeries V) : CommRing (CompletedTower π f) :=
  inferInstanceAs (CommRing (AdicCompletion (discIdeal π f) (DiscUnion f)))

/-- Paper: Complete IV.1.4.1, p. 385. The stage maps into the completed tower. -/
def towerStage (π : V) (f : PowerSeries V) (i : ℕ) : PowerSeries V →+* CompletedTower π f :=
  (algebraMap (DiscUnion f) (AdicCompletion (discIdeal π f) (DiscUnion f))).comp (discStage f i)

/-- Paper: Complete IV.1.4.1, p. 385. Consecutive stages are identified by
the transition series, also after completion. -/
theorem towerStage_succ (π : V) (f : PowerSeries V) (i : ℕ) (y : PowerSeries V) :
    towerStage π f (i + 1) (y.subst f) = towerStage π f i y := by
  have h : discStage f (i + 1) (towerTransition f i (i + 1) (Nat.le_succ i) y) =
      discStage f i y := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ PowerSeries V)
        (f := towerTransition f) (Nat.le_succ i) y
  rw [towerTransition, Nat.add_sub_cancel_left, Function.iterate_one] at h
  exact congrArg (algebraMap (DiscUnion f) (AdicCompletion (discIdeal π f) (DiscUnion f))) h

/-- The ideal defining continuity of maps out of the completed ring. -/
@[expose] def towerIdeal (π : V) (f : PowerSeries V) : Ideal (CompletedTower π f) :=
  Ideal.span {towerStage π f 0 (PowerSeries.C π), towerStage π f 0 PowerSeries.X}

section CofinalityHelpers

private theorem chart_discStage_succ {V : Type*} [CommRing V]
    (f : PowerSeries V) (i : ℕ) (y : PowerSeries V) :
    discStage f (i + 1) (y.subst f) = discStage f i y := by
  have h : discStage f (i + 1) (towerTransition f i (i + 1) (Nat.le_succ i) y) =
      discStage f i y := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ PowerSeries V)
        (f := towerTransition f) (Nat.le_succ i) y
  rwa [towerTransition, Nat.add_sub_cancel_left, Function.iterate_one] at h

private theorem chart_discStage_const {V : Type*} [CommRing V] (f : PowerSeries V) (b : V)
    (j : ℕ) : discStage f j (PowerSeries.C b) = discStage f 0 (PowerSeries.C b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := chart_discStage_succ f j (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem chart_radical_stages {V : Type*} [CommRing V] (π : V) (f : PowerSeries V)
    (hf : f.constantCoeff = 0) (d : ℕ) (hd : 0 < d) (u : PowerSeries V) (hu : IsUnit u)
    (hred : (f - PowerSeries.X ^ d * u) ∈ Ideal.span {PowerSeries.C π})
    (I : Ideal (DiscUnion f)) (hπ : discStage f 0 (PowerSeries.C π) ∈ I.radical) (i : ℕ) :
    discStage f i PowerSeries.X ∈ I.radical ↔ discStage f 0 PowerSeries.X ∈ I.radical := by
  induction i with
  | zero => rfl
  | succ j ih =>
    refine Iff.trans ?_ ih
    have hx : discStage f (j + 1) f = discStage f j PowerSeries.X := by
      simpa only [PowerSeries.subst_X (.of_constantCoeff_zero' hf)] using
        (chart_discStage_succ f j PowerSeries.X)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hred
    have hdiff := congrArg (discStage f (j + 1)) hz
    rw [map_mul, chart_discStage_const, map_sub, hx, map_mul, map_pow] at hdiff
    have hm : discStage f j PowerSeries.X -
        discStage f (j + 1) PowerSeries.X ^ d * discStage f (j + 1) u ∈ I.radical := by
      rw [hdiff]
      exact I.radical.mul_mem_right _ hπ
    constructor
    · intro hi
      have hpow := I.radical.mul_mem_right (discStage f (j + 1) u)
        (I.radical.pow_mem_of_mem hi d hd)
      exact (I.radical.sub_mem_iff_left hpow).mp hm
    · intro hi
      have hmul := (I.radical.sub_mem_iff_right hi).mp hm
      exact Ideal.mem_radical_of_pow_mem
        ((I.radical.mul_unit_mem_iff_mem (hu.map (discStage f (j + 1)))).mp hmul)

end CofinalityHelpers

/-- Paper: Complete IV.1.4.1, p. 385. Modulo each π^a the powers of the initial
and any fixed division coordinate are cofinal in the uncompleted union. -/
theorem discStage_cofinal (π : V) (f : PowerSeries V) (hf : f.constantCoeff = 0)
    (d : ℕ) (hd : 0 < d) (u : PowerSeries V) (hu : IsUnit u)
    (hred : (f - PowerSeries.X ^ d * u) ∈ Ideal.span {PowerSeries.C π})
    (i a n : ℕ) :
    let x := fun j ↦ discStage f j PowerSeries.X
    let b := discStage f 0 (PowerSeries.C π) ^ a
    ∃ m : ℕ, x i ^ m ∈ Ideal.span {b, x 0 ^ n} ∧ x 0 ^ m ∈ Ideal.span {b, x i ^ n} := by
  intro x b
  let I : Ideal (DiscUnion f) := Ideal.span {b, x 0 ^ n}
  let J : Ideal (DiscUnion f) := Ideal.span {b, x i ^ n}
  have rad (j : ℕ) :
      discStage f 0 (PowerSeries.C π) ∈ (Ideal.span {b, x j ^ n}).radical ∧
        x j ∈ (Ideal.span {b, x j ^ n}).radical :=
    ⟨⟨a, Ideal.subset_span (Set.mem_insert _ _)⟩,
      ⟨n, Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  obtain ⟨m₁, hm₁⟩ := (chart_radical_stages π f hf d hd u hu hred I (rad 0).1 i).mpr (rad 0).2
  obtain ⟨m₂, hm₂⟩ := (chart_radical_stages π f hf d hd u hu hred J (rad i).1 i).mp (rad i).2
  refine ⟨m₁ + m₂, ?_, ?_⟩
  · rw [pow_add]
    exact I.mul_mem_right _ hm₁
  · rw [pow_add]
    exact J.mul_mem_left _ hm₂

end Completion

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable (v : ChartPlace H)

/-- Paper: Complete IV.1.4.1, p. 385. Multiplication by p in the given model,
with coefficients carried to V. -/
@[expose] def divisionStep (M : IntegralModel c) :=
  localDiscMap v.w (M.action.act (v.p : 𝓞 F)).toPowerSeries

/-- Paper: Complete IV.1.4.1, p. 385. Prime-to-p positive integers act
by invertible substitutions over V. -/
theorem primeToP_substitution (M : IntegralModel c) (n : ℕ+) (hn : Nat.Coprime n v.p) :
    let f := localDiscMap v.w (M.action.act (n : 𝓞 F)).toPowerSeries
    Function.Bijective (fun y : PowerSeries (v.w.adicCompletionIntegers H) ↦ y.subst f) := by
  let V := v.w.adicCompletionIntegers H
  intro f
  have hchar : residueChar v.w = v.p := by
    have hp : (v.p : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr v.above
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v.w) v.prime).mp
      ((CharP.cast_eq_zero_iff _ (residueChar v.w) v.p).mp hp)
  have hnw : (n : 𝓞 H) ∉ v.w.asIdeal := by
    intro h
    have hz := (Ideal.Quotient.eq_zero_iff_mem (I := v.w.asIdeal)).mpr h
    rw [map_natCast] at hz
    have hd := (CharP.cast_eq_zero_iff _ (residueChar v.w) (n : ℕ)).mp hz
    rw [hchar] at hd
    exact v.prime.ne_one (Nat.dvd_one.mp (hn.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
  have h0 : f.constantCoeff = 0 := by
    dsimp only [f, localDiscMap]
    rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
  have h1 : IsUnit (PowerSeries.coeff 1 f) := by
    dsimp only [f, localDiscMap]
    rw [PowerSeries.coeff_map, M.action.coeff_one_act, map_natCast]
    exact (v.w.isUnit_algebraMap_adicCompletionIntegers_iff (K := H) (n : 𝓞 H)).mpr hnw
  let inv := f.substInvOfIsUnit h1
  have hf := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hi : PowerSeries.HasSubst inv := PowerSeries.HasSubst.substInvOfIsUnit f h1
  refine ⟨Function.LeftInverse.injective (g := fun y : PowerSeries V ↦ y.subst inv) ?_,
    Function.RightInverse.surjective (g := fun y : PowerSeries V ↦ y.subst inv) ?_⟩
  · intro y
    dsimp only
    rw [PowerSeries.subst_comp_subst_apply hf hi, f.subst_substInvOfIsUnit_right h0 h1,
      PowerSeries.X_subst]
  · intro y
    dsimp only
    rw [PowerSeries.subst_comp_subst_apply hi hf, f.subst_substInvOfIsUnit_left h0 h1,
      PowerSeries.X_subst]

section HeightHelpers

open scoped nonZeroDivisors

private theorem chart_residueChar (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) : residueChar q = v.p := by
  let := s.liesOver
  have hp : (v.p : 𝓞 F) ∈ q.asIdeal := by
    rw [Ideal.over_def v.w.asIdeal q.asIdeal, Ideal.under, Ideal.mem_comap, map_natCast]
    exact v.above
  have hz : (v.p : 𝓞 F ⧸ q.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk q.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime q) v.prime).mp
    ((CharP.cast_eq_zero_iff _ (residueChar q) v.p).mp hz)

private theorem chart_idealHom_linear (M : IntegralModel c) (a : (Ideal (𝓞 F))⁰) :
    PowerSeries.coeff 1 (M.idealHom a).toPowerSeries = idealPrincipalizer c a := by
  apply RingOfIntegers.coe_injective (K := H)
  have hz : (((idealPrincipalizer c a : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  rw [← PowerSeries.coeff_map (algebraMap (𝓞 H) H), M.idealHom_map, isogenySeries,
    PowerSeries.coeff_one_subst hz, PowerSeries.coeff_one_substInvOfIsUnit, PowerSeries.coeff_smul,
    idealLog_linear, smul_eq_mul, mul_one]
  have hu : (((idealLog_coeff_one c (g.sigma a)) ▸ isUnit_one :
      IsUnit (PowerSeries.coeff 1 ((idealLog c).map (g.sigma a).toRingHom))).unit : Hˣ) = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec, idealLog_coeff_one, Units.val_one]
  rw [hu, inv_one, Units.val_one, map_one, one_mul]

private theorem chart_principal_action (M : IntegralModel c) (I : (Ideal (𝓞 F))⁰)
    (x : 𝓞 F) (hI : I.val = Ideal.span {x}) :
    ∃ ε : (𝓞 F)ˣ, (M.idealHom I).toPowerSeries = (M.action.act (ε * x)).toPowerSeries := by
  let := g.abelian
  have hcl : ClassGroup.mk0 I = 1 :=
    (ClassGroup.mk0_eq_one_iff I.property).mpr ⟨⟨x, hI⟩⟩
  have hσ : g.sigma I = 1 := by rw [Ground.sigma, hcl, map_one]
  have hfix (σ : Gal(H/F)) :
      RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c I) = idealPrincipalizer c I := by
    obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective (g.artin.symm σ)
    have hσJ : g.sigma J = σ := by rw [Ground.sigma, hJ, MulEquiv.apply_symm_apply]
    have h1 := idealPrincipalizer_mul c I J
    have h2 := idealPrincipalizer_mul c J I
    rw [mul_comm I J, h2, hσ, hσJ] at h1
    exact mul_left_cancel₀ (idealPrincipalizer_ne_zero c J)
      (h1.trans (mul_comm (idealPrincipalizer c I) (idealPrincipalizer c J)))
  obtain ⟨y, hy⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (idealPrincipalizer c I : H)).mpr
      (fun σ ↦ congrArg Subtype.val (hfix σ))
  have hyint : IsIntegral ℤ y := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := H)).mp
    rw [hy]
    exact (idealPrincipalizer c I).isIntegral_coe
  let a : 𝓞 F := ⟨y, hyint⟩
  have ha : algebraMap (𝓞 F) (𝓞 H) a = idealPrincipalizer c I := RingOfIntegers.ext hy
  have hspan : Ideal.span {a} = Ideal.span {x} := by
    have hm : (Ideal.span {a}).map (algebraMap (𝓞 F) (𝓞 H)) =
        (Ideal.span {x}).map (algebraMap (𝓞 F) (𝓞 H)) := by
      rw [Ideal.map_span, Set.image_singleton, ha, idealPrincipalizer_generates, hI]
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 H) (Ideal.span {a}), hm,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨ε⁻¹, ?_⟩
  have heq : a = (↑ε⁻¹ : 𝓞 F) * x := by
    calc
      a = ((↑ε⁻¹ : 𝓞 F) * ε) * a := by rw [Units.inv_mul, one_mul]
      _ = (↑ε⁻¹ : 𝓞 F) * x := by rw [mul_assoc, mul_comm (↑ε : 𝓞 F) a, hε]
  rw [← heq]
  apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective (K := H))
  rw [M.idealHom_map, M.action_map, isogenySeries, scalarSeries, ← ha]
  have hm : (idealLog c).map (g.sigma I).toRingHom = idealLog c := by
    rw [hσ]
    exact congrFun (show (PowerSeries.map (RingHom.id H) : PowerSeries H → PowerSeries H) = id
      from PowerSeries.map_id) _
  have hinv (P : PowerSeries H) (hP : P = idealLog c) (h : IsUnit (PowerSeries.coeff 1 P)) :
      P.substInvOfIsUnit h = (idealLog c).substInvOfIsUnit (idealLog_linear c ▸ isUnit_one) := by
    subst P
    rfl
  exact congrArg (fun P : PowerSeries H ↦ P.subst ((algebraMap (𝓞 F) H) a • idealLog c))
    (hinv _ hm _)

private theorem chart_twisted_unit (M : IntegralModel c) (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) (J : (Ideal (𝓞 F))⁰) (hJ : ¬ J.val ≤ q.asIdeal)
    (σ : Gal(H/F)) :
    IsUnit (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)
      (PowerSeries.coeff 1 ((M.idealHom J).toPowerSeries.map
        (RingOfIntegers.mapAlgEquiv σ).toRingHom))) := by
  let := s.liesOver
  let τ := (RingOfIntegers.mapAlgEquiv σ).toRingHom
  have hτ : τ.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext (RingOfIntegers.mapAlgEquiv σ).commutes
  have hspan : Ideal.span {τ (idealPrincipalizer c J)} =
      J.val.map (algebraMap (𝓞 F) (𝓞 H)) := by
    simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hτ] using
      congrArg (Ideal.map τ) (idealPrincipalizer_generates c J)
  rw [PowerSeries.coeff_map, chart_idealHom_linear M J]
  apply (v.w.isUnit_algebraMap_adicCompletionIntegers_iff _).mpr
  intro h
  apply hJ
  rw [Ideal.over_def v.w.asIdeal q.asIdeal, ← Ideal.map_le_iff_le_comap, ← hspan,
    Ideal.span_singleton_le_iff_mem]
  exact h

private theorem chart_iterated_reduce (M : IntegralModel c) (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) (ϖ : q.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (e : ℕ) :
    (localDiscMap v.w (M.idealHom (primeIdeal q ^ e)).toPowerSeries).map
        (IsLocalRing.residue _) = PowerSeries.X ^ (q.asIdeal.absNorm ^ e) := by
  let V := v.w.adicCompletionIntegers H
  let r := IsLocalRing.residue V
  let Q := q.asIdeal.absNorm
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal q))
  have hfac j : (M.localDivisionFactor q v.w (j + 1)).map r =
      PowerSeries.X ^ (Q ^ j * (Q - 1)) := by
    have h := M.localDivisionFactor_mod_uniformizer s ϖ hϖ j
    rwa [localUniformizer_span_eq_maximalIdeal s ϖ hϖ] at h
  have hmul j := congrArg (fun P ↦ (localDiscMap v.w P).map r)
    (M.iteratedIsogeny_mul_divisionFactor q j)
  rw [← M.iteratedIsogeny_eq_idealHom]
  induction e with
  | zero =>
    rw [IntegralModel.iteratedIsogeny, localDiscMap, PowerSeries.map_X, PowerSeries.map_X,
      pow_zero, pow_one]
  | succ j ih =>
    rw [← hmul j, map_mul, map_mul, ih, ← IntegralModel.localDivisionFactor, hfac,
      ← pow_add, pow_succ]
    congr 1
    calc
      Q ^ j + Q ^ j * (Q - 1) = Q ^ j * ((Q - 1) + 1) := by rw [Nat.mul_succ, add_comm]
      _ = Q ^ j * Q := by rw [Nat.sub_add_cancel hQ]

private theorem chart_prime_factors (M : IntegralModel c) (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) :
    ∃ J : (Ideal (𝓞 F))⁰, ¬ J.val ≤ q.asIdeal ∧ ∃ ε : (𝓞 F)ˣ,
      (M.idealHom (primeIdeal q ^ q.asIdeal.ramificationIdx ℤ * J)).toPowerSeries =
        (M.action.act (ε * (v.p : 𝓞 F))).toPowerSeries := by
  let P := Ideal.span {(v.p : 𝓞 F)}
  let e := q.asIdeal.ramificationIdx ℤ
  have hP : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  let I : (Ideal (𝓞 F))⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP⟩
  have hp := chart_residueChar v q s
  have he : e = multiplicity q.asIdeal P := by
    dsimp only [e]
    rw [ramificationIdx_eq_multiplicity_residueChar, hp]
  have hd : q.asIdeal ^ e ∣ P := by rw [he]; exact pow_multiplicity_dvd q.asIdeal P
  obtain ⟨J, hJ⟩ := hd
  have hJne : J ≠ ⊥ := fun h ↦ hP (by rw [hJ, h, Ideal.mul_bot])
  have hJq : ¬ J ≤ q.asIdeal := by
    intro h
    have hm := FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime q) hP
    have hlt : multiplicity q.asIdeal P < e + 1 := by rw [← he]; exact Nat.lt_succ_self e
    apply hm.not_pow_dvd_of_multiplicity_lt hlt
    rw [Ideal.dvd_iff_le, pow_succ, hJ]
    exact Ideal.mul_mono_right h
  let J₀ : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJne⟩
  let I₀ := primeIdeal q ^ e
  have hIJ : I = I₀ * J₀ := by
    apply Subtype.ext
    simpa only [I, I₀, J₀, Submonoid.coe_mul, SubmonoidClass.coe_pow, primeIdeal] using hJ
  obtain ⟨ε, hε⟩ := chart_principal_action M I (v.p : 𝓞 F) rfl
  rw [hIJ] at hε
  exact ⟨J₀, hJq, ε, hε⟩

private theorem chart_map_subst {R S : Type*} [CommRing R] [CommRing S]
    (r : R →+* S) {P : PowerSeries R} (hP : P.constantCoeff = 0) (Q : PowerSeries R) :
    PowerSeries.map r (Q.subst P) = (Q.map r).subst (P.map r) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hP) Q

-- Remove the q-primary isogeny first. The complementary isogeny is twisted by
-- its Artin automorphism, which preserves the extended ideal of the complement.
private theorem chart_prime_composition (M : IntegralModel c) (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) :
    ∃ U : PowerSeries (𝓞 H), U.constantCoeff = 0 ∧
      IsUnit (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) (PowerSeries.coeff 1 U)) ∧
      (M.action.act (v.p : 𝓞 F)).toPowerSeries =
        U.subst (M.idealHom (primeIdeal q ^ q.asIdeal.ramificationIdx ℤ)).toPowerSeries := by
  let V := v.w.adicCompletionIntegers H
  let e := q.asIdeal.ramificationIdx ℤ
  let I₀ := primeIdeal q ^ e
  obtain ⟨J₀, hJq, ε, hε⟩ := chart_prime_factors v M q s
  let σ := RingOfIntegers.mapAlgEquiv (g.sigma I₀)
  let A : PowerSeries (𝓞 H) := (M.action.act (↑ε⁻¹ : 𝓞 F)).toPowerSeries
  let B : PowerSeries (𝓞 H) := (M.idealHom J₀).toPowerSeries.map σ.toRingHom
  let C : PowerSeries (𝓞 H) := (M.idealHom I₀).toPowerSeries
  have hC : C.constantCoeff = 0 := (M.idealHom I₀).zero_constantCoeff
  have hB : B.constantCoeff = 0 := by
    dsimp only [B]
    rw [PowerSeries.constantCoeff_map, (M.idealHom J₀).zero_constantCoeff, map_zero]
  have hmul : (M.action.act (v.p : 𝓞 F)).toPowerSeries =
      PowerSeries.subst C (A.subst B : PowerSeries (𝓞 H)) := by
    calc
      _ = A.subst (M.idealHom (I₀ * J₀)).toPowerSeries := by
        dsimp only [A]
        rw [hε, ← M.action.act_mul_toPowerSeries, ← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by
        rw [M.idealHom_mul]
        exact (PowerSeries.subst_comp_subst_apply
          (.of_constantCoeff_zero' hB) (.of_constantCoeff_zero' hC) A).symm
  refine ⟨A.subst B, ?_, ?_, hmul⟩
  · rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hB, Algebra.algebraMap_self_apply]
    exact (M.action.act _).zero_constantCoeff
  · rw [PowerSeries.coeff_one_subst hB, Algebra.algebraMap_self_apply, map_mul]
    refine IsUnit.mul ?_ (chart_twisted_unit v M q s J₀ hJq (g.sigma I₀))
    dsimp only [A]
    rw [M.action.coeff_one_act]
    exact ((ε⁻¹).isUnit.map (algebraMap (𝓞 F) (𝓞 H))).map (algebraMap (𝓞 H) V)

end HeightHelpers

/-- Paper: Complete IV.1.4.1, p. 385. Reduction of [p] is a positive power of
Frobenius followed by an invertible coordinate change. The exponent is Q^e at
the place below w, using III.4.1.1 for the local division factors. -/
theorem divisionStep_height (M : IntegralModel c) (q : HeightOneSpectrum (𝓞 F))
    (s : LocalGround g q v.w) (ϖ : q.adicCompletionIntegers F) (hϖ : Irreducible ϖ) :
    let k := IsLocalRing.ResidueField (v.w.adicCompletionIntegers H)
    ∃ (r : ℕ) (u : PowerSeries k), 0 < r ∧
      v.p ^ r = q.asIdeal.absNorm ^ (q.asIdeal.ramificationIdx ℤ) ∧
      u.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      (divisionStep v M).map (IsLocalRing.residue _) =
        u.subst (PowerSeries.X ^ (v.p ^ r) : PowerSeries k) := by
  let V := v.w.adicCompletionIntegers H
  let r := IsLocalRing.residue V
  let e := q.asIdeal.ramificationIdx ℤ
  let f := q.asIdeal.inertiaDeg ℤ
  obtain ⟨U, hU, hU₁, hmul⟩ := chart_prime_composition v M q s
  have hp := chart_residueChar v q s
  let C := (M.idealHom (primeIdeal q ^ e)).toPowerSeries
  have hC : C.constantCoeff = 0 := (M.idealHom _).zero_constantCoeff
  let D := (localDiscMap v.w U).map r
  refine ⟨f * e, D, mul_pos (q.asIdeal.inertiaDeg_pos ℤ) (q.asIdeal.ramificationIdx_pos ℤ),
    ?_, ?_, ?_, ?_⟩
  · rw [absNorm_eq_residueChar_pow_inertiaDeg, hp, pow_mul]
  · dsimp only [D, localDiscMap]
    rw [PowerSeries.constantCoeff_map, PowerSeries.constantCoeff_map, hU, map_zero, map_zero]
  · dsimp only [D, localDiscMap]
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact hU₁.map r
  · have h := chart_iterated_reduce v M q s ϖ hϖ e
    rw [absNorm_eq_residueChar_pow_inertiaDeg, hp, ← pow_mul] at h
    have hC' : (localDiscMap v.w C).constantCoeff = 0 := by
      rw [localDiscMap, PowerSeries.constantCoeff_map, hC, map_zero]
    have hred : (localDiscMap v.w C).map r = PowerSeries.X ^ (v.p ^ (f * e)) := h
    rw [divisionStep, hmul, ← hred, ← chart_map_subst r hC' (localDiscMap v.w U)]
    exact congrArg (PowerSeries.map r) (chart_map_subst (algebraMap (𝓞 H) V) hC _)

/-- Paper: Complete (IV.1.4.1.1), p. 385. An augmented V-isomorphism from the
completed tower with transition t ↦ t^p onto the completed [p]-tower. -/
structure TowerParameter (M : IntegralModel c) where
  equiv : CompletedTower v.π (PowerSeries.X ^ v.p) ≃+* CompletedTower v.π (divisionStep v M)
  constants : ∀ b, equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b)) =
    towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)
  mod_pi : equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X) -
    towerStage v.π (divisionStep v M) 0 PowerSeries.X ∈
      Ideal.span {towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)}
  aug : CompletedTower v.π (divisionStep v M) →+* v.w.adicCompletionIntegers H
  aug_division : ∀ n f, aug (towerStage v.π (divisionStep v M) n f) = f.constantCoeff
  aug_roots : ∀ n f, aug (equiv (towerStage v.π (PowerSeries.X ^ v.p) n f)) = f.constantCoeff

section ParameterPreparations

private theorem chart_division_zeroCoeff (v : ChartPlace H) (M : IntegralModel c) :
    (divisionStep v M).constantCoeff = 0 := by
  rw [divisionStep, localDiscMap, PowerSeries.constantCoeff_map,
    (M.action.act _).zero_constantCoeff, map_zero]

private theorem chart_towerIdeal_map {V : Type*} [CommRing V] (π : V) (f : PowerSeries V) :
    (discIdeal π f).map (algebraMap (DiscUnion f) (AdicCompletion (discIdeal π f) (DiscUnion f))) =
      towerIdeal π f := by
  let A := DiscUnion f
  let I := discIdeal π f
  let C := AdicCompletion I A
  let m := algebraMap A C
  have hI : I.map m = towerIdeal π f := by
    dsimp only [I, discIdeal, towerIdeal]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  exact hI

private theorem chart_subst_hom {V : Type*} [CommRing V] {f : PowerSeries V}
    (hf : PowerSeries.HasSubst f) :
    ∃ σ : PowerSeries V →+* PowerSeries V, ∀ P, σ P = P.subst f :=
  ⟨(PowerSeries.substAlgHom (R := V) hf).toRingHom,
    fun P ↦ congrFun (PowerSeries.coe_substAlgHom (R := V) hf) P⟩

private theorem chart_disc_lift {V S : Type*} [CommRing V] [CommRing S]
    (f : PowerSeries V) (E : ℕ → PowerSeries V →+* S)
    (hs : ∀ i (P : PowerSeries V), E (i + 1) (P.subst f) = E i P) :
    ∃ e : DiscUnion f →+* S, ∀ i P, e (discStage f i P) = E i P := by
  have hc (i k : ℕ) (hik : i ≤ k) (P : PowerSeries V) :
      E k (towerTransition f i k hik P) = E i P := by
    induction k, hik using Nat.le_induction with
    | base => rw [towerTransition, Nat.sub_self, Function.iterate_zero_apply]
    | succ k hik ih =>
      rw [towerTransition, Nat.succ_sub hik, Function.iterate_succ_apply', hs]
      exact ih
  exact ⟨Ring.DirectLimit.lift _ _ _ E hc, fun _ _ ↦ Ring.DirectLimit.lift_of _ _ _ _ _⟩

private theorem chart_division_height (v : ChartPlace H) (M : IntegralModel c) :
    ∃ (n : ℕ) (u : PowerSeries (IsLocalRing.ResidueField (v.w.adicCompletionIntegers H))),
      0 < n ∧ u.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      (divisionStep v M).map (IsLocalRing.residue _) =
        u.subst (PowerSeries.X ^ (v.p ^ n) :
          PowerSeries (IsLocalRing.ResidueField (v.w.adicCompletionIntegers H))) := by
  let q : HeightOneSpectrum (𝓞 F) :=
    ⟨v.w.asIdeal.under (𝓞 F), Ideal.IsPrime.under (𝓞 F) v.w.asIdeal,
      Ideal.under_ne_bot (𝓞 F) v.w.ne_bot⟩
  let s := (localGround_nonempty g (v := q) (w := v.w) (Ideal.over_under v.w.asIdeal)).some
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (q.adicCompletionIntegers F)
  obtain ⟨n, u, hn, _, hu₀, hu₁, he⟩ := divisionStep_height v M q s ϖ hϖ
  exact ⟨n, u, hn, hu₀, hu₁, he⟩

end ParameterPreparations

section DiscUnionMaps

variable {V S : Type*} [CommRing V] [CommRing S]

/-- Applying one transition before the next stage gives the original stage map. -/
theorem discStage_succ (f : PowerSeries V) (i : ℕ) (P : PowerSeries V) :
    discStage f (i + 1) (P.subst f) = discStage f i P :=
  chart_discStage_succ f i P

/-- A family compatible with consecutive substitutions lifts to the union, with
the prescribed value on every finite stage. -/
theorem DiscUnion.exists_lift (f : PowerSeries V) (E : ℕ → PowerSeries V →+* S)
    (hs : ∀ i (P : PowerSeries V), E (i + 1) (P.subst f) = E i P) :
    ∃ e : DiscUnion f →+* S, ∀ i P, e (discStage f i P) = E i P :=
  chart_disc_lift f E hs

/-- Ring maps out of the union are determined by their values on the finite stages. -/
theorem DiscUnion.hom_ext {f : PowerSeries V} {φ ψ : DiscUnion f →+* S}
    (h : ∀ i P, φ (discStage f i P) = ψ (discStage f i P)) : φ = ψ :=
  Ring.DirectLimit.hom_ext (G := fun _ : ℕ ↦ PowerSeries V) (f := towerTransition f)
    S (g₁ := φ) (g₂ := ψ) (fun i ↦ RingHom.ext (h i))

/-- A completed stage map is the corresponding finite stage followed by completion. -/
theorem towerStage_apply (π : V) (f : PowerSeries V) (i : ℕ) (P : PowerSeries V) :
    towerStage π f i P = AdicCompletion.of (discIdeal π f) (DiscUnion f) (discStage f i P) :=
  AdicCompletion.algebraMap_apply (discIdeal π f) (discStage f i P)

end DiscUnionMaps

section ParameterLifting

-- A transition whose reduction consists of d-th powers improves congruences by one
-- order. This applies to both directions of the comparison, with d = p^r.
variable {A R : Type*} [CommRing A] [CommRing R]

private theorem chart_contract (D : A →+* A) (a : A) (d : ℕ)
    (hD : ∀ x, ∃ y, a ∣ D x - y ^ d)
    (J : Ideal R) (hd : (d : R) ∈ J) (g h : A →+* R) (ha : g a = h a) (hg : g a ∈ J)
    (n : ℕ) (he : ∀ x, g x - h x ∈ J ^ (n + 1)) (x : A) :
    g (D x) - h (D x) ∈ J ^ (n + 1 + 1) := by
  obtain ⟨y, z, hz⟩ := hD x
  have hy : g y ^ d - h y ^ d ∈ J ^ (n + 1 + 1) := by
    rw [← geom_sum₂_mul, pow_succ']
    refine Ideal.mul_mem_mul ?_ (he y)
    have eq := Ideal.Quotient.eq.mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) (he y) :
      g y - h y ∈ J)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    simp only [map_mul, map_pow, eq]
    rw [geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem.mpr hd, zero_mul]
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    ← ha, add_sub_add_comm, ← mul_sub]
  refine Ideal.add_mem _ ?_ hy
  rw [pow_succ']
  exact Ideal.mul_mem_mul hg (he z)

private theorem chart_limit (J : Ideal R) [IsAdicComplete J R] (E : ℕ → A →+* R)
    (h : ∀ n x, E (n + 1) x - E n x ∈ J ^ (n + 1)) :
    ∃ e : A →+* R, ∀ n x, e x - E n x ∈ J ^ (n + 1) := by
  let G (n : ℕ) := (Ideal.Quotient.mk (J ^ n)).comp (E n)
  have hc {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorPow J hmn).comp (G n) = G m := by
    apply RingHom.ext
    intro x
    suffices E n x - E m x ∈ J ^ m from Ideal.Quotient.eq.mpr this
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ k hmk ih =>
      rw [← sub_add_sub_cancel (E (k + 1) x) (E k x) (E m x)]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le.step hmk) (h k x)) ih
  refine ⟨IsAdicComplete.liftRingHom J G hc, fun n x ↦ ?_⟩
  apply Ideal.Quotient.eq.mp
  rw [IsAdicComplete.mk_liftRingHom]
  exact Ideal.Quotient.eq.mpr (h n x)

-- Precompose at the next stage repeatedly. The n-th approximation is
-- E_(i+n) ∘ D^n, and consecutive approximations agree modulo J^(n+1).
private theorem chart_correct (D : A →+* A) (a : A) (da : D a = a) (d : ℕ)
    (hD : ∀ x, ∃ y, a ∣ D x - y ^ d)
    (J : Ideal R) [IsAdicComplete J R] (hd : (d : R) ∈ J)
    (E : ℕ → A →+* R) (ha : ∀ i, E i a = E 0 a) (ha' : E 0 a ∈ J)
    (hc : ∀ i x, E (i + 1) (D x) - E i x ∈ J) :
    ∃ e : ℕ → A →+* R, (∀ i x, e (i + 1) (D x) = e i x) ∧
      (∀ i x, e i x - E i x ∈ J) ∧
      ∀ x, D x = x → (∀ i, E i x = E 0 x) → e 0 x = E 0 x := by
  let T := fun (G : ℕ → A →+* R) (i : ℕ) ↦ (G (i + 1)).comp D
  let B := fun n ↦ T^[n] E
  have step n i x : B (n + 1) i x = B n (i + 1) (D x) := by
    rw [show B (n + 1) = T (B n) from Function.iterate_succ_apply' T n E]
    rfl
  have fixed (x : A) (hx : D x = x) (he : ∀ i, E i x = E 0 x) (n i : ℕ) :
      B n i x = E 0 x := by
    induction n generalizing i with
    | zero => exact he i
    | succ n ih => rw [step, hx, ih]
  have close (n i : ℕ) (x : A) : B (n + 1) i x - B n i x ∈ J ^ (n + 1) := by
    induction n generalizing i x with
    | zero => rw [pow_one, step]; exact hc i x
    | succ n ih =>
      rw [step (n + 1), step n i]
      exact chart_contract D a d hD J hd _ _
        ((fixed a da ha (n + 1) _).trans (fixed a da ha n _).symm)
        (by rw [fixed a da ha]; exact ha') n (ih (i + 1)) x
  choose e he using fun i ↦ chart_limit J (fun n ↦ B n i) (fun n ↦ close n i)
  refine ⟨e, fun i ↦ ?_, fun i x ↦ Ideal.pow_le_self (Nat.succ_ne_zero 0) (he i 0 x),
    fun x hx h ↦ ?_⟩
  · refine funext_iff.mp (IsHausdorff.funext' J (f := fun x ↦ e (i + 1) (D x)) (g := e i) ?_)
    intro n x
    apply Ideal.Quotient.eq.mpr
    have h := he i (n + 1) x
    rw [step] at h
    simpa only [sub_sub_sub_cancel_right] using (J ^ n).sub_mem
      (Ideal.pow_le_pow_right (Nat.le_succ n) (he (i + 1) n (D x)))
      (Ideal.pow_le_pow_right (by omega : n ≤ n + 1 + 1) h)
  · refine congrFun (IsHausdorff.funext' J (f := fun _ : Unit ↦ e 0 x)
      (g := fun _ ↦ E 0 x) ?_) ()
    intro n _
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ n)
      (by rw [← fixed x hx h n 0]; exact he 0 n x))

private theorem chart_unique (D : A →+* A) (a : A) (d : ℕ)
    (hD : ∀ x, ∃ y, a ∣ D x - y ^ d)
    (J : Ideal R) [IsAdicComplete J R] (hd : (d : R) ∈ J)
    (g h : ℕ → A →+* R) (hg : ∀ i x, g (i + 1) (D x) = g i x)
    (hh : ∀ i x, h (i + 1) (D x) = h i x)
    (ha : ∀ i, g i a = h i a) (hm : ∀ i, g i a ∈ J)
    (he : ∀ i x, g i x - h i x ∈ J) (i : ℕ) : g i = h i := by
  have close (n j : ℕ) (x : A) : g j x - h j x ∈ J ^ (n + 1) := by
    induction n generalizing j x with
    | zero => rw [pow_one]; exact he j x
    | succ n ih =>
      rw [← hg j, ← hh j]
      exact chart_contract D a d hD J hd _ _ (ha _) (hm _) n (ih _) x
  apply DFunLike.coe_injective
  exact IsHausdorff.funext' J fun n x ↦ Ideal.Quotient.eq.mpr
    (Ideal.pow_le_pow_right (Nat.le_succ n) (close n i x))

end ParameterLifting

section ParameterChains

variable {V R S : Type u} [CommRing V] [CommRing R] [CommRing S]

/-- A completed tower presented on a cofinal set of stages, with its extension
property for adically complete target rings. -/
structure ChartChain (π : V) (d : ℕ) (D : PowerSeries V →+* PowerSeries V)
    (I : Ideal R) (s : ℕ → PowerSeries V →+* R) : Prop where
  complete : IsAdicComplete I R
  ideal : I = Ideal.span {s 0 (PowerSeries.C π), s 0 PowerSeries.X}
  fixC : ∀ b, D (PowerSeries.C b) = PowerSeries.C b
  aug : ∀ P, (D P).constantCoeff = P.constantCoeff
  power : ∀ P, ∃ Q, PowerSeries.C π ∣ D P - Q ^ d
  succ : ∀ i P, s (i + 1) (D P) = s i P
  const : ∀ i b, s i (PowerSeries.C b) = s 0 (PowerSeries.C b)
  extend : ∀ {T : Type u} [CommRing T] (J : Ideal T) [IsAdicComplete J T]
    (E : ℕ → PowerSeries V →+* T), (∀ i P, E (i + 1) (D P) = E i P) →
    E 0 (PowerSeries.C π) ∈ J → E 0 PowerSeries.X ∈ J →
    ∃ e : R →+* T, I ≤ J.comap e ∧ ∀ i P, e (s i P) = E i P
  rigid : ∀ e : R →+* R, I ≤ I.comap e → (∀ i P, e (s i P) = s i P) → e = RingHom.id R

private theorem chart_cofinal_lift (m : ℕ) (L D : PowerSeries V →+* PowerSeries V)
    (hD : ∀ P, D P = (⇑L)^[m + 1] P)
    (E : ℕ → PowerSeries V →+* R) (hc : ∀ i P, E (i + 1) (D P) = E i P) :
    ∃ G : ℕ → PowerSeries V →+* R, (∀ i P, G (i + 1) (L P) = G i P) ∧
      ∀ i P, G (i * (m + 1)) P = E i P := by
  have hs (k i : ℕ) (P : PowerSeries V) :
      E (i + k) ((⇑L)^[k * (m + 1)] P) = E i P := by
    induction k with
    | zero => rw [zero_mul, Function.iterate_zero_apply, add_zero]
    | succ k ih =>
      rw [← add_assoc, Nat.succ_mul, add_comm (k * (m + 1)), Function.iterate_add_apply,
        ← hD, hc, ih]
  refine ⟨fun i ↦ (E i).comp (L ^ (i * m)), fun i P ↦ ?_, fun i P ↦ ?_⟩
  · simp only [RingHom.comp_apply, RingHom.coe_pow]
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      show (i + 1) * m + 1 = m + 1 + i * m by ring,
      Function.iterate_add_apply, ← hD, hc]
  · rw [RingHom.comp_apply, RingHom.coe_pow,
      show i * (m + 1) * m = i * m * (m + 1) by ring]
    exact (congrArg (fun j ↦ E j ((⇑L)^[i * m * (m + 1)] P))
      (show i * (m + 1) = i + i * m by ring)).trans (hs (i * m) i P)

private theorem chart_stage_iterate (π : V) (f : PowerSeries V)
    (L : PowerSeries V →+* PowerSeries V) (hL : ∀ P, L P = P.subst f)
    (i k : ℕ) (P : PowerSeries V) :
    towerStage π f (i + k) ((⇑L)^[k] P) = towerStage π f i P := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, Function.iterate_succ_apply', hL, towerStage_succ, ih]

/-- Present the completed tower by a cofinal subsequence of its stages. -/
theorem chart_chain (π : V) (d m : ℕ) (f : PowerSeries V)
    (L D : PowerSeries V →+* PowerSeries V) (hL : ∀ P, L P = P.subst f)
    (hD : ∀ P, D P = (⇑L)^[m + 1] P)
    (hC : ∀ b, D (PowerSeries.C b) = PowerSeries.C b)
    (haug : ∀ P, (D P).constantCoeff = P.constantCoeff)
    (hpow : ∀ P, ∃ Q, PowerSeries.C π ∣ D P - Q ^ d) :
    ChartChain π d D (towerIdeal π f) (fun i ↦ towerStage π f (i * (m + 1))) := by
  let A := DiscUnion f
  let I := discIdeal π f
  let B := AdicCompletion I A
  let j := algebraMap A B
  have fg : I.FG := Submodule.fg_span (Set.toFinite _)
  have hi : I.map j = towerIdeal π f := chart_towerIdeal_map π f
  have hs := chart_stage_iterate π f L hL
  refine ⟨?_, by simp only [zero_mul]; rfl, hC, haug, hpow, ?_, ?_, ?_, ?_⟩
  · exact hi ▸ (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr
      (AdicCompletion.isAdicComplete fg)
  · intro i P
    rw [hD, Nat.succ_mul, hs]
  · intro i b
    rw [zero_mul]
    exact congrArg j (chart_discStage_const f b _)
  · intro T _ J _ E hc hπ hX
    obtain ⟨G, hg, he⟩ := chart_cofinal_lift m L D hD E hc
    obtain ⟨g, h⟩ := chart_disc_lift f G (fun i P ↦ by rw [← hL, hg])
    have hm : I.map g ≤ J := by
      dsimp only [I, discIdeal]
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have h0 (P) : g (discStage f 0 P) = E 0 P := by
        rw [h]; simpa only [zero_mul] using he 0 P
      rw [← h0] at hπ hX
      exact ⟨hπ, hX⟩
    refine ⟨AdicCompletion.liftOfComplete g hm, ?_, fun i P ↦ ?_⟩
    · exact hi ▸ AdicCompletion.map_le_comap_liftOfComplete g hm
    · exact (AdicCompletion.liftOfComplete_algebraMap g hm (discStage f _ P)).trans
        ((h _ P).trans (he i P))
  · intro e hm he
    have hc : IsAdicComplete I B := AdicCompletion.isAdicComplete fg
    have : IsAdicComplete (I.map j) B :=
      (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr hc
    have hm' : I.map j ≤ (I.map j).comap e := by rw [hi]; exact hm
    refine AdicCompletion.ringHom_ext (J := I.map j) fg hm' (g := e) (h := RingHom.id B)
      (fun _ h ↦ h) (RingHom.ext fun x ↦ ?_)
    obtain ⟨i, P, hP⟩ := Ring.DirectLimit.exists_of (f := towerTransition f) x
    have hx : towerStage π f (i * (m + 1)) ((⇑L)^[i * m] P) = j x := by
      rw [show i * (m + 1) = i + i * m by ring, hs]
      exact congrArg j hP
    exact (congrArg e hx.symm).trans ((he i _).trans hx)

variable {π : V} {d : ℕ} {D E : PowerSeries V →+* PowerSeries V}
    {I : Ideal R} {J : Ideal S} {s : ℕ → PowerSeries V →+* R} {t : ℕ → PowerSeries V →+* S}

private theorem ChartChain.principal (C : ChartChain π d D I s) (hd : π ∣ (d : V)) :
    let a := s 0 (PowerSeries.C π)
    let K := Ideal.span {a}
    IsAdicComplete K R ∧ K ≤ I ∧ (d : R) ∈ K := by
  intro a K
  have ha : K ≤ I := by
    rw [C.ideal]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  refine ⟨isAdicComplete_of_le_of_fg_of_isAdicComplete ha C.complete
    (Submodule.fg_span_singleton _), ha, Ideal.mem_span_singleton.mpr ?_⟩
  simpa only [map_natCast] using map_dvd (s 0) (map_dvd PowerSeries.C hd)

private theorem chart_push_dvd (e : PowerSeries V →+* R) {P Q : PowerSeries V}
    (h : PowerSeries.C π ∣ P - Q) :
    e P - e Q ∈ Ideal.span {e (PowerSeries.C π)} := by
  rw [Ideal.mem_span_singleton, ← map_sub]
  exact map_dvd e h

private theorem ChartChain.compare (C : ChartChain π d D I s) (B : ChartChain π d E J t)
    (hd : π ∣ (d : V)) (α : ℕ → PowerSeries V ≃+* PowerSeries V)
    (h0 : ∀ P, α 0 P = P) (hC : ∀ i b, α i (PowerSeries.C b) = PowerSeries.C b)
    (hα : ∀ i P, PowerSeries.C π ∣ α (i + 1) (D P) - E (α i P)) :
    ∃ e : R →+* S, I ≤ J.comap e ∧
      (∀ b, e (s 0 (PowerSeries.C b)) = t 0 (PowerSeries.C b)) ∧
      ∀ i P, e (s i P) - t i (α i P) ∈ Ideal.span {t 0 (PowerSeries.C π)} := by
  let K := Ideal.span {t 0 (PowerSeries.C π)}
  obtain ⟨hc, hK, hd'⟩ := B.principal hd
  let G := fun i ↦ (t i).comp (α i).toRingHom
  have hcst i b : G i (PowerSeries.C b) = t 0 (PowerSeries.C b) := by
    simp only [G, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC, B.const]
  have hg i P : G (i + 1) (D P) - G i P ∈ K := by
    have h := chart_push_dvd (t (i + 1)) (hα i P)
    rw [B.succ, B.const] at h
    exact h
  obtain ⟨g, hs, hmod, hfix⟩ := chart_correct D (PowerSeries.C π) (C.fixC π) d C.power K hd'
    G (fun i ↦ (hcst i π).trans (hcst 0 π).symm)
    (by rw [hcst]; exact Ideal.mem_span_singleton_self _) hg
  have hc' b : g 0 (PowerSeries.C b) = t 0 (PowerSeries.C b) :=
    (hfix _ (C.fixC b) (fun i ↦ (hcst i b).trans (hcst 0 b).symm)).trans (hcst 0 b)
  have hx : g 0 PowerSeries.X ∈ J := by
    have h := hK (hmod 0 PowerSeries.X)
    have h' : G 0 PowerSeries.X = t 0 PowerSeries.X := congrArg (t 0) (h0 _)
    rw [h'] at h
    have ht : t 0 PowerSeries.X ∈ J := by
      rw [B.ideal]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact (J.sub_mem_iff_left ht).mp h
  have := B.complete
  obtain ⟨e, hm, he⟩ := C.extend J g hs (by rw [hc']; exact hK (Ideal.mem_span_singleton_self _)) hx
  exact ⟨e, hm, fun b ↦ (he 0 _).trans (hc' b), fun i P ↦ by rw [he]; exact hmod i P⟩

private theorem ChartChain.inverse (C : ChartChain π d D I s)
    (hd : π ∣ (d : V)) (α : ℕ → PowerSeries V ≃+* PowerSeries V)
    (e : R →+* S) (b : S →+* R) (he : I ≤ J.comap e) (hb : J ≤ I.comap b)
    (ce : ∀ x, e (s 0 (PowerSeries.C x)) = t 0 (PowerSeries.C x))
    (cb : ∀ x, b (t 0 (PowerSeries.C x)) = s 0 (PowerSeries.C x))
    (me : ∀ i P, e (s i P) - t i (α i P) ∈ Ideal.span {t 0 (PowerSeries.C π)})
    (mb : ∀ i P, b (t i P) - s i ((α i).symm P) ∈ Ideal.span {s 0 (PowerSeries.C π)}) :
    b.comp e = RingHom.id R := by
  obtain ⟨hc, _, hd'⟩ := C.principal hd
  let K := Ideal.span {s 0 (PowerSeries.C π)}
  let G := fun i ↦ (b.comp e).comp (s i)
  have ha i : G i (PowerSeries.C π) = s i (PowerSeries.C π) := by
    simp only [G, RingHom.comp_apply, C.const, ce, cb]
  have hm i P : G i P - s i P ∈ K := by
    have h := Ideal.mem_map_of_mem b (me i P)
    rw [Ideal.map_span, Set.image_singleton, cb, map_sub] at h
    have h' := mb i (α i P)
    rw [RingEquiv.symm_apply_apply] at h'
    simpa only [G, RingHom.comp_apply, sub_add_sub_cancel] using K.add_mem h h'
  apply C.rigid _ (fun _ hx ↦ hb (he hx))
  intro i P
  have hu := chart_unique D (PowerSeries.C π) d C.power K hd' G s
    (fun j Q ↦ by simp only [G, RingHom.comp_apply, C.succ]) C.succ ha
    (fun j ↦ by rw [ha, C.const]; exact Ideal.mem_span_singleton_self _) hm i
  exact RingHom.congr_fun hu P

private theorem ChartChain.augmentation (C : ChartChain π d D I s)
    [IsAdicComplete (Ideal.span {π}) V] :
    ∃ a : R →+* V, ∀ i P, a (s i P) = P.constantCoeff := by
  obtain ⟨a, _, h⟩ := C.extend (Ideal.span {π}) (fun _ ↦ PowerSeries.constantCoeff)
    (fun _ ↦ C.aug)
    (by rw [PowerSeries.constantCoeff_C]; exact Ideal.mem_span_singleton_self _)
    (by rw [PowerSeries.constantCoeff_X]; exact Ideal.zero_mem _)
  exact ⟨a, h⟩

private theorem ChartChain.transport_aug (B : ChartChain π d E J t)
    [IsAdicComplete (Ideal.span {π}) V] (hd : π ∣ (d : V))
    (β : ℕ → PowerSeries V ≃+* PowerSeries V) (hβ : ∀ i P, (β i P).constantCoeff = P.constantCoeff)
    (b : S →+* R) (cb : ∀ x, b (t 0 (PowerSeries.C x)) = s 0 (PowerSeries.C x))
    (mb : ∀ i P, b (t i P) - s i (β i P) ∈ Ideal.span {s 0 (PowerSeries.C π)})
    (a : R →+* V) (ha : ∀ i P, a (s i P) = P.constantCoeff) (i : ℕ) (P : PowerSeries V) :
    a (b (t i P)) = P.constantCoeff := by
  let G := fun j ↦ (a.comp b).comp (t j)
  have h j : G j (PowerSeries.C π) = π := by
    simp only [G, RingHom.comp_apply, B.const, cb, ha, PowerSeries.constantCoeff_C]
  have hm j Q : G j Q - Q.constantCoeff ∈ Ideal.span {π} := by
    have hx := Ideal.mem_map_of_mem a (mb j Q)
    rw [Ideal.map_span, Set.image_singleton, ha, PowerSeries.constantCoeff_C, map_sub, ha, hβ] at hx
    exact hx
  have eq := chart_unique E (PowerSeries.C π) d B.power (Ideal.span {π})
    (Ideal.mem_span_singleton.mpr hd) G (fun _ ↦ PowerSeries.constantCoeff)
    (fun j Q ↦ by simp only [G, RingHom.comp_apply, B.succ]) (fun _ ↦ B.aug)
    (fun j ↦ (h j).trans (PowerSeries.constantCoeff_C _).symm)
    (fun j ↦ by rw [h]; exact Ideal.mem_span_singleton_self _) hm i
  exact RingHom.congr_fun eq P

private theorem ChartChain.equiv (C : ChartChain π d D I s) (B : ChartChain π d E J t)
    (hd : π ∣ (d : V)) (α : ℕ → PowerSeries V ≃+* PowerSeries V)
    (h0 : ∀ P, α 0 P = P) (hC : ∀ i b, α i (PowerSeries.C b) = PowerSeries.C b)
    (hα : ∀ i P, PowerSeries.C π ∣ α (i + 1) (D P) - E (α i P))
    (haug : ∀ i P, (α i P).constantCoeff = P.constantCoeff)
    [IsAdicComplete (Ideal.span {π}) V] :
    ∃ e : S ≃+* R, (∀ b, e (t 0 (PowerSeries.C b)) = s 0 (PowerSeries.C b)) ∧
      e (t 0 PowerSeries.X) - s 0 PowerSeries.X ∈ Ideal.span {s 0 (PowerSeries.C π)} ∧
      ∃ a : R →+* V, (∀ i P, a (s i P) = P.constantCoeff) ∧
        ∀ i P, a (e (t i P)) = P.constantCoeff := by
  let β := fun i ↦ (α i).symm
  have hβ i P : PowerSeries.C π ∣ β (i + 1) (E P) - D (β i P) := by
    have h := map_dvd (α (i + 1)).symm (hα i ((α i).symm P))
    rw [RingEquiv.apply_symm_apply, map_sub, RingEquiv.symm_apply_apply,
      (α (i + 1)).symm_apply_eq.mpr (hC _ _).symm] at h
    exact dvd_sub_comm.mp h
  have hβ0 P : β 0 P = P := (α 0).symm_apply_eq.mpr (h0 P).symm
  obtain ⟨e, he, ce, me⟩ := C.compare B hd α h0 hC hα
  obtain ⟨b, hb, cb, mb⟩ := B.compare C hd β hβ0
    (fun i x ↦ (α i).symm_apply_eq.mpr (hC i x).symm) hβ
  have he₁ := C.inverse (t := t) hd α e b he hb ce cb me mb
  have he₂ := B.inverse (t := s) hd β b e hb he cb ce mb me
  obtain ⟨a, ha⟩ := C.augmentation
  have hβa i P : (β i P).constantCoeff = P.constantCoeff := by
    have h := haug i ((α i).symm P)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨RingEquiv.ofRingHom b e he₁ he₂, cb, ?_, a, ha,
    B.transport_aug (s := s) hd β hβa b cb mb a ha⟩
  have h := mb 0 PowerSeries.X
  rw [hβ0] at h
  exact h

end ParameterChains

section ResidueCoordinates

variable {V k : Type u} [CommRing V] [IsLocalRing V] [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Finite k]

private theorem chart_series_root (n : ℕ) (P : PowerSeries k) :
    ∃ Q : PowerSeries k, Q ^ (p ^ n) = P.subst (PowerSeries.X ^ (p ^ n)) := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨Q, hQ⟩ := PowerSeries.map_surjective (iterateFrobenius k p n)
    (Finite.surjective_of_injective (iterateFrobenius_inj k p n)) P
  refine ⟨Q, ?_⟩
  rw [← PowerSeries.map_iterateFrobenius_expand p hp Q n, PowerSeries.map_expand, hQ,
    PowerSeries.expand_apply]

-- Given the current coordinate z, solve u(w^(p^n)) = z(X^(p^n)) for the
-- next coordinate w. Invert u under substitution and Frobenius on coefficients.
private theorem chart_next_residue (n : ℕ) (u z : PowerSeries k)
    (hu : u.constantCoeff = 0) (hu' : IsUnit (PowerSeries.coeff 1 u))
    (hz : z.constantCoeff = 0) (hz' : IsUnit (PowerSeries.coeff 1 z)) :
    ∃ w : PowerSeries k, w.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 w) ∧
      PowerSeries.subst w (u.subst (PowerSeries.X ^ (p ^ n)) : PowerSeries k) =
        z.subst (PowerSeries.X ^ (p ^ n)) := by
  let F := iterateFrobenius k p n
  have hp := (Fact.out : p.Prime).ne_zero
  have hF : Function.Injective F := iterateFrobenius_inj _ _ _
  let b := u.substInvOfIsUnit hu'
  obtain ⟨w, hw⟩ := PowerSeries.map_surjective F (Finite.surjective_of_injective hF)
    (b.subst z : PowerSeries k)
  have hw₀ : w.constantCoeff = 0 := by
    apply hF
    rw [← PowerSeries.constantCoeff_map, hw,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hz,
      PowerSeries.constantCoeff_substInvOfIsUnit, map_zero, map_zero]
  have hw₁ : IsUnit (PowerSeries.coeff 1 w) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have he := congrArg (PowerSeries.coeff 1) hw
    rw [PowerSeries.coeff_map, h, map_zero, PowerSeries.coeff_one_subst hz,
      Algebra.algebraMap_self_apply, PowerSeries.coeff_one_substInvOfIsUnit] at he
    exact ((hu'.unit⁻¹).isUnit.mul hz').ne_zero he.symm
  refine ⟨w, hw₀, hw₁, ?_⟩
  have hd := pow_ne_zero n hp
  have hw' : w ^ (p ^ n) =
      PowerSeries.subst (PowerSeries.X ^ (p ^ n)) (b.subst z : PowerSeries k) := by
    rw [← PowerSeries.map_iterateFrobenius_expand p hp w n, PowerSeries.map_expand,
      show w.map (iterateFrobenius k p n) = _ from hw, PowerSeries.expand_apply]
  have hX : PowerSeries.HasSubst (PowerSeries.X ^ (p ^ n) : PowerSeries k) := .X_pow hd
  have hZ := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  have hW := PowerSeries.HasSubst.of_constantCoeff_zero' hw₀
  have hB : PowerSeries.HasSubst b := .substInvOfIsUnit _ _
  have hBZ : PowerSeries.HasSubst (b.subst z : PowerSeries k) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hz,
      PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]
  have hub : u.subst b = PowerSeries.X := u.subst_substInvOfIsUnit_right hu hu'
  rw [PowerSeries.subst_comp_subst_apply hX hW, PowerSeries.subst_pow hW,
    PowerSeries.subst_X hW, hw', ← PowerSeries.subst_comp_subst_apply hBZ hX,
    ← PowerSeries.subst_comp_subst_apply hB hZ, hub,
    PowerSeries.subst_X hZ]

private theorem chart_coord_lift (w : PowerSeries (IsLocalRing.ResidueField V))
    (h₀ : w.constantCoeff = 0) (h₁ : IsUnit (PowerSeries.coeff 1 w)) :
    ∃ W : PowerSeries V, W.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 W) ∧
      W.map (IsLocalRing.residue V) = w := by
  let r := IsLocalRing.residue V
  obtain ⟨P, hP⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective w
  let W : PowerSeries V := P - PowerSeries.C P.constantCoeff
  have hw : W.map r = w := by
    dsimp only [W]
    rw [map_sub, PowerSeries.map_C, ← PowerSeries.constantCoeff_map, hP, h₀, map_zero, sub_zero]
  refine ⟨W, by dsimp only [W]; rw [map_sub, PowerSeries.constantCoeff_C, sub_self], ?_, hw⟩
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  exact (show r (PowerSeries.coeff 1 W) = PowerSeries.coeff 1 w by
    rw [← PowerSeries.coeff_map, hw]).trans_ne h₁.ne_zero

private theorem chart_coord_equiv (z : PowerSeries V)
    (hz : z.constantCoeff = 0) (hz' : IsUnit (PowerSeries.coeff 1 z)) :
    ∃ α : PowerSeries V ≃+* PowerSeries V, ∀ P, α P = P.subst z := by
  have hZ := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  obtain ⟨σ, hσ⟩ := chart_subst_hom hZ
  have hB := PowerSeries.HasSubst.substInvOfIsUnit z hz'
  obtain ⟨τ, hτ⟩ := chart_subst_hom hB
  have h₁ : σ.comp τ = RingHom.id _ := by
    apply RingHom.ext
    intro P
    rw [RingHom.comp_apply, hσ, hτ, PowerSeries.subst_comp_subst_apply hB hZ,
      z.subst_substInvOfIsUnit_left hz hz', PowerSeries.X_subst, RingHom.id_apply]
  have h₂ : τ.comp σ = RingHom.id _ := by
    apply RingHom.ext
    intro P
    rw [RingHom.comp_apply, hτ, hσ, PowerSeries.subst_comp_subst_apply hZ hB,
      z.subst_substInvOfIsUnit_right hz hz', PowerSeries.X_subst, RingHom.id_apply]
  exact ⟨RingEquiv.ofRingHom σ τ h₁ h₂, hσ⟩

variable {π : V}

private theorem chart_dvd_of_map (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    {P Q : PowerSeries V} (h : P.map (IsLocalRing.residue V) = Q.map (IsLocalRing.residue V)) :
    PowerSeries.C π ∣ P - Q := by
  rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ, map_sub]
  exact sub_eq_zero.mpr h

-- Lift the compatible changes of coordinate separately. They are invertible
-- over V and commute with transitions modulo π, as required by chart_correct.
private theorem chart_gauge (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (n : ℕ) (f : PowerSeries V) (hf : f.constantCoeff = 0)
    (u : PowerSeries (IsLocalRing.ResidueField V))
    (hu : u.constantCoeff = 0) (hu' : IsUnit (PowerSeries.coeff 1 u))
    (hr : f.map (IsLocalRing.residue V) = u.subst (PowerSeries.X ^ (p ^ n))) :
    ∃ α : ℕ → PowerSeries V ≃+* PowerSeries V, (∀ P, α 0 P = P) ∧
      (∀ i b, α i (PowerSeries.C b) = PowerSeries.C b) ∧
      (∀ i (P : PowerSeries V), PowerSeries.C π ∣ α (i + 1) (P.subst f) -
        (α i P).subst (PowerSeries.X ^ (p ^ n))) ∧
      ∀ i P, (α i P).constantCoeff = P.constantCoeff := by
  let r := IsLocalRing.residue V
  let Z := {z : PowerSeries V // z.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 z)}
  have step (z : Z) : ∃ w : Z, (f.map r).subst (w.val.map r) =
      (z.val.map r).subst (PowerSeries.X ^ (p ^ n)) := by
    obtain ⟨b, hb, hb', he⟩ := chart_next_residue (p := p) n u (z.val.map r) hu hu'
      (by rw [PowerSeries.constantCoeff_map, z.property.1, map_zero])
      (by rw [PowerSeries.coeff_map]; exact z.property.2.map r)
    obtain ⟨W, hw, hw', hW⟩ := chart_coord_lift b hb hb'
    refine ⟨⟨W, hw, hw'⟩, ?_⟩
    dsimp only [r]
    rw [hr, hW]
    exact he
  choose nextZ hnext using step
  let X : Z := ⟨PowerSeries.X, PowerSeries.constantCoeff_X, by rw [PowerSeries.coeff_one_X]; exact isUnit_one⟩
  let z := fun i ↦ nextZ^[i] X
  choose α hα using fun i ↦ chart_coord_equiv (z i).val (z i).property.1 (z i).property.2
  refine ⟨α, fun P ↦ (hα 0 P).trans (PowerSeries.X_subst P), fun i b ↦ ?_,
    fun i P ↦ ?_, fun i P ↦ ?_⟩
  · rw [hα, PowerSeries.subst_C]; rfl
  · have hd := pow_ne_zero n (Fact.out : p.Prime).ne_zero
    have hX : (PowerSeries.X ^ (p ^ n) : PowerSeries V).constantCoeff = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hd]
    apply chart_dvd_of_map hπ
    rw [hα, hα, chart_map_subst _ (z (i + 1)).property.1, chart_map_subst _ hf,
      chart_map_subst _ hX, chart_map_subst _ (z i).property.1, map_pow, PowerSeries.map_X]
    have hs j := PowerSeries.HasSubst.of_constantCoeff_zero'
      (show ((z j).val.map r).constantCoeff = 0 by
        rw [PowerSeries.constantCoeff_map, (z j).property.1, map_zero])
    have he := hnext (z i)
    rw [← show z (i + 1) = nextZ (z i) from Function.iterate_succ_apply' nextZ i X] at he
    have hfr : (f.map r).constantCoeff = 0 := by rw [PowerSeries.constantCoeff_map, hf, map_zero]
    rw [PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hfr) (hs (i + 1)),
      PowerSeries.subst_comp_subst_apply (hs i) (.X_pow hd), he]
  · rw [hα, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' (z i).property.1,
      Algebra.algebraMap_self_apply]

private theorem chart_frob_power (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (n : ℕ) (f : PowerSeries V) (hf : f.constantCoeff = 0)
    (u : PowerSeries (IsLocalRing.ResidueField V))
    (hu : u.constantCoeff = 0)
    (hr : f.map (IsLocalRing.residue V) = u.subst (PowerSeries.X ^ (p ^ n)))
    (P : PowerSeries V) :
    ∃ Q : PowerSeries V, PowerSeries.C π ∣ (P.subst f : PowerSeries V) - Q ^ (p ^ n) := by
  let r := IsLocalRing.residue V
  obtain ⟨b, hb⟩ := chart_series_root (p := p) n ((P.map r).subst u : PowerSeries _)
  obtain ⟨Q, hQ⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective b
  refine ⟨Q, chart_dvd_of_map hπ ?_⟩
  have hd := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  rw [chart_map_subst _ hf, hr, map_pow, hQ, hb,
    PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hu) (.X_pow hd)]

private theorem chart_expand_iterate (hp : p ≠ 0)
    (L : PowerSeries V →+* PowerSeries V)
    (hL : ∀ P, L P = P.subst (PowerSeries.X ^ p)) (n : ℕ) (P : PowerSeries V) :
    (⇑L)^[n] P = P.subst (PowerSeries.X ^ (p ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_one, PowerSeries.X_subst, Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', hL, ih,
      PowerSeries.subst_comp_subst_apply (.X_pow (pow_ne_zero n hp)) (.X_pow hp),
      PowerSeries.subst_pow (.X_pow hp), PowerSeries.subst_X (.X_pow hp), ← pow_mul, pow_succ']

private theorem chart_root_chain (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (m : ℕ) (L : PowerSeries V →+* PowerSeries V)
    (hL : ∀ P, L P = P.subst (PowerSeries.X ^ p)) :
    ∃ E : PowerSeries V →+* PowerSeries V,
      (∀ P, E P = P.subst (PowerSeries.X ^ (p ^ (m + 1)))) ∧
      ChartChain π (p ^ (m + 1)) E (towerIdeal π (PowerSeries.X ^ p))
        (fun i ↦ towerStage π (PowerSeries.X ^ p) (i * (m + 1))) := by
  let d := p ^ (m + 1)
  have hp := (Fact.out : p.Prime).ne_zero
  have hd : d ≠ 0 := pow_ne_zero _ hp
  let g : PowerSeries V := PowerSeries.X ^ p
  let b : PowerSeries V := PowerSeries.X ^ d
  have hb : b.constantCoeff = 0 := by
    dsimp only [b]; rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hd]
  obtain ⟨E, hE⟩ := chart_subst_hom (.of_constantCoeff_zero' hb)
  have hbr : b.map (IsLocalRing.residue V) =
      (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField V)).subst (PowerSeries.X ^ d) := by
    dsimp only [b]; rw [map_pow, PowerSeries.map_X, PowerSeries.subst_X (.X_pow hd)]
  have B := chart_chain π d m g L E hL
    (fun P ↦ (hE P).trans (chart_expand_iterate hp L hL (m + 1) P).symm)
    (fun x ↦ by rw [hE, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hE, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hb,
      Algebra.algebraMap_self_apply])
    (fun P ↦ by
      rw [hE]
      exact chart_frob_power (p := p) hπ (m + 1) b hb PowerSeries.X
        PowerSeries.constantCoeff_X hbr P)
  exact ⟨E, hE, B⟩

private theorem chart_parameter_data (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    [IsAdicComplete (Ideal.span {π}) V] (hpπ : π ∣ (p : V))
    (m : ℕ) (f : PowerSeries V) (hf : f.constantCoeff = 0)
    (u : PowerSeries (IsLocalRing.ResidueField V))
    (hu : u.constantCoeff = 0) (hu' : IsUnit (PowerSeries.coeff 1 u))
    (hr : f.map (IsLocalRing.residue V) = u.subst (PowerSeries.X ^ (p ^ (m + 1)))) :
    ∃ e : CompletedTower π (PowerSeries.X ^ p) ≃+* CompletedTower π f,
      (∀ b, e (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
        towerStage π f 0 (PowerSeries.C b)) ∧
      e (towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X) - towerStage π f 0 PowerSeries.X ∈
        Ideal.span {towerStage π f 0 (PowerSeries.C π)} ∧
      ∃ a : CompletedTower π f →+* V, (∀ i P, a (towerStage π f i P) = P.constantCoeff) ∧
        ∀ i P, a (e (towerStage π (PowerSeries.X ^ p) i P)) = P.constantCoeff := by
  let d := p ^ (m + 1)
  have hp := (Fact.out : p.Prime).ne_zero
  let g : PowerSeries V := PowerSeries.X ^ p
  obtain ⟨D, hD⟩ := chart_subst_hom (.of_constantCoeff_zero' hf)
  obtain ⟨L, hL⟩ := chart_subst_hom (PowerSeries.HasSubst.X_pow (R := V) hp)
  have C := chart_chain π d 0 f D D hD (fun _ ↦ rfl)
    (fun x ↦ by rw [hD, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hD, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ by rw [hD]; exact chart_frob_power (p := p) hπ (m + 1) f hf u hu hr P)
  obtain ⟨E, hE, B⟩ := chart_root_chain (p := p) hπ m L hL
  obtain ⟨α, h0, hc, hα, ha⟩ := chart_gauge (p := p) hπ (m + 1) f hf u hu hu' hr
  have hdπ : π ∣ (d : V) := by
    dsimp only [d]; rw [Nat.cast_pow]; exact hpπ.pow (Nat.succ_ne_zero _)
  obtain ⟨e, he, hx, a, hdiv, hroot⟩ := C.equiv B hdπ α h0 hc
    (fun i P ↦ by rw [hD, hE]; exact hα i P) ha
  simp only [zero_mul, Nat.zero_add, mul_one] at he hx hdiv
  refine ⟨e, he, hx, a, hdiv, fun i P ↦ ?_⟩
  have hs := chart_stage_iterate π g L hL
  have h := hroot i ((⇑L)^[i * m] P)
  rw [show i * (m + 1) = i + i * m by ring, hs, chart_expand_iterate hp L hL] at h
  have h0' : (PowerSeries.X ^ (p ^ (i * m)) : PowerSeries V).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ hp)]
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' h0',
    Algebra.algebraMap_self_apply] at h
  exact h

end ResidueCoordinates

/-- Paper: Complete (IV.1.4.1.1), p. 385. One may choose t ≡ h modulo π,
preserving the zero section (Scholze–Weinstein, Prop. 3.1.3 and Cor. 3.1.5). -/
theorem towerParameter_nonempty (M : IntegralModel c) : Nonempty (TowerParameter v M) := by
  let V := v.w.adicCompletionIntegers H
  have hπ : IsLocalRing.maximalIdeal V = Ideal.span {v.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr v.uniformizer).is_generator
  have hp : (v.p : V) ∈ IsLocalRing.maximalIdeal V := by
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
      (v.w.isUnit_natCast_adicCompletionIntegers_iff v.p).mp h v.above
  have : Fact v.p.Prime := ⟨v.prime⟩
  have : CharP (IsLocalRing.ResidueField V) v.p := by
    apply (CharP.charP_iff_prime_eq_zero v.prime).mpr
    rw [← map_natCast (IsLocalRing.residue V)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have : IsAdicComplete (Ideal.span {v.π}) V := by rw [← hπ]; infer_instance
  obtain ⟨n, u, hn, hu, hu', hr⟩ := chart_division_height v M
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨e, he, hx, a, ha, hb⟩ := chart_parameter_data (p := v.p) hπ
    (Ideal.mem_span_singleton.mp (hπ ▸ hp)) m _ (chart_division_zeroCoeff v M) u hu hu' hr
  exact ⟨⟨e, he, hx, a, ha, hb⟩⟩

section FlatnessHelpers

private theorem chart_place_irreducible {H : Type*} [Field H] [NumberField H] (v : ChartPlace H) :
    Irreducible v.π := by
  have h := TauCeti.isUniformizer_adicCompletion_iff.mpr v.uniformizer
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer v.π).mpr h.is_generator

private theorem chart_stage_injective {V : Type*} [CommRing V] [IsDomain V] {f : PowerSeries V}
    (hf : f.constantCoeff = 0) (hn : f ≠ 0) (i : ℕ) : Function.Injective (discStage f i) := by
  let h : PowerSeries V →ₐ[V] PowerSeries V :=
    PowerSeries.substAlgHom (R := V) (.of_constantCoeff_zero' hf)
  have he : ⇑h = (fun y : PowerSeries V ↦ y.subst f) :=
    PowerSeries.coe_substAlgHom (.of_constantCoeff_zero' hf)
  let step (j k : ℕ) (hjk : j ≤ k) :=
    (h.toRingHom ^ (k - j)).copy (towerTransition f j k hjk) (by
      rw [RingHom.coe_pow, towerTransition]
      exact congrArg (fun s : PowerSeries V → PowerSeries V ↦ s^[k - j]) he.symm)
  have happ (j k : ℕ) (hjk : j ≤ k) : ⇑(step j k hjk) = towerTransition f j k hjk := by
    rfl
  have hs : DirectedSystem (fun _ : ℕ ↦ PowerSeries V) (fun j k hjk ↦ step j k hjk) := by
    constructor
    · intro j y
      rw [happ j j le_rfl, towerTransition, Nat.sub_self, Function.iterate_zero_apply]
    · intro k j l hlj hjk y
      simp only [happ, towerTransition, ← Function.iterate_add_apply,
        Nat.sub_add_sub_cancel hjk hlj]
  have hinj := PowerSeries.substAlgHom_injective (R := V) (.of_constantCoeff_zero' hf) hn
  exact Ring.DirectLimit.of_injective step (fun j k hjk ↦ by
    rw [happ j k hjk, towerTransition, ← he]
    exact hinj.iterate _) i

private theorem chart_coeff_change {V K : Type*} [CommRing V] [CommRing K]
    (r : V →+* K) {f : PowerSeries V} (hf : f.constantCoeff = 0) :
    ∃ red : DiscUnion f →+* DiscUnion (f.map r), ∀ i y,
      red (discStage f i y) = discStage (f.map r) i (y.map r) := by
  let gs := fun i ↦ (discStage (f.map r) i).comp (PowerSeries.map r)
  refine chart_disc_lift f gs (fun i P ↦ ?_)
  simp only [gs, RingHom.comp_apply, chart_map_subst r hf, chart_discStage_succ]

-- Cancellation at order 2n+1 suffices at level n. First pass to (a^(n+1), t^n),
-- then cancel t^n modulo a before cancelling the common factor a.
private theorem chart_regular_completion {A : Type*} [CommRing A] (a t : A)
    (ha : IsSMulRegular A a) (ht : ∀ z, a ∣ t * z → a ∣ z) :
    IsSMulRegular (AdicCompletion (Ideal.span {a, t}) A)
      (algebraMap A (AdicCompletion (Ideal.span {a, t}) A) a) := by
  let I : Ideal A := Ideal.span {a, t}
  have ht_pow (n : ℕ) (z : A) : a ∣ t ^ n * z → a ∣ z := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using (id : (a ∣ z) → a ∣ z)
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact fun h ↦ ih (ht _ h)
  have hcancel (n : ℕ) (z : A) (hz : a * z ∈ I ^ (n + 1 + n)) : z ∈ I ^ n := by
    have h := hz
    dsimp only [I] at h
    rw [Ideal.span_insert] at h
    obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp
      (Ideal.sup_pow_add_le_pow_sup_pow (n := n + 1) (m := n) h)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb hc
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨c', rfl⟩ := hc
    have hd : a ∣ t ^ n * c' := ⟨z - a ^ n * b', by
      rw [mul_sub, ← mul_assoc, ← pow_succ', ← he, add_sub_cancel_left]⟩
    obtain ⟨d, hd⟩ := ht_pow n c' hd
    rw [hd, mul_left_comm (t ^ n), pow_succ' a, mul_assoc, ← mul_add] at he
    have he' : a ^ n * b' + t ^ n * d = z := ha he
    rw [← he']
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_insert _ _)) n)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n))
  refine IsSMulRegular.of_right_eq_zero_of_smul fun z hz ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  have hz' : AdicCompletion.of I A a * z = 0 := hz
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1 + n) z)
  have hm : a * w ∈ I ^ (n + 1 + n) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, hw, ← AdicCompletion.evalₐ_of I (n + 1 + n) a, ← map_mul, hz', map_zero]
  rw [← AdicCompletion.factor_evalₐTC (I := I) (show n ≤ n + 1 + n by omega) z,
    ← hw, Ideal.Quotient.factor_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcancel n w hm)

private theorem chart_disc_regular (v : ChartPlace H) (f : PowerSeries (v.w.adicCompletionIntegers H))
    (h0 : f.constantCoeff = 0) (hn : f ≠ 0) :
    IsSMulRegular (DiscUnion f) (discStage f 0 (PowerSeries.C v.π)) := by
  have hπ := chart_place_irreducible v
  let a := discStage f 0 (PowerSeries.C v.π)
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro y hy
  obtain ⟨i, z, hz⟩ := Ring.DirectLimit.exists_of (f := towerTransition f) y
  have hy' : discStage f i z = y := hz
  have h : a * discStage f i z = 0 := hy' ▸ hy
  rw [show a = discStage f 0 (PowerSeries.C v.π) from rfl, ← chart_discStage_const f v.π i,
    ← map_mul, ← map_zero (discStage f i)] at h
  have hz := chart_stage_injective h0 hn i h
  have hC : PowerSeries.C v.π ≠ 0 := fun h ↦ hπ.ne_zero
    (PowerSeries.C_injective (h.trans PowerSeries.C.map_zero.symm))
  have hz' := (mul_eq_zero.mp hz).resolve_left hC
  exact hy'.symm.trans (by rw [hz', map_zero])

private theorem chart_reduce_cancel (v : ChartPlace H) (f : PowerSeries (v.w.adicCompletionIntegers H))
    (h0 : f.constantCoeff = 0) (hz : f.map (IsLocalRing.residue _) ≠ 0)
    (y : DiscUnion f)
    (hy : discStage f 0 (PowerSeries.C v.π) ∣ discStage f 0 PowerSeries.X * y) :
    discStage f 0 (PowerSeries.C v.π) ∣ y := by
  let V := v.w.adicCompletionIntegers H
  let A := DiscUnion f
  let a : A := discStage f 0 (PowerSeries.C v.π)
  let t : A := discStage f 0 PowerSeries.X
  have hπ := chart_place_irreducible v
  let r := IsLocalRing.residue V
  obtain ⟨red, hred⟩ := chart_coeff_change r h0
  have hfr : (f.map r).constantCoeff = 0 := by rw [PowerSeries.constantCoeff_map, h0, map_zero]
  obtain ⟨i, z, hy'⟩ := Ring.DirectLimit.exists_of (f := towerTransition f) y
  have hy'' : discStage f i z = y := hy'
  rw [← hy''] at hy ⊢
  obtain ⟨b, hb⟩ := hy
  have h := congrArg red hb
  have ha0 : red a = 0 := by
    rw [show a = discStage f 0 (PowerSeries.C v.π) from rfl, hred, PowerSeries.map_C]
    have hp : r v.π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self _)
    rw [hp, map_zero, map_zero]
  let fr := f.map r
  let x := towerTransition fr 0 i (Nat.zero_le i) PowerSeries.X
  have hx : x ≠ 0 := by
    intro he
    apply PowerSeries.X_ne_zero (R := IsLocalRing.ResidueField V)
    apply chart_stage_injective hfr hz 0
    have eq : discStage fr i x = discStage fr 0 PowerSeries.X :=
      Ring.DirectLimit.of_f (f := towerTransition fr) (Nat.zero_le i) PowerSeries.X
    rw [← eq, he, map_zero, map_zero]
  have ht : red t = discStage fr i x := by
    rw [show t = discStage f 0 PowerSeries.X from rfl, hred, PowerSeries.map_X]
    exact (Ring.DirectLimit.of_f (f := towerTransition fr) (Nat.zero_le i) PowerSeries.X).symm
  rw [map_mul, map_mul, ha0, zero_mul, ht, hred, ← map_mul,
    ← map_zero (discStage fr i)] at h
  have hz' := (mul_eq_zero.mp (chart_stage_injective hfr hz i h)).resolve_left hx
  have hd : PowerSeries.C v.π ∣ z := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ.maximalIdeal_eq]
    exact hz'
  simpa only [chart_discStage_const] using map_dvd (discStage f i) hd

private theorem chart_tower_regular (v : ChartPlace H) (M : IntegralModel c) :
    IsSMulRegular (CompletedTower v.π (divisionStep v M))
      (towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)) := by
  let f := divisionStep v M
  let r := IsLocalRing.residue (v.w.adicCompletionIntegers H)
  have h0 := chart_division_zeroCoeff v M
  have hz : f.map r ≠ 0 := by
    obtain ⟨n, u, _, _, hu, he⟩ := chart_division_height v M
    have hd := pow_ne_zero n v.prime.ne_zero
    have he' : f.map r = PowerSeries.expand (v.p ^ n) hd u :=
      he.trans (PowerSeries.expand_apply _ hd u).symm
    intro h
    have hc := PowerSeries.coeff_expand_mul _ hd u 1
    rw [← he', h, map_zero] at hc
    exact hu.ne_zero hc.symm
  have hn : f ≠ 0 := fun h ↦ hz (by rw [h, map_zero])
  exact chart_regular_completion (discStage f 0 (PowerSeries.C v.π)) (discStage f 0 PowerSeries.X)
    (chart_disc_regular v f h0 hn) (chart_reduce_cancel v f h0 hz)

end FlatnessHelpers

/-- Paper: Complete IV.1.4.1, p. 385. The completed [p]-tower is flat and
π-adically complete. -/
theorem completedTower_flat_complete (M : IntegralModel c) :
    let f := divisionStep v M
    let V := v.w.adicCompletionIntegers H
    let R := CompletedTower v.π f
    letI : Algebra V R := ((towerStage v.π f 0).comp PowerSeries.C).toAlgebra
    Module.Flat V R ∧ IsAdicComplete (Ideal.span {v.π}) R := by
  dsimp only
  let V := v.w.adicCompletionIntegers H
  let f := divisionStep v M
  let A := DiscUnion f
  let I : Ideal A := discIdeal v.π f
  let R := AdicCompletion I A
  let a : A := discStage f 0 (PowerSeries.C v.π)
  let F : A →+* R := algebraMap A R
  let alg : Algebra V R := (F.comp ((discStage f 0).comp PowerSeries.C)).toAlgebra
  have hπ := chart_place_irreducible v
  have hreg : IsSMulRegular R (F a) := chart_tower_regular v M
  constructor
  · have hπreg : IsSMulRegular R (v.π : V) :=
      (isSMulRegular_algebraMap_iff (M := R) R).mp hreg
    have : Module.IsTorsionFree V R := ⟨fun b hb ↦ by
      obtain ⟨n, e, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (isRegular_iff_ne_zero.mp hb) hπ
      exact (e.isSMulRegular (M := R)).mul (hπreg.pow n)⟩
    exact (inferInstance : Module.Flat V R)
  · have hfg : I.FG := Submodule.fg_span (Set.toFinite _)
    have hcomp : IsAdicComplete I R := AdicCompletion.isAdicComplete hfg
    have hc := (IsAdicComplete.map_algebraMap_iff (S := R) I R).mpr hcomp
    apply (IsAdicComplete.map_algebraMap_iff (S := R) (Ideal.span {v.π}) R).mp
    rw [Ideal.map_span, Set.image_singleton]
    apply isAdicComplete_of_le_of_fg_of_isAdicComplete _ hc (Submodule.fg_span_singleton _)
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem F (Ideal.subset_span (Set.mem_insert _ _)))

/-- Paper: Complete IV.1.4, pp. 385–387. A uniform analytic test on the
integral local puncture. V maps continuously into the plus ring. -/
structure IntegralLocalTest (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    extends TestOverX M where
  toV : w.adicCompletionIntegers H →+* test.carrier
  continuous_toV : Continuous toV
  map_plus : ∀ b, toV b ∈ test.plus
  commutes : toV.comp (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) = test.algebraMapB

variable {v} {w : HeightOneSpectrum (𝓞 H)}

/-- A map of tests on the integral puncture, in the ring direction. -/
@[ext]
structure IntegralLocalTest.Hom (W Z : IntegralLocalTest M w)
    extends TestOverX.Hom W.toTestOverX Z.toTestOverX where
  comm_toV : hom.toRingHom.comp W.toV = Z.toV

/-- Forgetting invertibility of π preserves the given point and all its coordinates. -/
@[expose] def LocalTestOverX.integral (W : LocalTestOverX M w) : IntegralLocalTest M w where
  toTestOverX := W.toTestOverX
  toV := W.toK.comp (w.adicCompletionIntegers H).subtype
  continuous_toV := W.continuous_toK.comp continuous_subtypeVal
  map_plus b := W.toK_map_plus b b.property
  commutes := W.toK_comp_algebraMapB

/-- Scalar translation on the integral puncture. -/
@[expose] def IntegralLocalTest.scalarAct (a : Fˣ) (W : IntegralLocalTest M w) :
    IntegralLocalTest M w :=
  { W with pt := a • W.pt }

/-- Paper: Complete IV.1.4.1, p. 385. A continuous evaluation of the actual
completed tower, fixing the scalars and evaluating level n at h_(p^n). -/
structure IsTowerEvaluation (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (φ : CompletedTower v.π (divisionStep v M) →+* W.test.carrier) : Prop where
  constants : ∀ b, φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = W.toV b
  coord : ∀ n, φ (towerStage v.π (divisionStep v M) n PowerSeries.X) =
    W.pt.coord ⟨v.p ^ n, pow_pos v.prime.pos n⟩
  continuous : ∀ U ∈ nhds (0 : W.test.carrier), ∃ n : ℕ,
    ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U

section TowerAugmentation

private theorem chart_map_span_pair_le {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x y : A) (J : Ideal B) (hx : f x ∈ J) (hy : f y ∈ J) :
    (Ideal.span {x, y}).map f ≤ J := by
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hx, hy⟩

/-- Finite power series stages approximate any tower element modulo every ideal power. -/
theorem chart_stage_approx {V : Type*} [CommRing V] (π : V) (f : PowerSeries V)
    (x : CompletedTower π f) (n : ℕ) :
    ∃ i P, x - towerStage π f i P ∈ towerIdeal π f ^ n := by
  let A := DiscUnion f
  let I := discIdeal π f
  let C := AdicCompletion I A
  let m := algebraMap A C
  have hfg : I.FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg n x
  obtain ⟨i, P, hP⟩ := Ring.DirectLimit.exists_of (f := towerTransition f) y
  have hy' : m (discStage f i P) = m y := congrArg m hP
  have hI : I.map m = towerIdeal π f := by
    dsimp only [I, discIdeal, towerIdeal]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [Ideal.map_pow, hI, ← hy'] at hy
  exact ⟨i, P, hy⟩

/-- A closed ideal containing all evaluated coordinates contains the evaluated augmentation ideal. -/
theorem chart_aug_mem_closed {V S : Type*} [CommRing V] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] (π : V) (f : PowerSeries V)
    (aug : CompletedTower π f →+* V)
    (ha : ∀ i P, aug (towerStage π f i P) = P.constantCoeff)
    (φ : CompletedTower π f →+* S)
    (hc : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ towerIdeal π f ^ n, φ x ∈ U)
    (J : Ideal S) (hJ : IsClosed (J : Set S))
    (hcoords : ∀ i, φ (towerStage π f i PowerSeries.X) ∈ J)
    (z : CompletedTower π f) (hz : aug z = 0) : φ z ∈ J := by
  have hm (i : ℕ) (b : V) :
      towerStage π f i (PowerSeries.C b) = towerStage π f 0 (PowerSeries.C b) :=
    congrArg (algebraMap (DiscUnion f) (AdicCompletion (discIdeal π f) (DiscUnion f)))
      (chart_discStage_const f b i)
  have haug : (towerIdeal π f).map aug ≤ Ideal.span {π} := by
    refine chart_map_span_pair_le aug _ _ _ ?_ ?_
    · rw [ha, PowerSeries.constantCoeff_C]
      exact Ideal.mem_span_singleton_self _
    · rw [ha, PowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _
  have hconst : (Ideal.span ({π} : Set V)).map ((towerStage π f 0).comp PowerSeries.C) ≤
      towerIdeal π f := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  apply hJ.closure_subset
  rw [mem_closure_iff_nhds]
  intro U hU
  let g : S → S := fun s ↦ φ z - s
  have hg : Continuous g := continuous_const.sub continuous_id
  have hU₀ : g ⁻¹' U ∈ nhds (0 : S) := hg.continuousAt.preimage_mem_nhds
    (by simpa only [g, sub_zero] using hU)
  obtain ⟨n, hn⟩ := hc _ hU₀
  obtain ⟨i, P, hP⟩ := chart_stage_approx π f z n
  have hcoeff : P.constantCoeff ∈ (Ideal.span ({π} : Set V)) ^ n := by
    have h := Ideal.mem_map_of_mem aug hP
    rw [Ideal.map_pow, map_sub, hz, ha, zero_sub] at h
    exact (Ideal.pow_right_mono haug n) (by simpa only [neg_neg] using
      ((towerIdeal π f).map aug ^ n).neg_mem h)
  have hconstant : towerStage π f i (PowerSeries.C P.constantCoeff) ∈ towerIdeal π f ^ n := by
    rw [hm]
    have h := Ideal.mem_map_of_mem ((towerStage π f 0).comp PowerSeries.C) hcoeff
    rw [Ideal.map_pow, RingHom.comp_apply] at h
    exact Ideal.pow_right_mono hconst n h
  let Q := P - PowerSeries.C P.constantCoeff
  have hnear : z - towerStage π f i Q ∈ towerIdeal π f ^ n := by
    dsimp only [Q]
    rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact Ideal.add_mem _ hP hconstant
  have hQ : φ (towerStage π f i Q) ∈ J := by
    have he := sub_eq_of_eq_add P.eq_shift_mul_X_add_const
    dsimp only [Q]
    rw [he, map_mul, map_mul, mul_comm]
    exact J.mul_mem_right _ (hcoords i)
  have hu := hn _ hnear
  rw [map_sub] at hu
  have hmem : φ (towerStage π f i Q) ∈ U := by
    have := hu
    rw [Set.mem_preimage, show g (φ z - φ (towerStage π f i Q)) =
      φ (towerStage π f i Q) from sub_sub_cancel _ _] at this
    exact this
  exact ⟨_, hmem, hQ⟩

private theorem chart_parameter_map_ideal {F H : Type u} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {v : ChartPlace H} (T : TowerParameter v M) :
    (towerIdeal v.π (PowerSeries.X ^ v.p)).map T.equiv.toRingHom ≤
      towerIdeal v.π (divisionStep v M) := by
  let J := towerIdeal v.π (divisionStep v M)
  have hπ : towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π) ∈ J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hx : towerStage v.π (divisionStep v M) 0 PowerSeries.X ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine chart_map_span_pair_le T.equiv.toRingHom _ _ J ?_ ?_
  · rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, T.constants]
    exact hπ
  · have h := (Ideal.span_singleton_le_iff_mem J).mpr hπ T.mod_pi
    have he := Ideal.add_mem J h hx
    rwa [sub_add_cancel] at he

private theorem chart_root_stage_pow {V S : Type*} [CommRing V] [CommRing S] (π : V)
    {p : ℕ} (hp : p ≠ 0) (ψ : CompletedTower π (PowerSeries.X ^ p) →+* S) (i : ℕ) :
    ψ (towerStage π (PowerSeries.X ^ p) (i + 1) PowerSeries.X) ^ p =
      ψ (towerStage π (PowerSeries.X ^ p) i PowerSeries.X) := by
  have h := towerStage_succ π (PowerSeries.X ^ p) i PowerSeries.X
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
  rw [← map_pow, h]

/-- Continuity for adic powers is preserved by pullback along an ideal-preserving map. -/
theorem chart_continuous_comp {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [TopologicalSpace S] (e : A →+* B) (φ : B →+* S) (I : Ideal A) (J : Ideal B)
    (he : I.map e ≤ J)
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ J ^ n, φ x ∈ U) :
    ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, (φ.comp e) x ∈ U := by
  intro U hU
  obtain ⟨n, hn⟩ := hφ U hU
  refine ⟨n, fun x hx ↦ hn _ (Ideal.pow_right_mono he n ?_)⟩
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem e hx

end TowerAugmentation

section EvaluationHelpers

open Filter Topology

private theorem chart_eq_of_sub_mem {S : Type*} [AddGroup S] [TopologicalSpace S] [T2Space S]
    {a b : S} (h : ∀ U ∈ nhds (0 : S), a - b ∈ U) : a = b := by
  have ht : Tendsto (fun _ : Unit ↦ a - b) (pure ()) (nhds 0) := fun U hU ↦ h U hU
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Evaluate a power series at a topologically nilpotent argument in the plus ring. -/
theorem chart_eval_series_plus {B V : Type u} [CommRing B] [CommRing V]
    (S : UniformTateTest B) (j : V →+* S.plus) {y : S.carrier} (hy : IsTopologicallyNilpotent y) :
    ∃ E : PowerSeries V →+* S.plus, (E PowerSeries.X : S.carrier) = y ∧
      (∀ b, E (PowerSeries.C b) = j b) ∧ ∀ P,
      HasSum (fun n : ℕ ↦ (j (PowerSeries.coeff n P) : S.carrier) * y ^ n)
        (E P : S.carrier) := by
  let _ : UniformSpace V := ⊥
  have : DiscreteUniformity V := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨y, S.mem_plus_of_isTopologicallyNilpotent hy⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hy
  have hj : Continuous j := continuous_of_discreteTopology
  let E := PowerSeries.eval₂Hom hj hz
  refine ⟨E, ?_, ?_, fun P ↦ ?_⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hj hz) _).trans
      (PowerSeries.eval₂_X _ _))
  · intro b
    exact (congrFun (PowerSeries.coe_eval₂Hom hj hz) _).trans (PowerSeries.eval₂_C _ _ _)
  · have h := (PowerSeries.hasSum_eval₂ hj hz P).map S.plus.subtype continuous_subtypeVal
    rw [← congrFun (PowerSeries.coe_eval₂Hom hj hz) P] at h
    exact h

private theorem chart_series_hom_ext {V S : Type*} [CommRing V] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {E G : PowerSeries V →+* S}
    (hC : E.comp PowerSeries.C = G.comp PowerSeries.C) (hX : E PowerSeries.X = G PowerSeries.X)
    (hmem : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ P : PowerSeries V, E (PowerSeries.X ^ n * P) - G (PowerSeries.X ^ n * P) ∈ U) :
    E = G := by
  apply RingHom.ext
  intro P
  apply chart_eq_of_sub_mem
  intro U hU
  obtain ⟨n, hn⟩ := hmem U hU
  have htr : E ((PowerSeries.trunc n P : Polynomial V) : PowerSeries V) =
      G ((PowerSeries.trunc n P : Polynomial V) : PowerSeries V) := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, PowerSeries.ringHom_coe_eq_eval₂, hC, hX]
  rw [P.eq_X_pow_mul_shift_add_trunc n, map_add, map_add, htr, add_sub_add_right_eq_sub]
  exact hn _

/-- A plus-valued series evaluation with nilpotent limit parameter is determined by constants and X. -/
theorem chart_series_hom_ext_plus {V S : Type*} [CommRing V] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] [IsLinearTopology S S]
    {E G : PowerSeries V →+* S} (hC : E.comp PowerSeries.C = G.comp PowerSeries.C)
    (hX : E PowerSeries.X = G PowerSeries.X) (hnil : IsTopologicallyNilpotent (G PowerSeries.X)) :
    E = G := by
  apply chart_series_hom_ext hC hX
  intro U hU
  obtain ⟨J, hJ, hJU⟩ := (IsLinearTopology.hasBasis_open_ideal (R := S)).mem_iff.mp hU
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (hnil.eventually (hJ.mem_nhds (Ideal.zero_mem J)))
  refine ⟨n, fun P ↦ hJU ?_⟩
  rw [map_mul, map_pow, hX, map_mul, map_pow, ← mul_sub]
  exact J.mul_mem_right _ (hn n le_rfl)

private theorem chart_complete_evaluation {A S : Type*} [CommRing A] [CommRing S] [UniformSpace S]
    [IsUniformAddGroup S] [IsTopologicalRing S] [CompleteSpace S] [T2Space S]
    (I : Ideal A) (hfg : I.FG) (E : A →+* S)
    (hE : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ a ∈ I ^ n, E a ∈ U) :
    ∃ φ : AdicCompletion I A →+* S,
      (∀ a, φ (algebraMap A (AdicCompletion I A) a) = E a) ∧
      ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
        ∀ x ∈ (I.map (algebraMap A (AdicCompletion I A))) ^ n, φ x ∈ U := by
  let _ : WithIdeal A := ⟨I⟩
  let F := algebraMap A (AdicCompletion I A)
  let _ : TopologicalSpace (AdicCompletion I A) := (I.map F).adicTopology
  have hI : IsAdic I := rfl
  have hc : Continuous E := continuous_of_continuousAt_zero E.toAddMonoidHom (by
    change Tendsto E (nhds 0) (nhds (E 0))
    rw [map_zero, I.hasBasis_nhds_zero_adic.tendsto_left_iff]
    exact fun U hU ↦ let ⟨n, hn⟩ := hE U hU; ⟨n, trivial, hn⟩)
  let e := IsAdic.completionEquivAdicCompletion hI hfg
  let ext := UniformSpace.Completion.extensionHom E hc
  let φ := ext.comp e.symm.toRingHom
  have hhome := IsAdic.isHomeomorph_completionEquivAdicCompletion hI hfg
  let h := hhome.homeomorph
  have hsymm (x : AdicCompletion I A) : h.symm x = e.symm x := by
    apply e.injective
    exact (h.apply_symm_apply x).trans (e.apply_symm_apply x).symm
  have hinv : Continuous (fun x ↦ e.symm x) := h.continuous_invFun.congr hsymm
  have hφ : Continuous φ := UniformSpace.Completion.continuous_extension.comp hinv
  refine ⟨φ, fun a ↦ ?_, fun U hU ↦ ?_⟩
  · simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e,
      IsAdic.completionEquivAdicCompletion_symm_algebraMap, ext,
      UniformSpace.Completion.extensionHom_coe]
  · have hx : φ ⁻¹' U ∈ nhds 0 := hφ.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using hU)
    obtain ⟨n, _, hn⟩ := (I.map F).hasBasis_nhds_zero_adic.mem_iff.mp hx
    exact ⟨n, hn⟩

private theorem chart_residue_factor (v : ChartPlace H) (M : IntegralModel c) :
    ∃ (d : ℕ) (z : PowerSeries (v.w.adicCompletionIntegers H)), 0 < d ∧ IsUnit z ∧
      divisionStep v M - PowerSeries.X ^ d * z ∈ Ideal.span {PowerSeries.C v.π} := by
  let V := v.w.adicCompletionIntegers H
  let f := divisionStep v M
  let r := IsLocalRing.residue V
  obtain ⟨n, u, _, hu₀, hu₁, he⟩ := chart_division_height v M
  let d := v.p ^ n
  let b := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) u
  have hb : u = PowerSeries.X * b := by
    rw [u.eq_shift_mul_X_add_const, hu₀, map_zero, add_zero, mul_comm]
  have hbu : IsUnit b := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact hu₁
  obtain ⟨w, hw⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective b
  have hwu : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    by_contra h
    have hzero : r w.constantCoeff = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    have hc := congrArg PowerSeries.constantCoeff hw
    rw [PowerSeries.constantCoeff_map, hzero] at hc
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hbu).ne_zero hc.symm
  have hd := pow_ne_zero n v.prime.ne_zero
  have hX : (PowerSeries.X ^ d : PowerSeries V).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hd]
  obtain ⟨σ, hσ⟩ := chart_subst_hom (.of_constantCoeff_zero' hX)
  refine ⟨d, σ w, pow_pos v.prime.pos _, hwu.map σ, ?_⟩
  apply Ideal.mem_span_singleton.mpr
  apply chart_dvd_of_map (chart_place_irreducible v).maximalIdeal_eq
  have he' : f.map r = u.subst (PowerSeries.X ^ d) := he
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ d : PowerSeries (IsLocalRing.ResidueField V)) :=
    .X_pow hd
  rw [map_mul, map_pow, PowerSeries.map_X, he', hσ, chart_map_subst r hX, hw,
    map_pow, PowerSeries.map_X, hb, PowerSeries.subst_mul hs, PowerSeries.subst_X hs]

/-- The division coordinate at each stage is topologically nilpotent for the tower ideal. -/
theorem chart_stage_radical (v : ChartPlace H) (M : IntegralModel c) (i : ℕ) :
    towerStage v.π (divisionStep v M) i PowerSeries.X ∈ (towerIdeal v.π (divisionStep v M)).radical := by
  let f := divisionStep v M
  obtain ⟨d, w, hd, hu, hred⟩ := chart_residue_factor v M
  let I := discIdeal v.π f
  have hI : discStage f 0 (PowerSeries.C v.π) ∈ I.radical :=
    Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _))
  have ht : discStage f 0 PowerSeries.X ∈ I.radical :=
    Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hx := (chart_radical_stages v.π f (chart_division_zeroCoeff v M) d
    hd w hu hred I hI i).mpr ht
  have hm := Ideal.map_radical_le (f := algebraMap (DiscUnion f) (AdicCompletion I (DiscUnion f)))
    (Ideal.mem_map_of_mem _ hx)
  rwa [chart_towerIdeal_map] at hm

/-- Substitution respects compatible plus-valued evaluations at consecutive stages. -/
theorem chart_eval_compatible {V S : Type*} [CommRing V] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] [IsLinearTopology S S]
    {f : PowerSeries V} (hf : f.constantCoeff = 0)
    {E G : PowerSeries V →+* S} (hC : ∀ b, E (PowerSeries.C b) = G (PowerSeries.C b))
    (hX : E f = G PowerSeries.X) (hnil : IsTopologicallyNilpotent (G PowerSeries.X))
    (P : PowerSeries V) : E (P.subst f) = G P := by
  obtain ⟨σ, hσ⟩ := chart_subst_hom (.of_constantCoeff_zero' hf)
  have hEq : E.comp σ = G := by
    refine chart_series_hom_ext_plus ?_ ?_ hnil
    · apply RingHom.ext
      intro b
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hσ, PowerSeries.subst_C]
      exact hC b
    · rw [RingHom.comp_apply, hσ, PowerSeries.subst_X (.of_constantCoeff_zero' hf)]
      exact hX
  rw [← hσ]
  exact RingHom.congr_fun hEq P

private theorem chart_disc_evaluation (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    ∃ e : DiscUnion (divisionStep v M) →+* W.test.plus,
      (∀ b, (e (discStage (divisionStep v M) 0 (PowerSeries.C b)) : W.test.carrier) = W.toV b) ∧
      (∀ n, (e (discStage (divisionStep v M) n PowerSeries.X) : W.test.carrier) =
        W.pt.coord ⟨v.p ^ n, pow_pos v.prime.pos n⟩) ∧
      IsTopologicallyNilpotent (e (discStage (divisionStep v M) 0 PowerSeries.X)) := by
  classical
  let V := v.w.adicCompletionIntegers H
  let S := W.test
  let f := divisionStep v M
  let pcoord (n : ℕ) : ℕ+ := ⟨v.p ^ n, pow_pos v.prime.pos n⟩
  let pp : ℕ+ := ⟨v.p, v.prime.pos⟩
  let y := fun n ↦ W.pt.coord (pcoord n)
  let j : V →+* S.plus := W.toV.codRestrict S.plus W.map_plus
  have hnil n : IsTopologicallyNilpotent (y n) := W.pt.isTopologicallyNilpotent _
  choose E hX hC hsum using fun n ↦ chart_eval_series_plus S j (hnil n)
  have hP (n : ℕ) : E (n + 1) f = E n PowerSeries.X := by
    apply Subtype.ext
    have hseries := hsum (n + 1) f
    have hm : pcoord n * pp = pcoord (n + 1) := by
      apply Subtype.ext
      exact (pow_succ v.p n).symm
    have h := W.pt.compat (pcoord n) pp
    have h' := W.test.hasSum_evalFormalEndo (M.action.act (pp : 𝓞 F)) _
      (W.pt.isTopologicallyNilpotent (pcoord n * pp))
    rw [← h] at h'
    rw [hX]
    apply hseries.unique
    convert h' using 1
    funext k
    rw [hm]
    dsimp only [f, divisionStep, localDiscMap]
    rw [PowerSeries.coeff_map]
    exact congrArg (· * y (n + 1) ^ k) (RingHom.congr_fun W.commutes _)
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have hEX (i : ℕ) : IsTopologicallyNilpotent (E i PowerSeries.X) := by
    have h : E i PowerSeries.X = ⟨y i, S.mem_plus_of_isTopologicallyNilpotent (hnil i)⟩ :=
      Subtype.ext (hX i)
    rw [h]
    exact S.isTopologicallyNilpotent_plus (hnil i)
  obtain ⟨e, he⟩ := chart_disc_lift f E fun i ↦
    chart_eval_compatible (chart_division_zeroCoeff v M)
      (fun b ↦ (hC (i + 1) b).trans (hC i b).symm) (hP i) (hEX i)
  exact ⟨e, fun b ↦ congrArg Subtype.val ((he 0 _).trans (hC 0 b)),
    fun n ↦ (congrArg Subtype.val (he n _)).trans (hX n),
    (he 0 PowerSeries.X).symm ▸ hEX 0⟩

private theorem chart_disc_continuous (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (e : DiscUnion (divisionStep v M) →+* W.test.plus)
    (he₀ : ∀ b, (e (discStage (divisionStep v M) 0 (PowerSeries.C b)) : W.test.carrier) = W.toV b)
    (hy0 : IsTopologicallyNilpotent (e (discStage (divisionStep v M) 0 PowerSeries.X))) :
    ∀ U ∈ nhds (0 : W.test.plus), ∃ n : ℕ,
      ∀ a ∈ discIdeal v.π (divisionStep v M) ^ n, e a ∈ U := by
  let V := v.w.adicCompletionIntegers H
  let f := divisionStep v M
  let S := W.test
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let I := discIdeal v.π f
  let j : V →+* S.plus := W.toV.codRestrict S.plus W.map_plus
  have hc : e (discStage f 0 (PowerSeries.C v.π)) = j v.π := Subtype.ext (he₀ _)
  have hπnil : IsTopologicallyNilpotent (j v.π) := by
    have htV : IsTopologicallyNilpotent v.π := by
      have hI := v.w.isAdic_maximalIdeal_adicCompletionIntegers (K := H)
      have hm : IsLocalRing.maximalIdeal V = Ideal.span {v.π} :=
        (TauCeti.isUniformizer_adicCompletion_iff.mpr v.uniformizer).is_generator
      rw [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
      exact fun n _ ↦ eventually_atTop.mpr ⟨n, fun m hnm ↦
        Ideal.pow_le_pow_right hnm (Ideal.pow_mem_pow (hm ▸ Ideal.mem_span_singleton_self _) m)⟩
    exact S.isTopologicallyNilpotent_plus (htV.map W.continuous_toV)
  intro U hU
  obtain ⟨J, hJ, hJU⟩ := (IsLinearTopology.hasBasis_open_ideal (R := S.plus)).mem_iff.mp hU
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hπnil.eventually (hJ.mem_nhds (Ideal.zero_mem J)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hy0.eventually (hJ.mem_nhds (Ideal.zero_mem J)))
  refine ⟨a + b, fun z hz ↦ hJU ?_⟩
  have hm : I ^ (a + b) ≤ J.comap e := by
    dsimp only [I, discIdeal]
    rw [Ideal.span_insert]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, hc]
      exact ha a le_rfl
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
      exact hb b le_rfl
  exact hm hz

private theorem chart_eval_unique (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    {φ ψ : CompletedTower v.π (divisionStep v M) →+* W.test.carrier}
    (hEval : IsTowerEvaluation v W φ) (hψ : IsTowerEvaluation v W ψ) : ψ = φ := by
  let f := divisionStep v M
  let S := W.test
  let A := DiscUnion f
  let I := discIdeal v.π f
  let J := towerIdeal v.π f
  let _ : TopologicalSpace (CompletedTower v.π f) := J.adicTopology
  have cont (τ : CompletedTower v.π f →+* S.carrier) (hτ : IsTowerEvaluation v W τ) :
      Continuous τ := continuous_of_continuousAt_zero τ (by
    change Tendsto τ (nhds 0) (nhds (τ 0))
    rw [map_zero, J.hasBasis_nhds_zero_adic.tendsto_left_iff]
    exact fun U hU ↦ let ⟨n, hn⟩ := hτ.continuous U hU; ⟨n, trivial, hn⟩)
  have hdiff : ∀ U ∈ nhds (0 : S.carrier), ∃ n : ℕ,
      ∀ x ∈ J ^ n, ψ x - φ x ∈ U := by
    have h := ((cont ψ hψ).sub (cont φ hEval)).continuousAt (x := 0)
    change Tendsto (fun x ↦ ψ x - φ x) (nhds 0) (nhds (ψ 0 - φ 0)) at h
    rw [map_zero, map_zero, sub_self, J.hasBasis_nhds_zero_adic.tendsto_left_iff] at h
    exact fun U hU ↦ let ⟨n, _, hn⟩ := h U hU; ⟨n, hn⟩
  have hstage (i : ℕ) : ψ.comp (towerStage v.π f i) = φ.comp (towerStage v.π f i) := by
    apply chart_series_hom_ext
    · apply RingHom.ext
      intro b
      have h : towerStage v.π f i (PowerSeries.C b) = towerStage v.π f 0 (PowerSeries.C b) :=
        congrArg (algebraMap A (AdicCompletion I A)) (chart_discStage_const f b i)
      simp only [RingHom.comp_apply, h]
      exact (hψ.constants b).trans (hEval.constants b).symm
    · exact (hψ.coord i).trans (hEval.coord i).symm
    · intro U hU
      obtain ⟨n, hn⟩ := hdiff U hU
      obtain ⟨m, hm⟩ := chart_stage_radical v M i
      refine ⟨m * n, fun P ↦ hn _ ?_⟩
      rw [map_mul, map_pow, pow_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)
  apply RingHom.ext
  intro x
  apply chart_eq_of_sub_mem
  intro U hU
  obtain ⟨n, hn⟩ := hdiff U hU
  obtain ⟨i, P, hmem⟩ := chart_stage_approx v.π f x n
  have h := hn _ hmem
  rw [map_sub ψ, map_sub φ,
    show ψ (towerStage v.π f i P) = φ (towerStage v.π f i P) from RingHom.congr_fun (hstage i) P,
    sub_sub_sub_cancel_right] at h
  exact h

end EvaluationHelpers

/-- Paper: Complete IV.1.4.1, p. 385. The prime-to-p coordinates are redundant.
Every integral local test induces a unique continuous evaluation. -/
theorem existsUnique_towerEvaluation (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    ∃! φ, IsTowerEvaluation v W φ := by
  let S := W.test
  let f := divisionStep v M
  let I := discIdeal v.π f
  obtain ⟨e, he₀, heX, hnil⟩ := chart_disc_evaluation v W
  have hcont := chart_disc_continuous v W e he₀ hnil
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  obtain ⟨E', hE', hE'cont⟩ :=
    chart_complete_evaluation I (Submodule.fg_span (Set.toFinite _)) e hcont
  let φ : CompletedTower v.π f →+* S.carrier := S.plus.subtype.comp E'
  have hEval : IsTowerEvaluation v W φ := by
    constructor
    · intro b
      exact (congrArg Subtype.val (hE' (discStage f 0 (PowerSeries.C b)))).trans (he₀ b)
    · intro n
      exact (congrArg Subtype.val (hE' (discStage f n PowerSeries.X))).trans (heX n)
    · intro U hU
      have hU' : Subtype.val ⁻¹' U ∈ nhds (0 : S.plus) :=
        continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
      obtain ⟨n, hn⟩ := hE'cont _ hU'
      rw [chart_towerIdeal_map] at hn
      exact ⟨n, hn⟩
  exact ⟨φ, hEval, fun _ hψ ↦ chart_eval_unique v W hEval hψ⟩

/-- The value of the n-th compatible p-power root of the chosen t. -/
@[expose] def TowerParameter.root (T : TowerParameter v M) (W : IntegralLocalTest M v.w)
    (n : ℕ) : W.test.carrier :=
  (existsUnique_towerEvaluation v W).exists.choose
    (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) n PowerSeries.X))

section PunctureHelpers

open Filter Topology

/-- The units of a uniform Tate test form an open subset. -/
theorem chart_unit_open {B : Type u} [CommRing B] (S : UniformTateTest B) :
    IsOpen {x : S.carrier | IsUnit x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  let g := fun z : S.carrier ↦ (↑u⁻¹ : S.carrier) * z - 1
  have hg : Continuous g := (continuous_const.mul continuous_id).sub continuous_const
  refine ⟨g ⁻¹' {z | IsTopologicallyNilpotent z}, ?_,
    Huber.isOpen_setOf_isTopologicallyNilpotent.preimage hg, ?_⟩
  · intro z hz
    have hu := (show IsTopologicallyNilpotent (g z) from hz).isUnit_one_add
    have he : 1 + g z = (↑u⁻¹ : S.carrier) * z := by dsimp only [g]; abel
    rw [he] at hu
    exact isUnit_of_mul_isUnit_right hu
  · show IsTopologicallyNilpotent (g u)
    dsimp only [g]
    rw [Units.inv_mul, sub_self]
    exact IsTopologicallyNilpotent.zero

private theorem chart_exists_unit_pcoord (v : ChartPlace H) (M : IntegralModel c)
    (W : IntegralLocalTest M v.w) :
    ∃ i : ℕ, IsUnit (W.pt.coord ⟨v.p ^ i, pow_pos v.prime.pos i⟩) := by
  obtain ⟨m, hm⟩ := W.pt.exists_isUnit
  obtain ⟨i, r, hr, hmr⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.pos.ne' v.p v.prime.ne_one
  have hrp : 0 < r := Nat.pos_of_ne_zero (fun h ↦ hr (h.symm ▸ dvd_zero v.p))
  let n : ℕ+ := ⟨v.p ^ i, pow_pos v.prime.pos i⟩
  let b : ℕ+ := ⟨r, hrp⟩
  have hnb : n * b = m := Subtype.ext hmr.symm
  let V := v.w.adicCompletionIntegers H
  let j : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨E, hX, _, hsum⟩ :=
    chart_eval_series_plus W.test j (W.pt.isTopologicallyNilpotent m)
  let P := localDiscMap v.w (M.action.act (b : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := by
    dsimp only [P, localDiscMap]
    rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
  let Q : PowerSeries V := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) P
  have he : P = Q * PowerSeries.X := by
    rw [P.eq_shift_mul_X_add_const, hP₀, map_zero, add_zero]
  have hchar : residueChar v.w = v.p := by
    have hp : (v.p : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr v.above
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v.w) v.prime).mp
      ((CharP.cast_eq_zero_iff _ (residueChar v.w) v.p).mp hp)
  have hrunit : IsUnit (r : V) := by
    apply (v.w.isUnit_natCast_adicCompletionIntegers_iff r).mpr
    intro h
    have hz : (r : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact hr (hchar ▸ (CharP.cast_eq_zero_iff _ (residueChar v.w) r).mp hz)
  have huQ : IsUnit Q := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    dsimp only [Q, P, localDiscMap]
    rw [PowerSeries.constantCoeff_mk, zero_add, PowerSeries.coeff_map, M.action.coeff_one_act,
      map_natCast, map_natCast]
    exact hrunit
  have hcoord : (E P : W.test.carrier) = W.pt.coord n := by
    have h := W.pt.compat n b
    have h' := W.test.hasSum_evalFormalEndo (M.action.act (b : 𝓞 F)) _
      (W.pt.isTopologicallyNilpotent (n * b))
    rw [← h] at h'
    apply (hsum P).unique
    convert h' using 1
    funext k
    rw [hnb]
    dsimp only [P, localDiscMap]
    rw [PowerSeries.coeff_map]
    exact congrArg (· * W.pt.coord m ^ k) (RingHom.congr_fun W.commutes _)
  refine ⟨i, ?_⟩
  rw [← hcoord, he, map_mul, Subring.coe_mul, hX]
  exact ((huQ.map E).map W.test.plus.subtype).mul hm

private theorem chart_ideal_prime_from_root {V S : Type*} [CommRing V] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] (π : V) (f : PowerSeries V)
    {p : ℕ} (hp : p ≠ 0)
    (e : CompletedTower π (PowerSeries.X ^ p) ≃+* CompletedTower π f)
    (he : (towerIdeal π (PowerSeries.X ^ p)).map e.toRingHom ≤ towerIdeal π f)
    (aug : CompletedTower π f →+* V)
    (hdiv : ∀ n P, aug (towerStage π f n P) = P.constantCoeff)
    (hroot : ∀ n P, aug (e (towerStage π (PowerSeries.X ^ p) n P)) = P.constantCoeff)
    (φ : CompletedTower π f →+* S)
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ towerIdeal π f ^ n, φ x ∈ U)
    (J : Ideal S) (hJ : J.IsPrime) (hcl : IsClosed (J : Set S))
    (h0 : φ (e (towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X)) ∈ J) (i : ℕ) :
    φ (towerStage π f i PowerSeries.X) ∈ J := by
  let b : PowerSeries V := PowerSeries.X ^ p
  let ψ := φ.comp e.toRingHom
  have hψ := chart_continuous_comp e.toRingHom φ (towerIdeal π b) (towerIdeal π f) he hφ
  have hroots (j : ℕ) : ψ (towerStage π b j PowerSeries.X) ∈ J := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      exact hJ.mem_of_pow_mem p ((chart_root_stage_pow π hp ψ j).symm ▸ ih)
  have h := chart_aug_mem_closed π b (aug.comp e.toRingHom) hroot ψ hψ J hcl hroots
    (e.symm (towerStage π f i PowerSeries.X))
    (by rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, hdiv, PowerSeries.constantCoeff_X])
  simpa only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] using h

/-- A continuous evaluation takes the ideal of definition to topologically nilpotent elements. -/
theorem chart_mem_ideal_nilpotent_eval {A S : Type*} [CommRing A] [CommRing S]
    [TopologicalSpace S] (I : Ideal A) (φ : A →+* S)
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, φ x ∈ U)
    (x : A) (hx : x ∈ I) : IsTopologicallyNilpotent (φ x) := by
  intro U hU
  obtain ⟨n, hn⟩ := hφ U hU
  refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
  simpa only [map_pow] using hn (x ^ m) (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hx m))

end PunctureHelpers

/-- Paper: Complete IV.1.4.1, p. 385. Deleting the common zero makes t a
topologically nilpotent unit, with no such requirement on h itself. -/
theorem TowerParameter.punctured (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    Huber.IsPseudoUniformizer (T.root W 0) := by
  let f := divisionStep v M
  let b : PowerSeries (v.w.adicCompletionIntegers H) := PowerSeries.X ^ v.p
  let φ : CompletedTower v.π f →+* W.test.carrier :=
    (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have he := chart_parameter_map_ideal T
  let t := towerStage v.π b 0 PowerSeries.X
  have hnil : IsTopologicallyNilpotent (T.root W 0) :=
    chart_mem_ideal_nilpotent_eval (towerIdeal v.π b) (φ.comp T.equiv.toRingHom)
      (chart_continuous_comp T.equiv.toRingHom φ _ _ he hφ.continuous) t
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine Huber.isPseudoUniformizer_iff.mpr ⟨?_, hnil⟩
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (Ideal.span {T.root W 0})
    (Ideal.span_singleton_eq_top.not.mpr h)
  let := hJ
  have hcl := Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open W.test) J
  have h0 : φ (T.equiv t) ∈ J := hle (Ideal.mem_span_singleton_self _)
  obtain ⟨i, hi⟩ := chart_exists_unit_pcoord v M W
  have hi' := chart_ideal_prime_from_root v.π f v.prime.ne_zero T.equiv he T.aug
    T.aug_division T.aug_roots φ hφ.continuous J hJ.isPrime hcl h0 i
  rw [hφ.coord] at hi'
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ hi' hi)

/-- Paper: Complete IV.1.4.1, p. 385. The lifted roots are multiplicatively compatible. -/
theorem TowerParameter.root_pow (T : TowerParameter v M) (W : IntegralLocalTest M v.w) (n : ℕ) :
    T.root W (n + 1) ^ v.p = T.root W n := by
  have h := towerStage_succ v.π (PowerSeries.X ^ v.p) n PowerSeries.X
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow v.prime.ne_zero), map_pow] at h
  rw [root, root, ← map_pow, ← map_pow, h]

/-- Paper: Complete IV.1.4.1, p. 385. The first lifted coordinate has the
same reduction as h on every test. In particular at π = 0 they agree. -/
theorem TowerParameter.root_mod_pi (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    W.toV v.π ∣ T.root W 0 - W.pt.coord 1 := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have he : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have h := map_dvd φ (Ideal.mem_span_singleton.mp T.mod_pi)
  rw [map_sub, he.constants, he.coord] at h
  exact h

theorem TowerParameter.root_special (T : TowerParameter v M) (W : IntegralLocalTest M v.w)
    (h : W.toV v.π = 0) : T.root W 0 = W.pt.coord 1 := by
  have hd := T.root_mod_pi W
  rw [h, zero_dvd_iff, sub_eq_zero] at hd
  exact hd

/-- Paper: Complete IV.1.4.1, p. 385. On field-valued points of the
unpunctured completed tower, t vanishes exactly at the common zero of all
the p-division coordinates. -/
theorem TowerParameter.zero_iff (T : TowerParameter v M) {L : Type u} [Field L]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (φ : CompletedTower v.π (divisionStep v M) →+* L)
    (hφ : ∀ U ∈ nhds (0 : L), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U) :
    φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X)) = 0 ↔
      ∀ n, φ (towerStage v.π (divisionStep v M) n PowerSeries.X) = 0 := by
  have hclosed : IsClosed ((⊥ : Ideal L) : Set L) := isClosed_singleton
  constructor
  · intro h i
    exact Ideal.mem_bot.mp (chart_ideal_prime_from_root v.π (divisionStep v M)
      v.prime.ne_zero T.equiv (chart_parameter_map_ideal T) T.aug T.aug_division T.aug_roots
      φ hφ ⊥ inferInstance hclosed (Ideal.mem_bot.mpr h) i)
  · intro h
    exact Ideal.mem_bot.mp (chart_aug_mem_closed v.π (divisionStep v M) T.aug
      T.aug_division φ hφ ⊥ hclosed (fun i ↦ Ideal.mem_bot.mpr (h i)) _
      ((T.aug_roots 0 PowerSeries.X).trans PowerSeries.constantCoeff_X))

end Masullo.PartIV.Chapter1
