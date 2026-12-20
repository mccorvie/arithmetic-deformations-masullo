module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Operators
import Masullo.PartIII.Chapter4.LubinTateCrystals.Examples_Imports

/-! Complete, Part III, Chapter 4, Examples III.4.3.4.3 and III.4.3.4.4 (PDF p. 333; TeX lines
29944–30034).

* `multiplicative_dividedBasis`, `jackson_addition`, `multiplicative_operators`,
  `jackson_exponential_not_section`, `no_exponential_operatorSystem`: Example III.4.3.4.3.
* `UnipotentExtension`, `exists_unipotentExtension`, `unipotentExtension_not_split`:
  Example III.4.3.4.4. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory
open scoped Simplicial nonZeroDivisors

/-! ### The polynomial line -/

section Line

variable {H : Type} [Field H] [NumberField H] {X : (smoothBSchemes H).FullSubcategory}

/-- Paper: Complete Examples III.4.3.4.3–III.4.3.4.4, p. 333. The usual presentation of the line:
there is one generator `x`, and `R` is the polynomial algebra `B[x]`. -/
@[expose] def IsLinePresentation (P : Presentation X) (x : P.U) : Prop :=
  (∀ y, y = x) ∧ Function.Bijective (Polynomial.aeval (R := 𝓞 H) (P.coord x))

/-- A function on `X`, recorded by its restrictions to the charts of the presentations. -/
structure GlobalFunction (X : (smoothBSchemes H).FullSubcategory) where
  val : ∀ P : Presentation X, P.ring
  restrict {P Q : Presentation X} (f : Presentation.Hom Q P) : f.y.left.unop.hom (val P) = val Q

section ForkLineHelpers

open CategoryTheory.Limits Opposite AlgebraicGeometry

/-- The structure map of the polynomial line. -/
private def fkL_map (H : Type) [Field H] [NumberField H] :
    CommRingCat.of (𝓞 H) ⟶ CommRingCat.of (Polynomial (𝓞 H)) :=
  CommRingCat.ofHom (Polynomial.C : 𝓞 H →+* Polynomial (𝓞 H))

/-- The polynomial line over `B`. -/
private def fkL_line (H : Type) [Field H] [NumberField H] :
    (smoothBSchemes H).FullSubcategory where
  obj := Over.mk (Scheme.Spec.map (fkL_map H).op)
  property := by
    change Smooth (Spec.map (fkL_map H))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    have h : (algebraMap (𝓞 H) (Polynomial (𝓞 H))).Smooth :=
      by
      have : Algebra.FormallySmooth (𝓞 H) (Polynomial (𝓞 H)) := inferInstance
      have : Algebra.FinitePresentation (𝓞 H) (Polynomial (𝓞 H)) := inferInstance
      exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
    exact h

private theorem fkL_etale_id (Y : Scheme.{0}) : Etale (𝟙 Y) := inferInstance

private def fkL_chart (H : Type) [Field H] [NumberField H] :
    (fkL_line H).obj.left.AffineEtale :=
  letI R : CommRingCat := CommRingCat.of (Polynomial (𝓞 H))
  @Scheme.AffineEtale.mk (Spec R) R (𝟙 (Spec R)) (fkL_etale_id (Spec R))

private theorem fkL_preimage (H : Type) [Field H] [NumberField H] :
    Scheme.Spec.preimage ((fkL_chart H).hom ≫ (fkL_line H).obj.hom) = (fkL_map H).op := by
  apply Scheme.Spec.map_injective
  rw [Functor.map_preimage]
  exact Category.id_comp _

private theorem fkL_algebraMap (H : Type) [Field H] [NumberField H] (b : 𝓞 H) :
    (Scheme.Spec.preimage ((fkL_chart H).hom ≫ (fkL_line H).obj.hom)).unop.hom b =
      (Polynomial.C b : Polynomial (𝓞 H)) := by
  rw [fkL_preimage]
  rfl

private theorem fkL_gen (H : Type) [Field H] [NumberField H] :
    letI : Algebra (𝓞 H) (fkL_chart H).left.unop :=
      (Scheme.Spec.preimage ((fkL_chart H).hom ≫ (fkL_line H).obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (({(Polynomial.X : Polynomial (𝓞 H))} :
      Finset (fkL_chart H).left.unop) : Set (fkL_chart H).left.unop) = ⊤ := by
  let : Algebra (𝓞 H) (fkL_chart H).left.unop :=
    (Scheme.Spec.preimage ((fkL_chart H).hom ≫ (fkL_line H).obj.hom)).unop.hom.toAlgebra
  refine eq_top_iff.mpr fun p _ ↦ ?_
  let A := Algebra.adjoin (𝓞 H) (({(Polynomial.X : Polynomial (𝓞 H))} :
      Finset (fkL_chart H).left.unop) : Set (fkL_chart H).left.unop)
  have hX : (Polynomial.X : Polynomial (𝓞 H)) ∈ A.toSubring :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  have hC (b : 𝓞 H) : (Polynomial.C b : Polynomial (𝓞 H)) ∈ A.toSubring := by
    rw [← fkL_algebraMap H b]
    exact A.algebraMap_mem b
  have h (q : Polynomial (𝓞 H)) : q ∈ A.toSubring := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => exact A.toSubring.add_mem hp hq
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact A.toSubring.mul_mem (hC b) (A.toSubring.pow_mem hX n)
  exact h p

private def fkL_presentation (H : Type) [Field H] [NumberField H] : Presentation (fkL_line H) :=
  ⟨fkL_chart H, {(Polynomial.X : Polynomial (𝓞 H))}, fkL_gen H⟩

private def fkL_gen₀ (H : Type) [Field H] [NumberField H] : (fkL_presentation H).U :=
  ⟨(Polynomial.X : Polynomial (𝓞 H)), Finset.mem_singleton_self _⟩

private theorem fkL_w {T : Scheme.{0}} {W W' : T.AffineEtale} (g : W' ⟶ W) :
    Spec.map g.left.unop ≫ W.hom = W'.hom := by simpa using g.w

private def fkL_coordinate (H : Type) [Field H] [NumberField H] : GlobalFunction (fkL_line H) where
  val P := (Scheme.Spec.preimage (X := P.Y.left)
    (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) P.Y.hom).unop.hom Polynomial.X
  restrict {P Q} f := by
    have h : f.y.left ≫ Scheme.Spec.preimage (X := P.Y.left)
        (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) P.Y.hom =
        Scheme.Spec.preimage (X := Q.Y.left)
          (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) Q.Y.hom := by
      apply Scheme.Spec.map_injective
      refine (CategoryTheory.Functor.map_comp Scheme.Spec _ _).trans ?_
      refine (congrArg (Scheme.Spec.map f.y.left ≫ ·) (Functor.map_preimage Scheme.Spec _)).trans ?_
      exact (fkL_w f.y).trans (Functor.map_preimage Scheme.Spec _).symm
    rw [← h]
    rfl

private theorem fkL_coordinate_val (H : Type) [Field H] [NumberField H] :
    (fkL_coordinate H).val (fkL_presentation H) = (fkL_presentation H).coord (fkL_gen₀ H) := by
  have h : Scheme.Spec.preimage (X := (fkL_chart H).left)
      (Y := op (CommRingCat.of (Polynomial (𝓞 H)))) (fkL_chart H).hom = 𝟙 _ := by
    apply Scheme.Spec.map_injective
    exact (Functor.map_preimage Scheme.Spec _).trans
      (CategoryTheory.Functor.map_id Scheme.Spec _).symm
  exact congrArg (fun k ↦ k.unop.hom (Polynomial.X : Polynomial (𝓞 H))) h

private theorem fkL_isLine (H : Type) [Field H] [NumberField H] :
    IsLinePresentation (fkL_presentation H) (fkL_gen₀ H) := by
  refine ⟨fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2), ?_⟩
  have h : ∀ p : Polynomial (𝓞 H),
      Polynomial.aeval (R := 𝓞 H) ((fkL_presentation H).coord (fkL_gen₀ H)) p =
        (show (fkL_presentation H).ring from p) := by
    intro p
    let e : Polynomial (𝓞 H) →+* (fkL_presentation H).ring := RingHom.id (Polynomial (𝓞 H))
    have he : (Polynomial.aeval (R := 𝓞 H)
        ((fkL_presentation H).coord (fkL_gen₀ H))).toRingHom = e := by
      refine Polynomial.ringHom_ext (fun b ↦ ?_) ?_
      · exact (Polynomial.aeval_C _ b).trans (fkL_algebraMap H b)
      · exact Polynomial.aeval_X _
    exact DFunLike.congr_fun he p
  exact ⟨fun p q hpq ↦ (h p).symm.trans (hpq.trans (h q)), fun p ↦ ⟨p, h p⟩⟩

end ForkLineHelpers

/-- The affine line has a usual presentation, and its coordinate is a function on it. -/
theorem exists_linePresentation (H : Type) [Field H] [NumberField H] :
    ∃ (X : (smoothBSchemes H).FullSubcategory) (P : Presentation X) (x : P.U)
      (ξ : GlobalFunction X), IsLinePresentation P x ∧ ξ.val P = P.coord x :=
  ⟨fkL_line H, fkL_presentation H, fkL_gen₀ H, fkL_coordinate H, fkL_isLine H,
    fkL_coordinate_val H⟩

end Line

/-! ### Example III.4.3.4.3: the multiplicative group -/

section Multiplicative

local notation "B" => 𝓞 ℚ
local notation "S" => PowerSeries (𝓞 ℚ)

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Example III.4.3.4.3, p. 333. The series `q`.

Deviation: in the canonical parameter `X` of Example III.1.2.2.5 one has `q = 1 - X`. The paper
writes `q = 1 + h` here, so its `h` is `-X`. -/
@[expose] def qSeries : PowerSeries (𝓞 ℚ) := 1 - PowerSeries.X

section fkDMult

private theorem fkD_sigma (g : Ground ℚ ℚ) (I : (Ideal (𝓞 ℚ))⁰) : g.sigma I = 1 := by
  apply AlgEquiv.ext
  intro a
  have he := (g.sigma I).commutes a
  simpa only [Algebra.algebraMap_self_apply, AlgEquiv.one_apply] using he

private theorem fkD_pair_congr {g g' : Ground ℚ ℚ} (c : CoherentGenerators g)
    (c' : CoherentGenerators g') (h : ∀ v, c.pi v = c'.pi v)
    (vs : List (HeightOneSpectrum (𝓞 ℚ))) :
    (primePairProduct c vs).1 = (primePairProduct c' vs).1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (primePairProduct c vs).1 =
      c'.pi v * RingOfIntegers.mapAlgEquiv (g'.sigma (primeIdeal v)) (primePairProduct c' vs).1
    rw [fkD_sigma, fkD_sigma, ih, h]

private theorem fkD_principalizer_congr {g g' : Ground ℚ ℚ} (c : CoherentGenerators g)
    (c' : CoherentGenerators g') (h : ∀ v, c.pi v = c'.pi v) (I : (Ideal (𝓞 ℚ))⁰) :
    idealPrincipalizer c I = idealPrincipalizer c' I :=
  fkD_pair_congr c c' h _

private theorem fkD_log_congr {g g' : Ground ℚ ℚ} (c : CoherentGenerators g)
    (c' : CoherentGenerators g') (h : ∀ v, c.pi v = c'.pi v) : idealLog c = idealLog c' := by
  rw [idealLog, idealLog, idealSum, idealSum]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [fkD_principalizer_congr c c' h I]

private theorem fkD_rat (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) :
    (∀ I, idealPrincipalizer c I = (Ideal.absNorm I.val : 𝓞 ℚ)) ∧
      groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  obtain ⟨g', c', hpi, _, hI, _, _, hgr⟩ := rationalExample
  have h : ∀ v, c.pi v = c'.pi v := fun v ↦ (hc v).trans (hpi v).symm
  refine ⟨fun I ↦ (fkD_principalizer_congr c c' h I).trans (hI I), ?_⟩
  rw [← hgr, groupSeries, groupSeries]
  congr 1
  · rw [fkD_log_congr c c' h]
  · exact PowerSeries.substInvOfIsUnit_congr (fkD_log_congr c c' h) _ _

private theorem fkD_act_nat {A : Type*} [CommRing A] {G : FormalGroup A}
    (ρ : TauCeti.FormalModule A G)
    (hlaw : G.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (n : ℕ) :
    (ρ.act (n : A)).toPowerSeries = 1 - (1 - PowerSeries.X) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ρ.act_zero, pow_zero, sub_self]
  | succ n ih =>
    have h1 : (ρ.act 1).toPowerSeries = PowerSeries.X := by
      rw [ρ.act_one]
      exact TauCeti.FormalGroupHom.id_toPowerSeries G
    rw [Nat.cast_succ, ρ.act_add, h1, hlaw, ih]
    have hA0 : (1 - (1 - PowerSeries.X : PowerSeries A) ^ n).constantCoeff = 0 := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X,
        sub_zero, one_pow, sub_self]
    have hsub : MvPowerSeries.HasSubst
        (![1 - (1 - PowerSeries.X : PowerSeries A) ^ n, PowerSeries.X] :
          Fin 2 → PowerSeries A) :=
      MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hA0) PowerSeries.HasSubst.X'
    rw [MvPowerSeries.subst_sub hsub, MvPowerSeries.subst_add hsub, MvPowerSeries.subst_mul hsub,
      MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub]
    change (1 - (1 - PowerSeries.X) ^ n) + PowerSeries.X -
        (1 - (1 - PowerSeries.X) ^ n) * PowerSeries.X = 1 - (1 - PowerSeries.X) ^ (n + 1)
    ring

private theorem fkD_X_mul_geom (p : ℕ) :
    (PowerSeries.X : PowerSeries (𝓞 ℚ)) * ∑ k ∈ Finset.range p, qSeries ^ k =
      1 - qSeries ^ p := by
  have h := geom_sum_mul_neg (qSeries) p
  rw [show (1 : PowerSeries (𝓞 ℚ)) - qSeries = PowerSeries.X from sub_sub_cancel _ _, mul_comm] at h
  exact h

private theorem fkD_act (M : IntegralModel c) (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    (n : ℕ) : (M.action.act (n : 𝓞 ℚ)).toPowerSeries = 1 - qSeries ^ n := by
  refine fkD_act_nat M.action ?_ n
  have hmap : M.law.toPowerSeries.map (algebraMap (𝓞 ℚ) ℚ) =
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (𝓞 ℚ)).map
        (algebraMap (𝓞 ℚ) ℚ) := by
    rw [M.law_map, (fkD_rat hc).2, map_sub, map_add, map_mul, MvPowerSeries.map_X,
      MvPowerSeries.map_X]
  apply MvPowerSeries.ext
  intro m
  apply RingOfIntegers.coe_injective
  have h := congrArg (MvPowerSeries.coeff m) hmap
  rwa [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h

/-- With `π_p = p` the series `s_n` is `[n]_q`. -/
private theorem fkD_intQuotient (M : IntegralModel c)
    (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) (n : ℕ) :
    M.intQuotient (n : ℤ) = ∑ k ∈ Finset.range n, qSeries ^ k := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := 𝓞 ℚ))
  rw [M.X_mul_intQuotient, Int.cast_natCast, fkD_act M hc, fkD_X_mul_geom]

/-- With `π_p = p` the isogeny of an ideal of norm `n` is `1 - q^n`. -/
private theorem fkD_idealHom (M : IntegralModel c)
    (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) (I : (Ideal (𝓞 ℚ))⁰) :
    (M.idealHom I).toPowerSeries = 1 - qSeries ^ I.val.absNorm := by
  have htwist : (idealLog c).map (g.sigma I).toRingHom = idealLog c := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, fkD_sigma]
    rfl
  have hisog : isogenySeries c I = scalarSeries c (I.val.absNorm : 𝓞 ℚ) := by
    have hl : ((idealPrincipalizer c I : 𝓞 ℚ) : ℚ) =
        algebraMap (𝓞 ℚ) ℚ (I.val.absNorm : 𝓞 ℚ) := by rw [(fkD_rat hc).1]
    rw [isogenySeries, scalarSeries]
    dsimp only
    rw [hl]
    congr 1
    exact PowerSeries.substInvOfIsUnit_congr htwist _ _
  rw [← fkD_act M hc]
  apply PowerSeries.map_injective (algebraMap (𝓞 ℚ) ℚ) RingOfIntegers.coe_injective
  rw [M.idealHom_map, hisog, M.action_map]

/-- With `π_p = p` the division factor `d_{v,j+1}` is `[p]` at `q^{p^j}`. -/
private theorem fkD_divisionFactor (M : IntegralModel c)
    (hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 ℚ)) (j : ℕ) :
    M.divisionFactor v (j + 1) =
      ∑ k ∈ Finset.range v.asIdeal.absNorm, (qSeries ^ v.asIdeal.absNorm ^ j) ^ k := by
  have hN : ∀ i, (primeIdeal v ^ i).val.absNorm = v.asIdeal.absNorm ^ i := fun i ↦ by
    rw [SubmonoidClass.coe_pow, map_pow]
    rfl
  have hi : ∀ i, M.iteratedIsogeny v i = 1 - qSeries ^ v.asIdeal.absNorm ^ i := fun i ↦ by
    rw [M.iteratedIsogeny_eq_idealHom, fkD_idealHom M hc, hN]
  have h := M.iteratedIsogeny_mul_divisionFactor v j
  have hne : M.iteratedIsogeny v j ≠ 0 := by
    intro h0
    have hn : v.asIdeal.absNorm ^ j ≠ 0 :=
      pow_ne_zero _ (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot))
    have h1 := congrArg (PowerSeries.coeff 1) ((hi j).symm.trans h0)
    rw [← fkD_X_mul_geom, ← zero_add 1, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_sum, map_zero] at h1
    simp only [qSeries, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
    exact hn h1
  apply mul_left_cancel₀ hne
  rw [h, hi, hi, mul_comm, geom_sum_mul_neg, ← pow_mul, pow_succ]

private theorem fkD_geom_constantCoeff (n : ℕ) :
    (∑ k ∈ Finset.range n, qSeries ^ k).constantCoeff = (n : 𝓞 ℚ) := by
  rw [map_sum]
  simp only [qSeries, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem fkD_prime_not_isUnit {p : ℕ} (hp : p.Prime) : ¬ IsUnit (p : 𝓞 ℚ) := by
  intro hu
  have hn := hu.map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast] at hn
  have hn0 : Module.finrank ℤ (𝓞 ℚ) ≠ 0 := Module.finrank_pos.ne'
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((isUnit_pow_iff hn0).mp hn)

private theorem fkD_place {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal.absNorm = p := by
  have hI_norm : (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hI_prime : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (hI_norm.symm ▸ hp)
  exact ⟨⟨_, hI_prime, fun h ↦ hp.ne_zero (by rwa [h, Ideal.absNorm_bot, eq_comm] at hI_norm)⟩,
    hI_norm⟩

end fkDMult

/-- Paper: Complete Example III.4.3.4.3, p. 333. With `π_p = p` at every prime the factorial `n!_G`
is `[n]_q!`. -/
theorem formalFactorial_eq_qFactorial (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) (n : ℕ) :
    formalFactorial M n = ∏ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range i, qSeries ^ k :=
  Finset.prod_congr rfl fun i _ ↦ fkD_intQuotient M _hc i

/-- Paper: Complete Example III.4.3.4.3, p. 333. The numerator `∏_{i < n} (Y - q^i X)` of
`U_n(X, Y)`. The variable `j` is `X` and the variable `k` is `Y`. -/
@[expose] def jacksonProduct {ι : Type} (j k : ι) (n : ℕ) : MvPolynomial ι S :=
  ∏ i ∈ Finset.range n, (MvPolynomial.X k - MvPolynomial.C (qSeries ^ i) * MvPolynomial.X j)

/-- Paper: Complete Example III.4.3.4.3, p. 333. We can take `W_n = e_n U_n` in
Lemma III.4.3.2.1, where `e_n = [n]_q! / b_n` is a unit with value one at `q = 1`. In terms of the
numerators, `b_n W_n = [n]_q! U_n = ∏_{i < n} (Y - q^i X)`. -/
@[expose] def IsMultiplicativeBasis (W : DividedBasis M) (e : ℕ → Sˣ) : Prop :=
  ∀ n, (e n : S) * factorialSeries M n = formalFactorial M n ∧
    (e n : S).constantCoeff = 1 ∧ W.num n = jacksonProduct 0 1 n

theorem multiplicative_dividedBasis (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) :
    ∃ (W : DividedBasis M) (e : ℕ → Sˣ), IsMultiplicativeBasis M W e := by sorry

/-- Paper: Complete Example III.4.3.4.3, p. 333. The polynomial `U_n(X_j, X_k)` over the fraction
field of `S`. -/
@[expose] def jacksonDivided {ι : Type} (j k : ι) (n : ℕ) : MvPolynomial ι (FractionRing S) :=
  MvPolynomial.C (algebraMap S (FractionRing S)
    (∏ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range i, qSeries ^ k))⁻¹ *
      (jacksonProduct j k n).map (algebraMap S (FractionRing S))

section fkDJackson

/-- The addition formula for divided Jackson products, over a ring where the `[n]` are units. -/
private theorem fkD_addition {K R : Type*} [Field K] [CommRing R] [Algebra K R] (q : K)
    (hq : ∀ n, ∑ k ∈ Finset.range (n + 1), q ^ k ≠ 0) (x y z : R) (U : R → R → ℕ → R)
    (h0 : ∀ a b, U a b 0 = 1)
    (hs : ∀ a b n, algebraMap K R (∑ k ∈ Finset.range (n + 1), q ^ k) * U a b (n + 1) =
      U a b n * (b - algebraMap K R (q ^ n) * a)) (n : ℕ) :
    U x z n = ∑ p ∈ Finset.antidiagonal n, U x y p.1 * U y z p.2 := by
  induction n with
  | zero => rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, h0, h0, mul_one]
  | succ n ih =>
    have hu : IsUnit (algebraMap K R (∑ k ∈ Finset.range (n + 1), q ^ k)) :=
      (IsUnit.mk0 _ (hq n)).map _
    apply hu.mul_left_cancel
    let N : ℕ → R := fun m ↦ algebraMap K R (∑ k ∈ Finset.range m, q ^ k)
    have hN0 : N 0 = 0 := by simp only [N, Finset.range_zero, Finset.sum_empty, map_zero]
    have hA : ∑ p ∈ Finset.antidiagonal (n + 1), N p.2 * (U x y p.1 * U y z p.2) =
        ∑ p ∈ Finset.antidiagonal n, U x y p.1 * (U y z p.2 * (z - algebraMap K R (q ^ p.2) * y)) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [hN0, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← hs, mul_left_comm]
    have hB : ∑ p ∈ Finset.antidiagonal (n + 1),
          algebraMap K R (q ^ p.2) * N p.1 * (U x y p.1 * U y z p.2) =
        ∑ p ∈ Finset.antidiagonal n,
          algebraMap K R (q ^ p.2) * ((U x y p.1 * (y - algebraMap K R (q ^ p.1) * x)) * U y z p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [hN0, mul_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← hs, mul_assoc, mul_assoc]
    rw [hs, ih, Finset.sum_mul, Finset.mul_sum]
    trans ∑ p ∈ Finset.antidiagonal (n + 1), N p.2 * (U x y p.1 * U y z p.2) +
        ∑ p ∈ Finset.antidiagonal (n + 1),
          algebraMap K R (q ^ p.2) * N p.1 * (U x y p.1 * U y z p.2)
    · rw [hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hp, pow_add, map_mul]
      ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← add_mul, ← map_mul, ← map_add]
      congr 2
      rw [← Finset.mem_antidiagonal.mp hp, add_comm p.1, Finset.sum_range_add, Finset.mul_sum]
      simp only [pow_add]

end fkDJackson

/-- Paper: Complete Example III.4.3.4.3, p. 333. The identity
`U_n(X, Z) = ∑_{a + b = n} U_a(X, Y) U_b(Y, Z)`, which is the cocycle condition for the series
`∑_n h^n U_n(X, Y)`. -/
theorem jackson_addition (n : ℕ) :
    jacksonDivided (0 : Fin 3) 2 n =
      ∑ p ∈ Finset.antidiagonal n, jacksonDivided 0 1 p.1 * jacksonDivided 1 2 p.2 := by
  let K := FractionRing (PowerSeries (𝓞 ℚ))
  let i := algebraMap (PowerSeries (𝓞 ℚ)) K
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hg (m : ℕ) : ∑ k ∈ Finset.range m, (i qSeries) ^ k =
      i (∑ k ∈ Finset.range m, qSeries ^ k) := by simp only [map_sum, map_pow]
  have hne (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (i qSeries) ^ k ≠ 0 := by
    rw [hg]
    intro h
    have h' := congrArg PowerSeries.constantCoeff (hi (h.trans (map_zero i).symm))
    rw [fkD_geom_constantCoeff, map_zero] at h'
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) h'
  let U : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K → ℕ → MvPolynomial (Fin 3) K :=
    fun a b m ↦ MvPolynomial.C (∏ l ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range l, (i qSeries) ^ k)⁻¹ *
      ∏ l ∈ Finset.range m, (b - MvPolynomial.C (i qSeries ^ l) * a)
  have hU (j k : Fin 3) (m : ℕ) :
      jacksonDivided j k m = U (MvPolynomial.X j) (MvPolynomial.X k) m := by
    simp only [jacksonDivided, jacksonProduct, U, map_prod, hg, map_sub, map_mul,
      MvPolynomial.map_X, MvPolynomial.map_C, map_pow, i, K]
  simp only [hU]
  refine fkD_addition (i qSeries) hne _ _ _ U (fun a b ↦ ?_) (fun a b m ↦ ?_) n
  · simp only [U, Finset.range_zero, Finset.prod_empty, mul_one, inv_one, map_one,
      Finset.Icc_eq_empty_of_lt Nat.zero_lt_one]
  · simp only [U, MvPolynomial.algebraMap_eq]
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m), mul_inv, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_comm _⁻¹ _⁻¹, mul_inv_cancel_left₀ (hne m), mul_assoc]


variable {M} {X : (smoothBSchemes ℚ).FullSubcategory} {W : DividedBasis M}

/-- Paper: Complete Example III.4.3.4.3, p. 333. In this basis the coefficients of a stratification
are `∇_n(m) = D^n(m) / e_n` for the operator `D = ∇_1`, and `D` is the Jackson connection: one has
`D(xm) = q x D(m) + m`. -/
theorem multiplicative_operators (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) {e : ℕ → Sˣ}
    (_hW : IsMultiplicativeBasis M W e) (D : OperatorSystem X W) (P : Presentation X) (x : P.U)
    (_hx : IsLinePresentation P x) :
    (∀ (n : ℕ) (m : completedModule P D.N),
      (e n : S) • D.op P (fun _ ↦ n) m = (D.op P (fun _ ↦ 1))^[n] m) ∧
    ∀ m : completedModule P D.N,
      D.op P (fun _ ↦ 1) (polynomialScalar (M := M) P (MvPolynomial.X x) • m) =
        qSeries • polynomialScalar (M := M) P (MvPolynomial.X x) • D.op P (fun _ ↦ 1) m + m := by sorry

/-- Paper: Complete Example III.4.3.4.3, p. 333. The quasi-nilpotence condition (III.4.3.4.4) is
the condition of Proposition I.2.2.3.2 on this base: for each `r` the iterates `D^n(m)` belong to
`b_r N` for all large `n`. -/
theorem multiplicative_quasiNilpotent_iff {e : ℕ → Sˣ} (_hW : IsMultiplicativeBasis M W e)
    {N : VertexModules M X} (P : Presentation X) (x : P.U) (_hx : IsLinePresentation P x)
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N)
    (_hop : ∀ n m, (e n : S) • op (fun _ ↦ n) m = (op fun _ ↦ 1)^[n] m) :
    IsQuasiNilpotent op ↔ ∀ m, Decays id fun n : ℕ ↦ (op fun _ ↦ 1)^[n] m := by
  let : Unique P.U := ⟨⟨x⟩, _hx.1⟩
  have hdeg (ν : P.U → ℕ) : totalDegree ν = ν x := Fintype.sum_unique ν
  have hν (ν : P.U → ℕ) : ν = fun _ ↦ ν x := funext fun y ↦ congrArg ν (_hx.1 y)
  refine forall_congr' fun m ↦ forall_congr' fun r ↦ exists_congr fun l ↦ ⟨fun h n hn ↦ ?_, fun h ν hl ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (fun _ ↦ n) (by rw [hdeg]; exact hn)
    refine ⟨(e n : S) • y, ?_⟩
    rw [smul_comm]
    exact (_hop n m).symm.trans (congrArg _ hy)
  · obtain ⟨y, hy⟩ := h (ν x) (by rw [← hdeg ν]; exact hl)
    refine ⟨((e (ν x))⁻¹ : Sˣ) • y, ?_⟩
    rw [smul_comm, ← hy, hν ν]
    exact (inv_smul_smul (e (ν x)) _).symm.trans (congrArg _ (_hop (ν x) m))


/-- Paper: Complete Example III.4.3.4.3, p. 333. At `r = p` one has `[p]_q ∣ b_p`, and `h^n / e_n` is
nonzero modulo `[p]_q` for every `n`. Here `h = q - 1`. -/
theorem qPrime_not_dvd (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) {p : ℕ} (_hp : p.Prime) :
    (∑ k ∈ Finset.range p, qSeries ^ k) ∣ factorialSeries M p ∧
      ∀ (n : ℕ) (e : Sˣ), ¬ (∑ k ∈ Finset.range p, qSeries ^ k) ∣
        (qSeries - 1) ^ n * ((e⁻¹ : Sˣ) : S) := by
  constructor
  · obtain ⟨v, hv⟩ := fkD_place _hp
    have hd := fkD_divisionFactor M _hc v 0
    rw [hv, pow_zero, pow_one] at hd
    have hw : v.asIdeal.LiesOver v.asIdeal := by
      constructor
      rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
    have hfin := (scalarFactorial_valuation M hw p).1
    rw [← hd, factorialSeries]
    refine Dvd.dvd.trans ?_ (finprod_mem_dvd (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ∏ j ∈ Finset.Icc 1 p, M.divisionFactor v j ^ (p / v.asIdeal.absNorm ^ j)) v hfin)
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_refl 1, _hp.one_le⟩))
    rw [hv, pow_one, Nat.div_self _hp.pos, pow_one]
  · rintro n e ⟨b, hb⟩
    have hX : Prime (PowerSeries.X : S) := PowerSeries.prime_X
    have hq : (qSeries - 1) ^ n = PowerSeries.X ^ n * (-1) ^ n := by
      rw [← mul_pow, mul_neg_one, qSeries, sub_sub_cancel_left]
    have hnd : ¬ (PowerSeries.X : S) ∣ ∑ k ∈ Finset.range p, qSeries ^ k := by
      rw [PowerSeries.X_dvd_iff, fkD_geom_constantCoeff]
      exact Nat.cast_ne_zero.mpr _hp.ne_zero
    have h1 : PowerSeries.X ^ n ∣ (∑ k ∈ Finset.range p, qSeries ^ k) * b := by
      rw [← hb, hq, mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨b', rfl⟩ := hX.pow_dvd_of_dvd_mul_left n hnd h1
    have h2 : (-1) ^ n * ((e⁻¹ : Sˣ) : S) =
        (∑ k ∈ Finset.range p, qSeries ^ k) * b' := by
      apply mul_left_cancel₀ (pow_ne_zero n hX.ne_zero)
      rw [← mul_assoc, ← hq, hb, mul_left_comm]
    have hu : IsUnit ((∑ k ∈ Finset.range p, qSeries ^ k) * b') := by
      rw [← h2]
      exact ((isUnit_one.neg).pow n).mul e⁻¹.isUnit
    have h3 := (isUnit_of_mul_isUnit_left hu).map (PowerSeries.constantCoeff (R := 𝓞 ℚ))
    rw [fkD_geom_constantCoeff] at h3
    exact fkD_prime_not_isUnit _hp h3


/-- Paper: Complete Example III.4.3.4.3, (III.4.3.4.10), p. 333. The terms `h^n U_n(X, Y)` of the
Taylor series of `D(m) = hm`, as elements `h^n e_n⁻¹ W_n` of `Ê^1`. Here `h = q - 1`. -/
@[expose] def exponentialTerm (W : DividedBasis M) (e : ℕ → Sˣ) (P : Presentation X) (n : ℕ) :
    completedRing M P 1 :=
  ((qSeries - 1) ^ n * (((e n)⁻¹ : Sˣ) : S)) •
    toCompletedRing M P 1 (edgeMonomial P.coord W 1 0 1 fun _ ↦ n)

section fkEHelpers

local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 ℚ))

private theorem fkE_line_le (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x) (a : ℕ)
    (θ : Fin (a+1) → Fin 2) :
    (vertexIdeal (H := ℚ) P.coord a).map
      (MvPolynomial.rename fun p : Fin (a+1) × P.U ↦ θ p.1).toRingHom ≤ lineIdeal ℚ := by
  refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
  rw [vertexIdeal, RingHom.mem_ker] at hp
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  let π := Ideal.Quotient.mk (lineIdeal ℚ)
  let φ := RingEquiv.ofBijective (Polynomial.aeval (R := 𝓞 ℚ) (P.coord x)).toRingHom hx.2
  let gg : Polynomial (𝓞 ℚ) →+* (MvPolynomial (Fin 2) S ⧸ lineIdeal ℚ) :=
    Polynomial.eval₂RingHom (π.comp ((MvPolynomial.C).comp PowerSeries.C)) (π (MvPolynomial.X 0))
  have hX (j : Fin 2) : π (MvPolynomial.X j) = π (MvPolynomial.X 0) := by
    fin_cases j
    · rfl
    · rw [Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have key : π.comp (MvPolynomial.rename fun p : Fin (a+1) × P.U ↦ θ p.1).toRingHom =
      gg.comp (φ.symm.toRingHom.comp (presentationMap ℚ fun p : Fin (a+1) × P.U ↦ P.coord p.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have h1 : (presentationMap ℚ fun p : Fin (a+1) × P.U ↦ P.coord p.2) (MvPolynomial.C s) =
          φ (Polynomial.C (PowerSeries.constantCoeff s)) := by
        simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        exact (Polynomial.aeval_C _ _).symm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1,
        RingEquiv.symm_apply_apply, gg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
      rw [Ideal.Quotient.eq]
      have hs : s - PowerSeries.C (PowerSeries.constantCoeff s) =
          PowerSeries.X * PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) s) := by
        rw [sub_eq_iff_eq_add]; exact PowerSeries.eq_X_mul_shift_add_const s
      rw [← map_sub, hs, map_mul]
      exact Ideal.mul_mem_right _ _ lineIdeal_mem_h
    · rintro ⟨j, y⟩
      have hy : y = x := hx.1 y
      subst hy
      have h1 : (presentationMap ℚ fun p : Fin (a+1) × P.U ↦ P.coord p.2) (MvPolynomial.X (j, y)) =
          φ Polynomial.X := by
        simp only [presentationMap, MvPolynomial.eval₂Hom_X']
        exact (Polynomial.aeval_X _).symm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1,
        RingEquiv.symm_apply_apply, gg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact hX _
  have := DFunLike.congr_fun key p
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, hp, map_zero] at this
  exact this

private theorem fkE_envelopeMap_comp {ι κ μ : Type} (φ : ι → κ) (ψ : κ → μ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} {N : Ideal P[μ]} (h1 : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (h2 : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (h3 : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) (z : adamsEnvelope M K) :
    envelopeMap M ψ h2 (envelopeMap M φ h1 z) = envelopeMap M (ψ ∘ φ) h3 z := by
  apply Subtype.ext
  rw [envelopeMap_val, envelopeMap_val, envelopeMap_val, ← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (allDenoms M ι)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MvPolynomial.rename_rename]

/-- The divided basis as an additive equivalence. -/
private def fkE_basisEquiv (W : DividedBasis M) : (ℕ →₀ P[Unit]) ≃+ adamsEnvelope M (lineIdeal ℚ) :=
  AddEquiv.ofBijective (Finsupp.liftAddHom fun n ↦
    (AddMonoidHom.mulRight (W.W n)).comp ((algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal ℚ))).toAddMonoidHom.comp
      (MvPolynomial.rename (fun _ ↦ (0 : Fin 2))).toRingHom.toAddMonoidHom)) W.basis

private theorem fkE_basisEquiv_apply (W : DividedBasis M) (f : ℕ →₀ P[Unit]) :
    fkE_basisEquiv W f = f.sum fun n a ↦ algebraMap P[Fin 2] (adamsEnvelope M (lineIdeal ℚ))
      (MvPolynomial.rename (fun _ ↦ 0) a) * W.W n := rfl

/-- The constant term of the coefficient of `W_N`. -/
private def fkE_coef (W : DividedBasis M) (N : ℕ) (z : adamsEnvelope M (lineIdeal ℚ)) : S :=
  MvPolynomial.constantCoeff ((fkE_basisEquiv W).symm z N)

private theorem fkE_alg_S (s : S) {ι : Type} (K : Ideal P[ι]) :
    algebraMap S (adamsEnvelope M K) s = algebraMap P[ι] (adamsEnvelope M K) (MvPolynomial.C s) := rfl

private theorem fkE_coef_add (W : DividedBasis M) (N : ℕ) (z w : adamsEnvelope M (lineIdeal ℚ)) :
    fkE_coef W N (z + w) = fkE_coef W N z + fkE_coef W N w := by
  rw [fkE_coef, fkE_coef, fkE_coef, (fkE_basisEquiv W).symm.map_add, Finsupp.add_apply]
  exact MvPolynomial.constantCoeff.map_add _ _

private theorem fkE_coef_smul (W : DividedBasis M) (N : ℕ) (s : S) (z : adamsEnvelope M (lineIdeal ℚ)) :
    fkE_coef W N (algebraMap S _ s * z) = s * fkE_coef W N z := by
  obtain ⟨f, rfl⟩ := (fkE_basisEquiv W).surjective z
  have h : algebraMap S _ s * fkE_basisEquiv W f =
      fkE_basisEquiv W (f.mapRange (fun a ↦ MvPolynomial.C s * a) (mul_zero _)) := by
    rw [fkE_basisEquiv_apply, fkE_basisEquiv_apply, Finsupp.sum_mapRange_index
      (fun _ ↦ by rw [map_zero, map_zero, zero_mul]), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only
    rw [map_mul, map_mul, MvPolynomial.rename_C, ← fkE_alg_S, mul_assoc]
  rw [h, fkE_coef, fkE_coef, (fkE_basisEquiv W).symm_apply_apply, (fkE_basisEquiv W).symm_apply_apply,
    Finsupp.mapRange_apply, map_mul, MvPolynomial.constantCoeff_C]

private theorem fkE_coef_zero (W : DividedBasis M) (N : ℕ) : fkE_coef W N 0 = 0 := by
  have h := fkE_coef_add W N 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

private theorem fkE_coef_sub (W : DividedBasis M) (N : ℕ) (z w : adamsEnvelope M (lineIdeal ℚ)) :
    fkE_coef W N (z - w) = fkE_coef W N z - fkE_coef W N w := by
  rw [eq_sub_iff_add_eq, ← fkE_coef_add, sub_add_cancel]

private theorem fkE_coef_sum (W : DividedBasis M) (N : ℕ) (s : Finset ℕ)
    (g : ℕ → adamsEnvelope M (lineIdeal ℚ)) :
    fkE_coef W N (∑ i ∈ s, g i) = ∑ i ∈ s, fkE_coef W N (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, fkE_coef_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, fkE_coef_add, ih]

private theorem fkE_coef_W (W : DividedBasis M) (N n : ℕ) :
    fkE_coef W N (W.W n) = if n = N then 1 else 0 := by
  have h : W.W n = fkE_basisEquiv W (Finsupp.single n 1) := by
    rw [fkE_basisEquiv_apply, Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_mul]),
      map_one, map_one, one_mul]
  rw [h, fkE_coef, (fkE_basisEquiv W).symm_apply_apply, Finsupp.single_apply]
  split_ifs <;> simp

private theorem fkE_coef_eventually (W : DividedBasis M) (z : adamsEnvelope M (lineIdeal ℚ)) :
    ∃ N₀, ∀ N, N₀ ≤ N → fkE_coef W N z = 0 := by
  classical
  refine ⟨((fkE_basisEquiv W).symm z).support.sup id + 1, fun N hN ↦ ?_⟩
  have : (fkE_basisEquiv W).symm z N = 0 := by
    by_contra h
    have h2 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
    simp only [id] at h2
    omega
  rw [fkE_coef, this]; exact MvPolynomial.constantCoeff.map_zero

private theorem fkE_toRing_alg (P : Presentation X) (a : ℕ) (r : ℕ+) (s : S) :
    P.toRing M a r (algebraMap S _ s) = algebraMap S (ringAt M (P.index r) a) s := by
  rw [Presentation.toRing_def]
  exact (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).commutes s

private theorem fkE_ker (P : Presentation X) (a : ℕ) (r : ℕ+)
    (u : adamsEnvelope M (vertexIdeal (H := ℚ) P.coord a)) (hu : P.toRing M a r u = 0) :
    ∃ w, u = algebraMap S (adamsEnvelope M (vertexIdeal (H := ℚ) P.coord a)) (factorialSeries M r) * w := by
  have h : u ∈ RingHom.ker (P.toRing M a r) := RingHom.mem_ker.mpr hu
  have hk := (P.toRing_surjective_ker M a r).2
  have h1 := (SetLike.ext_iff.mp hk u).mp h
  rw [hFactorialFiltration] at h1
  have h2 := Ideal.mul_le_left h1
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h2
  exact ⟨w, hw.symm.trans (mul_comm _ _)⟩

/-- The map from `E^a` to the envelope of the line. -/
private def fkE_rho (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x) (a : ℕ)
    (θ : Fin (a+1) → Fin 2) :
    adamsEnvelope M (vertexIdeal (H := ℚ) P.coord a) →+* adamsEnvelope M (lineIdeal ℚ) :=
  envelopeMap M (fun p : Fin (a+1) × P.U ↦ θ p.1) (fkE_line_le P x hx a θ)

private theorem fkE_rho_alg (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x) (a : ℕ)
    (θ : Fin (a+1) → Fin 2) (s : S) :
    fkE_rho (M := M) P x hx a θ (algebraMap S _ s) = algebraMap S _ s := by
  rw [fkE_rho, fkE_alg_S, envelopeMap_algebraMap, MvPolynomial.rename_C]; rfl

private theorem fkE_rho_edge (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x) (n : ℕ) :
    fkE_rho (M := M) P x hx 1 id (edgeMonomial P.coord W 1 0 1 fun _ ↦ n) = W.W n := by
  let : Unique P.U := ⟨⟨x⟩, hx.1⟩
  have h : ((fun p : Fin (1+1) × P.U ↦ id p.1) ∘ fun l : Fin 2 ↦ (![(0 : Fin 2), 1] l, (default : P.U))) =
      id := by
    funext l; fin_cases l <;> rfl
  rw [edgeMonomial_def, Fintype.prod_unique, fkE_rho, fkE_envelopeMap_comp]
  · apply Subtype.ext
    rw [envelopeMap_val]
    have h2 : IsLocalization.map (Localization (allDenoms M (Fin 2)))
        (MvPolynomial.rename ((fun p : Fin (1+1) × P.U ↦ id p.1) ∘
          fun l : Fin 2 ↦ (![(0 : Fin 2), 1] l, (default : P.U)))).toRingHom
        (allDenoms_rename_le M _) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (allDenoms M (Fin 2))
      apply RingHom.ext; intro p
      simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, h, MvPolynomial.rename_id_apply, RingHom.id_apply]
    rw [h2]; rfl
  · refine Ideal.map_le_iff_le_comap.mpr fun q hq ↦ ?_
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h,
      MvPolynomial.rename_id_apply]
    exact hq


private theorem fkE_unit_form (N : ℕ) (en : Sˣ) (t : S) :
    ∃ e' : Sˣ, (qSeries - 1) ^ N * ((en⁻¹ : Sˣ) : S) + PowerSeries.X ^ (N + 1) * t =
      (qSeries - 1) ^ N * ((e'⁻¹ : Sˣ) : S) := by
  have hu : IsUnit (((en⁻¹ : Sˣ) : S) + (-1) ^ N * PowerSeries.X * t) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, map_mul, PowerSeries.constantCoeff_X,
      mul_zero, zero_mul, add_zero]
    exact (en⁻¹).isUnit.map _
  refine ⟨hu.unit⁻¹, ?_⟩
  rw [inv_inv, IsUnit.unit_spec, qSeries]
  have h1 : ((-1 : S) ^ N) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have h2 : (1 - PowerSeries.X - 1 : S) ^ N = (-1) ^ N * PowerSeries.X ^ N := by
    rw [← mul_pow]; ring
  rw [h2]
  linear_combination (-(PowerSeries.X ^ (N + 1) * t)) * h1

private theorem fkE_smul_val {a : ℕ} {P : Presentation X} (s : S) (y : completedRing M P a) (r : ℕ+) :
    (s • y).val r = algebraMap S (ringAt M (P.index r) a) s * y.val r := by
  rw [Subalgebra.coe_smul, Pi.smul_apply, Algebra.smul_def]

private theorem fkE_rh_sum {A A' ι : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s

private theorem fkE_rh_sub {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (a b : A) :
    f (a - b) = f a - f b := map_sub f a b

private theorem fkE_rh_mul {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (a b : A) :
    f (a * b) = f a * f b := map_mul f a b

private theorem fkE_coef_rho0 (P : Presentation X) (x : P.U) (hx : IsLinePresentation P x) (s : S) :
    fkE_coef W 0 (fkE_rho (M := M) P x hx 0 (fun _ ↦ 0) (algebraMap S _ s)) = s := by
  rw [fkE_rho_alg, ← mul_one (algebraMap S _ s), ← W.W_zero, fkE_coef_smul, fkE_coef_W, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    mul_one]

private theorem fkE_smul_module {P : Presentation X} {N : VertexModules M X} (s : S)
    (m : completedModule P N) : s • m = (algebraMap S (completedRing M P 0) s) • m :=
  Subtype.ext (funext fun _ ↦ rfl)

end fkEHelpers

/-- Paper: Complete Example III.4.3.4.3, p. 333. The series `∑_n h^n U_n(X, Y)` converges for the
`h`-adic topology, but it does not give a section on the original diagonal: no element of
`Ê^1` has this series as its image in the `h`-adic completion. -/
theorem jackson_exponential_not_section (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    {e : ℕ → Sˣ} (_hW : IsMultiplicativeBasis M W e) (P : Presentation X) (x : P.U)
    (_hx : IsLinePresentation P x) :
    ¬ ∃ z : completedRing M P 1, ∀ k : ℕ, ∃ y : completedRing M P 1,
      z - ∑ n ∈ Finset.range k, exponentialTerm W e P n = (PowerSeries.X ^ k : S) • y := by
  rintro ⟨z, hz⟩
  let r : ℕ+ := 2
  let T := P.toRing M 1 r
  have hT := (P.toRing_surjective_ker M 1 r).1
  obtain ⟨z', hz'⟩ := hT (z.val r)
  let ρ := fkE_rho (M := M) P x _hx 1 id
  obtain ⟨N, hN⟩ := fkE_coef_eventually W (ρ z')
  obtain ⟨y, hy⟩ := hz (N + 1)
  obtain ⟨y', hy'⟩ := hT (y.val r)
  let cf (n : ℕ) : S := (qSeries - 1) ^ n * (((e n)⁻¹ : Sˣ) : S)
  let u := z' - ∑ n ∈ Finset.range (N + 1),
      algebraMap S _ (cf n) * edgeMonomial P.coord W 1 0 1 (fun _ ↦ n) -
    algebraMap S _ (PowerSeries.X ^ (N + 1)) * y'
  let Ev : completedRing M P 1 →+* ringAt M (P.index r) 1 :=
    (Pi.evalRingHom _ r).comp (completedRing M P 1).val.toRingHom
  have hEv (w : completedRing M P 1) : Ev w = w.val r := rfl
  have hu : T u = 0 := by
    have h := congrArg Ev hy
    rw [fkE_rh_sub, fkE_rh_sum, hEv, hEv, fkE_smul_val] at h
    simp only [u, fkE_rh_sub, fkE_rh_sum, fkE_rh_mul, T, fkE_toRing_alg, hz', hy']
    rw [← h, sub_eq_zero]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hEv, exponentialTerm, fkE_smul_val, toCompletedRing_val]
  obtain ⟨w, hw⟩ := fkE_ker P 1 r u hu
  have hc := congrArg (fun v ↦ fkE_coef W N (ρ v)) hw
  simp only [u, fkE_rh_sub, fkE_rh_sum, fkE_rh_mul, ρ, fkE_rho_alg, fkE_rho_edge] at hc
  rw [fkE_coef_sub, fkE_coef_sub, fkE_coef_sum, fkE_coef_smul, fkE_coef_smul, hN N le_rfl] at hc
  simp only [fkE_coef_smul, fkE_coef_W, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) N, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.self_mem_range_succ N) h)] at hc
  obtain ⟨e', he'⟩ := fkE_unit_form N (e N) (fkE_coef W N (fkE_rho P x _hx 1 id y'))
  have hd : factorialSeries M 2 ∣ (qSeries - 1) ^ N * (((e' : Sˣ)⁻¹ : Sˣ) : S) := by
    rw [← he']
    refine ⟨-fkE_coef W N (fkE_rho P x _hx 1 id w), ?_⟩
    have h2 : factorialSeries M ((2 : ℕ+) : ℕ) = factorialSeries M 2 := rfl
    rw [h2] at hc
    linear_combination -hc
  exact (qPrime_not_dvd (M := M) _hc Nat.prime_two).2 N e'
    (((qPrime_not_dvd (M := M) _hc Nat.prime_two).1).trans hd)


/-- Paper: Complete Example III.4.3.4.3, p. 333. The positive half of the example: modulo `h^k` the
truncated series `∑_{n < k} h^n U_n(X, Y)` define a section on the original diagonal, compatible in
`k`, with reduction `1` at `h = 0`, and satisfying the cocycle condition. Here `h = q - 1`, `F a i j k`
is the `k`-th partial sum of the exponential on the edge from vertex `i` to vertex `j` of the
`a`-simplex of the completed rings `Ê^a`, and the finite congruences are in `Ê^a`.

* `F 1 0 1 1 = 1`: the reduction to `1`;
* the difference of two truncations `k ≤ l` is divisible by `h^k`: compatibility, hence a completed
  section, whose difference with the truncation at `k` is `h^k` times an element of `Ê^1`;
* the product of the edge sums `F 2 0 1 k * F 2 1 2 k` is `F 2 0 2 k` modulo `h^k`: the cocycle in
  the integral completion.

The negative half is `jackson_exponential_not_section`: no representative lies in `Ê^1`. -/
theorem exponential_mod_pow {e : ℕ → Sˣ} (_hW : IsMultiplicativeBasis M W e)
    (P : Presentation X) (x : P.U) (_hx : IsLinePresentation P x) :
    let F (a : ℕ) (i j : Fin (a+1)) (k : ℕ) :=
      ∑ n ∈ Finset.range k, ((qSeries - 1)^n * (↑(e n)⁻¹ : S)) •
        toCompletedRing M P a (edgeMonomial P.coord W a i j fun _ ↦ n)
    F 1 0 1 1 = 1 ∧
    (∀ k l : ℕ, k ≤ l → ∃ y : completedRing M P 1,
      F 1 0 1 l - F 1 0 1 k = (PowerSeries.X ^ k : S) • y) ∧
    ∀ k : ℕ, ∃ y : completedRing M P 2,
      F 2 0 1 k * F 2 1 2 k - F 2 0 2 k = (PowerSeries.X ^ k : S) • y := by sorry

/-- Paper: Complete Example III.4.3.4.3, p. 333. Hence on the polynomial line there is no system of
operators (i)–(iii) of rank one with generator `m` and `∇_1(m) = hm`, where `h = q - 1`. -/
theorem no_exponential_operatorSystem (_hc : ∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    {e : ℕ → Sˣ} (_hW : IsMultiplicativeBasis M W e) (P : Presentation X) (x : P.U)
    (_hx : IsLinePresentation P x) :
    ¬ ∃ (D : OperatorSystem X W) (m : completedModule P D.N),
      Function.Bijective (fun f : completedRing M P 0 ↦ f • m) ∧
        D.op P (fun _ ↦ 1) m = (qSeries - 1) • m := by
  rintro ⟨D, m, hbij, hD⟩
  let : Unique P.U := ⟨⟨x⟩, _hx.1⟩
  have hmo := (multiplicative_operators _hc _hW D P x _hx).1
  have hit (n : ℕ) : (D.op P fun _ ↦ 1)^[n] m = (qSeries - 1) ^ n • m := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, hD, smul_smul, pow_succ]
  obtain ⟨l, hl⟩ := D.quasiNilpotent P m 2
  obtain ⟨n', hn'⟩ := hl (fun _ ↦ l) (by rw [totalDegree, Fintype.sum_unique])
  obtain ⟨f, rfl⟩ := hbij.2 n'
  have hn2 : D.op P (fun _ ↦ l) m = (factorialSeries M ((2 : ℕ+) : ℕ)) • (f • m) := hn'
  have hop : D.op P (fun _ ↦ l) m = (((e l)⁻¹ : Sˣ) : S) • ((qSeries - 1) ^ l • m) := by
    rw [← hit, ← hmo, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  let cc : S := (qSeries - 1) ^ l * (((e l)⁻¹ : Sˣ) : S)
  have heq : algebraMap S (completedRing M P 0) cc =
      algebraMap S (completedRing M P 0) (factorialSeries M ((2 : ℕ+) : ℕ)) * f := by
    apply hbij.1
    dsimp only
    rw [mul_smul (algebraMap S (completedRing M P 0) _) f m, ← fkE_smul_module, ← fkE_smul_module,
      ← hn2, hop, smul_smul, mul_comm]
  let r : ℕ+ := 2
  let Ev : completedRing M P 0 →+* ringAt M (P.index r) 0 :=
    (Pi.evalRingHom _ r).comp (completedRing M P 0).val.toRingHom
  have hEv (w : completedRing M P 0) : Ev w = w.val r := rfl
  obtain ⟨f', hf'⟩ := (P.toRing_surjective_ker M 0 r).1 (f.val r)
  let u := algebraMap S (adamsEnvelope M (vertexIdeal (H := ℚ) P.coord 0)) cc -
    algebraMap S _ (factorialSeries M ((2 : ℕ+) : ℕ)) * f'
  have hu : P.toRing M 0 r u = 0 := by
    have h : Ev (algebraMap S _ cc) = Ev (algebraMap S _ (factorialSeries M ((2 : ℕ+) : ℕ))) * Ev f :=
      (congrArg Ev heq).trans (fkE_rh_mul _ _ _)
    simp only [u, fkE_rh_sub, fkE_rh_mul, fkE_toRing_alg, hf']
    rw [sub_eq_zero]
    exact h
  obtain ⟨w, hw⟩ := fkE_ker P 0 r u hu
  have hc := congrArg (fun v ↦ fkE_coef W 0 (fkE_rho (M := M) P x _hx 0 (fun _ ↦ 0) v)) hw
  simp only [u, fkE_rh_sub, fkE_rh_mul, fkE_rho_alg] at hc
  rw [fkE_coef_sub, fkE_coef_smul, fkE_coef_smul, ← mul_one (algebraMap S _ cc), ← W.W_zero,
    fkE_coef_smul, fkE_coef_W, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at hc
  have hd : factorialSeries M 2 ∣ cc := by
    refine ⟨fkE_coef W 0 (fkE_rho P x _hx 0 (fun _ ↦ 0) f') +
      fkE_coef W 0 (fkE_rho P x _hx 0 (fun _ ↦ 0) w), ?_⟩
    have h2 : factorialSeries M ((2 : ℕ+) : ℕ) = factorialSeries M 2 := rfl
    rw [h2] at hc
    linear_combination hc
  exact (qPrime_not_dvd (M := M) _hc Nat.prime_two).2 l (e l)
    (((qPrime_not_dvd (M := M) _hc Nat.prime_two).1).trans hd)


end Multiplicative

/-! ### Example III.4.3.4.4: an extension of the structure crystal by itself -/

section Extension

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- Paper: Complete Example III.4.3.4.4, p. 333. The fraction `ψ_v(z) / t`, `t = d_{v,1}`, of an
element `z ∈ K`. It belongs to the envelope of `K`. -/
def frobeniusQuotient (v : HeightOneSpectrum (𝓞 F)) {ι : Type} {K : Ideal P[ι]} (z : P[ι])
    (hz : z ∈ K) : adamsEnvelope M K :=
  ⟨includePrimeLoc M v ι (primeFraction M v z), Algebra.subset_adjoin (Set.mem_iUnion.mpr
    ⟨v, primeFraction M v z, Algebra.mem_sInf.mpr fun _ hE ↦ hE.1 z hz, rfl⟩)⟩

theorem frobeniusQuotient_val (v : HeightOneSpectrum (𝓞 F)) {ι : Type} {K : Ideal P[ι]} (z : P[ι])
    (hz : z ∈ K) :
    (frobeniusQuotient M v z hz).val = includePrimeLoc M v ι (primeFraction M v z) := by rfl

/-- Paper: Complete Example III.4.3.4.4, p. 333. A choice on each presentation of a polynomial `f_U`
lifting the image of the function. -/
structure PolynomialLifts (ξ : GlobalFunction X) where
  poly : ∀ P : Presentation X, P[P.U]
  lifts (P) : presentationMap H P.coord (poly P) = ξ.val P

section fkUHelpers

private theorem fkU_polyFrobenius_X (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (i : ι) :
    polyFrobenius M v ι (MvPolynomial.X i) = MvPolynomial.X i ^ v.asIdeal.absNorm := by
  simp only [polyFrobenius, MvPolynomial.eval₂Hom_X']

/-- The fraction `ψ_v(z) / t` times `t` is `ψ_v(z)`. -/
private theorem fkU_denom_mul_primeFraction (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (z : P[ι]) :
    algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C (M.divisionFactor v 1)) *
        includePrimeLoc M v ι (primeFraction M v z) =
      algebraMap P[ι] (Localization (allDenoms M ι)) (polyFrobenius M v ι z) := by
  rw [← (includePrimeLoc M v ι).commutes, ← (includePrimeLoc M v ι).commutes, ← map_mul]
  congr 1
  rw [primeFraction, Localization.mk_eq_mk', mul_comm]
  exact IsLocalization.mk'_spec _ (polyFrobenius M v ι z)
    (⟨MvPolynomial.C (M.divisionFactor v 1), Submonoid.subset_closure ⟨0, rfl⟩⟩ :
      primeDenoms M v ι)

/-- A map of charts is a map of algebras over the ring of integers. -/
private theorem fkU_hom_algebraMap {P Q : Presentation X} (α : Presentation.Hom Q P) (b : 𝓞 H) :
    α.y.left.unop.hom (algebraMap (𝓞 H) P.ring b) = algebraMap (𝓞 H) Q.ring b := by
  have h : AlgebraicGeometry.Scheme.Spec.map α.y.left ≫ (P.Y.hom ≫ X.obj.hom) = Q.Y.hom ≫ X.obj.hom := by
    rw [← Category.assoc]
    exact congrArg (· ≫ X.obj.hom) (α.y.w.trans (Category.comp_id _))
  have h2 : AlgebraicGeometry.Scheme.Spec.preimage (Q.Y.hom ≫ X.obj.hom) =
      α.y.left ≫ AlgebraicGeometry.Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom) := by
    apply AlgebraicGeometry.Scheme.Spec.map_injective
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_preimage]
    exact h.symm
  exact (DFunLike.congr_fun (congrArg (fun k ↦ k.unop.hom) h2) b).symm

/-- Substitution along a map of presentations, seen in the algebras. -/
private theorem fkU_presentationMap_onVariables {P Q : Presentation X} (α : Presentation.Hom Q P)
    (p : P[P.U]) :
    presentationMap H (fun x ↦ Q.coord (α.onVariables x)) p =
      α.y.left.unop.hom (presentationMap H P.coord p) := by
  let ψ : P.ring →+* Q.ring := α.y.left.unop.hom
  have h : presentationMap H (fun x ↦ Q.coord (α.onVariables x)) =
      ψ.comp (presentationMap H P.coord) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, presentationMap, presentationMap, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C]
      exact (fkU_hom_algebraMap α _).symm
    · intro x
      rw [RingHom.comp_apply, presentationMap, presentationMap, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h p

private theorem fkU_presentationMap_surjective (P : Presentation X) :
    Function.Surjective (presentationMap H P.coord) := by
  intro y
  have hy : y ∈ Algebra.adjoin (𝓞 H) {x : P.ring | x ∈ P.U} := by
    have h : Algebra.adjoin (𝓞 H) {x : P.ring | x ∈ P.U} = ⊤ := P.gen
    rw [h]
    exact Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨MvPolynomial.X ⟨x, hx⟩, by rw [presentationMap, MvPolynomial.eval₂Hom_X']; rfl⟩
  | algebraMap r =>
    refine ⟨MvPolynomial.C (PowerSeries.C r), ?_⟩
    rw [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

end fkUHelpers

/-- Lifts exist, since the polynomial ring maps onto `R`. -/
theorem exists_polynomialLifts (ξ : GlobalFunction X) : Nonempty (PolynomialLifts ξ) :=
  ⟨⟨fun P ↦ (fkU_presentationMap_surjective P (ξ.val P)).choose,
    fun P ↦ (fkU_presentationMap_surjective P (ξ.val P)).choose_spec⟩⟩

variable {ξ : GlobalFunction X} (f : PolynomialLifts ξ)

/-- The two lifts `f_U(𝐘)` and `f_U(𝐗)` have the same image in `R`. -/
theorem PolynomialLifts.vertex_mem (P : Presentation X) :
    MvPolynomial.rename (fun x ↦ ((1 : Fin 2), x)) (f.poly P) -
      MvPolynomial.rename (fun x ↦ (0, x)) (f.poly P) ∈ vertexIdeal (H := H) P.coord 1 := by
  rw [vertexIdeal, RingHom.mem_ker, map_sub, presentationMap, MvPolynomial.eval₂Hom_rename,
    MvPolynomial.eval₂Hom_rename, sub_eq_zero]
  rfl

/-- The polynomials `α(f_U)` and `f_{U'}` have the same image in `R'`. -/
theorem PolynomialLifts.change_mem {P Q : Presentation X} (α : Presentation.Hom Q P) :
    MvPolynomial.rename (fun x ↦ ((0 : Fin 1), α.onVariables x)) (f.poly P) -
      MvPolynomial.rename (fun x ↦ (0, x)) (f.poly Q) ∈ vertexIdeal (H := H) Q.coord 0 := by
  rw [vertexIdeal, RingHom.mem_ker, map_sub, presentationMap, MvPolynomial.eval₂Hom_rename,
    MvPolynomial.eval₂Hom_rename, sub_eq_zero]
  refine (fkU_presentationMap_onVariables α (f.poly P)).trans ?_
  rw [f.lifts P]
  exact (ξ.restrict α).trans (f.lifts Q).symm


/-- Paper: Complete Example III.4.3.4.4, p. 333. The difference `a_1 - a_0 ∈ E^1` of the fractions
`a_U = ψ_v(f_U) / t` at the two vertices. -/
@[expose] def vertexFraction (v : HeightOneSpectrum (𝓞 F)) (P : Presentation X) :
    adamsEnvelope M (vertexIdeal (H := H) P.coord 1) :=
  frobeniusQuotient M v _ (f.vertex_mem P)

/-- Paper: Complete Example III.4.3.4.4, p. 333. The difference `α(a_U) - a_{U'} ∈ E'^0`. -/
@[expose] def changeFraction (v : HeightOneSpectrum (𝓞 F)) {P Q : Presentation X}
    (α : Presentation.Hom Q P) : adamsEnvelope M (vertexIdeal (H := H) Q.coord 0) :=
  frobeniusQuotient M v _ (f.change_mem α)

/-- Paper: Complete Example III.4.3.4.4, (III.4.3.4.11), p. 333. The system of free modules with
basis `m_0, m_1` and
`T_{01}(m_0) = m_0`, `T_{01}(m_1) = m_1 + (a_1 - a_0) m_0`, with the substitution rules
`m_0 ↦ m'_0` and `m_1 ↦ m'_1 + (α(a_U) - a_{U'}) m'_0`. The stratification is recorded by its
connection `∇(m) = T_{01}(1 ⊗ m) - 1 ⊗ m`. -/
structure UnipotentExtension (v : HeightOneSpectrum (𝓞 F)) where
  system : ConnSystem M X
  basis (P : Presentation X) (r : ℕ+) :
    Module.Basis (Fin 2) (ringAt M (P.index r) 0) (Value system.N (P.index r))
  conn_zero (P) (r) : system.conn (P.index r) (basis P r 0) = 0
  conn_one (P) (r) : ∃ a : diagonalIdeal M (P.index r),
    a.val = P.toRing M 1 r (vertexFraction M f v P) ∧
      system.conn (P.index r) (basis P r 1) = ConnTarget.tmul a (basis P r 0)
  change_zero {P Q : Presentation X} (α : Presentation.Hom Q P) {r' r : ℕ+} (h : r' ≤ r) :
    Value.change system.N (α.atLevel h) (basis P r 0) = basis Q r' 0
  change_one {P Q : Presentation X} (α : Presentation.Hom Q P) {r' r : ℕ+} (h : r' ≤ r) :
    Value.change system.N (α.atLevel h) (basis P r 1) =
      basis Q r' 1 + Q.toRing M 0 r' (changeFraction M f v α) • basis Q r' 0

/-- Paper: Complete Example III.4.3.4.4 (An extension of the structure crystal by itself), p. 333.
The formulas define an integrable connection on a system of free modules, hence a crystal by
Theorem III.4.3.1.3.

Deviation: the paper takes `X = Spec B[x]` and the function `x`. The construction is stated for any
function on a smooth `X`. The line is the case of `exists_linePresentation`. -/
theorem exists_unipotentExtension (v : HeightOneSpectrum (𝓞 F)) :
    Nonempty (UnipotentExtension M f v) := by sorry

/-- Paper: Complete Example III.4.3.4.4, p. 333. Comparison of two choices of lifts `f` and `f'` of
the same function `ξ`. There is an isomorphism of the two systems, at every presentation and order
`r` sending the first basis vector to the first, and the second basis vector `m_1` to
`m'_1 + (ψ_v(f_U - f'_U) / t) m'_0`, where the correction is the element
`ψ_v(f_U - f'_U) / t` of the envelope at the single vertex. For `f = X` and `f' = (1 + h) X` the
correction is `-h X^Q`.

Lift convention: the extension `UnipotentExtension M f v` depends on the chosen lifts `f_U`. The
identity substitution in `change_one` compares `f` with itself, so the correction for a change of
lift is recorded by this statement. -/
theorem compare_lifts {v : HeightOneSpectrum (𝓞 F)} {f f' : PolynomialLifts ξ}
    (C : UnipotentExtension M f v) (D : UnipotentExtension M f' v) :
    ∃ e : C.system ≅ D.system, ∀ (P : Presentation X) (r : ℕ+),
      let g := Value.map (ConnSystem.Hom.hom e.hom) (P.index r)
      g (C.basis P r 0) = D.basis P r 0 ∧
      ∃ z : adamsEnvelope M (vertexIdeal (H := H) P.coord 0),
        z.val = includePrimeLoc M v _ (primeFraction M v
          (MvPolynomial.rename (fun x ↦ ((0 : Fin 1), x)) (f.poly P - f'.poly P))) ∧
        g (C.basis P r 1) = D.basis P r 1 + P.toRing M 0 r z • D.basis P r 0 := by sorry

/-- Paper: Complete Example III.4.3.4.4, p. 333. On the usual presentation of the line the entry
above the diagonal is `(Y^Q - X^Q) / t`, when the lift of the coordinate is the variable.

Lift convention: the hypothesis `_hf` fixes the lift on this presentation to be the variable `x`.
For another lift `f_U` of the coordinate the entry depends on `f_U` (for `(1 + h) X` it is
`(Y^Q - X^Q) / t + h (Y^Q - X^Q)`, since `ψ_v(h) = h t`), and `compare_lifts` records the change. -/
theorem vertexFraction_line (v : HeightOneSpectrum (𝓞 F)) (P : Presentation X) (x : P.U)
    (_hf : f.poly P = MvPolynomial.X x) :
    algebraMap S (adamsEnvelope M (vertexIdeal (H := H) P.coord 1)) (M.divisionFactor v 1) *
        vertexFraction M f v P =
      algebraMap P[Fin 2 × P.U] (adamsEnvelope M (vertexIdeal (H := H) P.coord 1))
        (MvPolynomial.X (1, x) ^ v.asIdeal.absNorm - MvPolynomial.X (0, x) ^ v.asIdeal.absNorm) := by
  apply Subtype.ext
  refine (congrArg (algebraMap P[Fin 2 × P.U] (Localization (allDenoms M (Fin 2 × P.U)))
    (MvPolynomial.C (M.divisionFactor v 1)) * ·) (frobeniusQuotient_val M v _ (f.vertex_mem P))).trans
      ((fkU_denom_mul_primeFraction M v _).trans ?_)
  rw [_hf, MvPolynomial.rename_X, MvPolynomial.rename_X, map_sub, fkU_polyFrobenius_X,
    fkU_polyFrobenius_X]
  rfl


/-- Paper: Complete Example III.4.3.4.4, p. 333. The extension does not split: on the usual
presentation of the line, at every order `r ≥ Q_v` there is no horizontal section
`m_1 + g(X) m_0`. -/
theorem unipotentExtension_not_split {v : HeightOneSpectrum (𝓞 F)} (C : UnipotentExtension M f v)
    (P : Presentation X) (x : P.U) (_hx : IsLinePresentation P x) (_hξ : ξ.val P = P.coord x)
    (r : ℕ+) (_hr : v.asIdeal.absNorm ≤ r) :
    ¬ ∃ a : ringAt M (P.index r) 0,
      C.system.conn (P.index r) (C.basis P r 1 + a • C.basis P r 0) = 0 := by sorry

end Extension

end Masullo.ADIII.LTCrystals
