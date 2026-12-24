module

public import Masullo.PartIV.Chapter1.LocalGlobalMaps
public import Masullo.PartIV.Chapter1.ScalarGlobalCFT
public import Masullo.PartIII.Chapter1.Principalizers.Coherence
public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField
import Masullo.PartIV.Chapter1.LocalGlobalCharacter_Imports

/-! Complete §IV.1.7 (2026-12-13), local reciprocity and Proposition IV.1.7.2.1, pp. 395–396. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Ehat" => ScalarGlobalCFT.Hat Eˣ

open ScalarGlobalCFT

local notation "Zhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
local notation "intZ" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))

section Norm

variable (c D)

/-- Paper: Complete (IV.1.7.2.1) (iv:recallxi), p. 395. Take the
descended Frobenius product of Part III, (III.1.3.1.2). -/
def xiInteger : 𝓞 F := (normParameter_descends c D.v).choose

/-- Paper: Complete (IV.1.7.2.1), p. 395. The chosen generator descends to this integer. -/
theorem xiInteger_spec :
    algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) =
      normParameter g D.v ⟨c.pi D.v, c.generates D.v⟩ :=
  (normParameter_descends c D.v).choose_spec.1

/-- Paper: Complete (IV.1.7.2.1), p. 395. The principal ideal downstairs.
Here localDegree is the order of the class of v in Part III. -/
theorem xi_ideal : Ideal.span {xiInteger c D} = D.v.asIdeal ^ localDegree D.v := by
  rw [localDegree_eq_orderOf_sigma g]
  exact (normParameter_descends c D.v).choose_spec.2

/-- The descended product represents a nonzero global scalar. -/
theorem xi_ne_zero : (xiInteger c D : F) ≠ 0 := by
  intro h
  have hzero : xiInteger c D = 0 := RingOfIntegers.coe_injective h
  have hpow := xi_ideal c D
  rw [hzero, Ideal.span_singleton_zero] at hpow
  exact (pow_ne_zero _ D.v.ne_bot) hpow.symm

/-- Paper: Complete (IV.1.7.2.1), p. 395. ξ_v as an element of D = Fˣ. -/
@[expose] def xi : Fˣ := Units.mk0 (xiInteger c D : F) (xi_ne_zero c D)

/-- Paper: Complete (IV.1.7.2.1), p. 395. The same scalar in Eˣ. -/
@[expose] def localXi : Eˣ := Units.map (algebraMap F E).toMonoidHom (xi c D)

section

private theorem compatible_completion_continuous [Algebra E K]
    (h : IsCompatibleCompletion D.v D.w.w D.loc) : Continuous (algebraMap E K) := by
  apply continuous_of_continuousAt_zero (algebraMap E K)
  have hopen : IsOpen ((D.v.adicCompletionIntegers F).toSubring : Set E) :=
    Valued.isOpen_valuationSubring E
  have hn : Filter.map (fun b : O ↦ (b : E)) (nhds 0) = nhds (0 : E) :=
    hopen.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : O)
  rw [ContinuousAt, ← hn, Filter.tendsto_map'_iff]
  have hcomp : (algebraMap E K) ∘ (fun b : O ↦ (b : E)) =
      (fun b : V ↦ (b : K)) ∘ D.loc.intMap := funext h
  rw [hcomp]
  simpa only [Function.comp_apply, ZeroMemClass.coe_zero, map_zero] using
    (continuous_subtypeVal.comp D.loc.intMap_continuous).tendsto (0 : O)

private theorem compatible_completion_extends [Algebra E K]
    (h : IsCompatibleCompletion D.v D.w.w D.loc) (x : F) :
    algebraMap E K (algebraMap F E x) = algebraMap H K (algebraMap F H x) := by
  have hext : (algebraMap E K).comp (algebraMap F E) =
      (algebraMap H K).comp (algebraMap F H) := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 F)
    intro b
    simp only [RingHom.comp_apply]
    have hF : algebraMap F E (algebraMap (𝓞 F) F b) =
        (algebraMap (𝓞 F) O b : E) := rfl
    have hH (a : 𝓞 H) : (algebraMap (𝓞 H) V a : K) = algebraMap H K (algebraMap (𝓞 H) H a) := rfl
    rw [hF, h, D.loc.intMap_extends, hH,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H,
      IsScalarTower.algebraMap_apply (𝓞 F) F H]
  exact RingHom.congr_fun hext x

end

/-- Paper: Complete (IV.1.7.2.1), p. 395. The compatible local inclusion
has positive finite degree r_v, the exponent in the principal ideal. -/
theorem localDegree_spec [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    FiniteDimensional E K ∧ 0 < localDegree D.v ∧ Module.finrank E K = localDegree D.v := by
  have hdeg := localDegree_eq_finrank D.loc (algebraMap E K)
    (compatible_completion_continuous D h) (compatible_completion_extends D h)
  rw [toAlgebra_algebraMap] at hdeg
  have hpos : 0 < localDegree D.v := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  exact ⟨Module.finite_of_finrank_pos (hdeg.symm ▸ hpos), hpos, hdeg⟩

/-- Paper: Complete (IV.1.7.2.1), p. 395. The norm uses the principalizer
of the extended prime, distinct in role from the local choice D.π. -/
theorem localXi_norm [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    (localXi c D : E) = Algebra.norm E (algebraMap H K (c.pi D.v : H)) := by
  obtain ⟨ι, hι, hext, _, hnorm⟩ :=
    normParameter_localNorm c D.v D.w.w D.loc.liesOver _ (xiInteger_spec c D)
  have heq : ι = algebraMap E K := RingHom.ext (congrFun
    ((D.v.denseRange_algebraMap F).equalizer hι (compatible_completion_continuous D h)
      (funext fun x ↦ (hext x).trans (compatible_completion_extends D h x).symm)))
  rw [heq, toAlgebra_algebraMap] at hnorm
  exact hnorm.symm

section

open scoped nonZeroDivisors in
private theorem xi_principalizer :
    idealPrincipalizer c (primeIdeal D.v ^ localDegree D.v) =
      algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) := by
  have hprime : idealPrincipalizer c (primeIdeal D.v) = c.pi D.v := by
    have hp := congrArg Prod.fst (primePairProduct_eq c (primeIdeal D.v) [D.v] (by simp))
    simpa only [primePairProduct, List.foldr_cons, List.foldr_nil, map_one, mul_one] using hp.symm
  have hpow (n : ℕ) : idealPrincipalizer c (primeIdeal D.v ^ n) =
      ∏ j ∈ Finset.range n, RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal D.v) ^ j) (c.pi D.v) := by
    induction n with
    | zero =>
        have hp := congrArg Prod.fst (primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil]))
        simpa only [pow_zero, Finset.range_zero, Finset.prod_empty] using
          (show idealPrincipalizer c 1 = 1 from hp.symm)
    | succ n ih =>
        rw [pow_succ, idealPrincipalizer_mul, ih, hprime, Finset.prod_range_succ,
          show g.sigma (primeIdeal D.v ^ n) = g.sigma (primeIdeal D.v) ^ n from
            by simp only [Ground.sigma, map_pow]]
  rw [xiInteger_spec, localDegree_eq_orderOf_sigma g, hpow]
  rfl

private theorem inverse_series_congr {R : Type} [CommRing R] {f g : PowerSeries R}
    {hf : IsUnit (PowerSeries.coeff 1 f)} {hg : IsUnit (PowerSeries.coeff 1 g)} (h : f = g) :
    f.substInvOfIsUnit hf = g.substInvOfIsUnit hg := by
  subst g
  rfl

end

/-- Paper: Complete IV.1.7.2, p. 396. The reduction of the scalar on
the original formal module is the cardinality power Frobenius. -/
theorem xi_reduction (M : IntegralModel c) :
    (M.action.act (xiInteger c D)).toPowerSeries.map
      ((IsLocalRing.residue V).comp (algebraMap (𝓞 H) V)) = PowerSeries.X ^ Nat.card k := by
  let n : ℕ+ := ⟨localDegree D.v, by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos⟩
  have hσ : g.sigma (primeIdeal D.v ^ localDegree D.v) = 1 := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (map_pow (g.artin.toMonoidHom.comp ClassGroup.mk0) _ _).trans (pow_orderOf_eq_one _)
  have hs : (M.action.act (xiInteger c D)).toPowerSeries =
      (M.idealHom (primeIdeal D.v ^ localDegree D.v)).toPowerSeries := by
    apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective («K» := H))
    rw [M.action_map, M.idealHom_map, isogenySeries, scalarSeries]
    have hone : (1 : Gal(H/F)).toRingHom = RingHom.id H := rfl
    simp only [xi_principalizer, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H]
    apply congrArg (PowerSeries.subst _)
    apply inverse_series_congr
    rw [hσ, hone, PowerSeries.map_id, id_eq]
  have hcard : D.v.asIdeal.absNorm ^ localDegree D.v = Nat.card k := by
    let := D.loc.liesOver
    let := g.unramified D.w.w
    have : IsGalois F H := g.abelian.toIsGalois
    have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal D.v)) D.w.w.asIdeal :=
      g.arithmetic D.v D.w.w D.loc.liesOver
    rw [localDegree_eq_orderOf_sigma g, Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt _ hf,
      Ideal.absNorm_pow_inertiaDeg, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (D.w.w.residueFieldEquivAdicCompletionIntegers («K» := H)).toEquiv
  rw [hs, PowerSeries.map_comp, ← hcard]
  exact M.divisionSeries_reduction D.loc n

/-- Paper: Complete (IV.1.7.2.2), p. 395. Profinite exponentiation of ξ_v
is uniquely determined on the dense copy of ℤ. -/
theorem existsUnique_xiPowers :
    ∃! f : Zhat →ₜ* Ehat, ∀ n : ℤ,
      f (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) := by
  let φ := (eta Eˣ).comp (zpowersHom Eˣ (localXi c D))
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Multiplicative ℤ) Ehat).symm φ
  have hf (n : ℤ) : f (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) :=
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ φ
      (Multiplicative.ofAdd n)
  refine ⟨f, hf, fun other hother ↦ ?_⟩
  apply TauCeti.ProfiniteCompletion.continuousMonoidHom_ext
  intro n
  exact (hother n.toAdd).trans (hf n.toAdd).symm

/-- Paper: Complete (IV.1.7.2.2), p. 395. Continuous powers of the completed norm parameter. -/
def xiPowers : Zhat →ₜ* Ehat := (existsUnique_xiPowers c D).exists.choose

/-- Evaluation at an ordinary integer, including negative exponents. -/
theorem xiPowers_apply (n : ℤ) :
    xiPowers c D (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) :=
  (existsUnique_xiPowers c D).exists.choose_spec n

section

open TauCeti ValuativeRel

variable {B : Type} [Field B] [NumberField B] (v : HeightOneSpectrum (𝓞 B))

local notation "Kv" => v.adicCompletion B
local notation "Ov" => v.adicCompletionIntegers B
local notation "GalKv" => Gal(AlgebraicClosure Kv / Kv)

private theorem isLocalIntegral_coe_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (z : L) :
    IsLocalIntegral v (z : AlgebraicClosure Kv) ↔ valuation L z ≤ 1 := by
  let f := (algebraMap Kv L).comp (v.adicCompletionIntegers B).subtype
  let : Algebra Ov L := f.toAlgebra
  let : IsScalarTower Ov Kv L := IsScalarTower.of_algebraMap_eq' rfl
  exact (RingHom.IsIntegralElem.map_iff L.val.injective).trans
    ((v.valuation_integers_adicCompletionIntegers («K» := B)).isIntegral_iff_valuation_le_one z)

private theorem residueFrobeniusPower_of_artinFrobenius (σ : GalKv) (hσ : IsArithFrobeniusLift Kv σ) :
    IsResidueFrobeniusPower v σ 1 := by
  intro y hy
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one]
  let P := minpoly Kv y
  let L := IntermediateField.adjoin Kv (P.rootSet (AlgebraicClosure Kv))
  have hL : Polynomial.IsSplittingField Kv L P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional Kv L := Polynomial.IsSplittingField.finiteDimensional L P
  have : Normal Kv L := Normal.of_isSplittingField (hFEp := hL)
  let := finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) L
  let := finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) L
  let yL : L := ⟨y, IntermediateField.subset_adjoin _ _
    ((minpoly.monic (Algebra.IsIntegral.isIntegral y)).mem_rootSet.mpr (minpoly.aeval _ _))⟩
  let t : 𝒪[L] := ⟨yL, (isLocalIntegral_coe_iff v yL).mp hy⟩
  let b : 𝒪[L] := (σ.restrictNormal L) • t - t ^ v.asIdeal.absNorm
  have hb : IsLocalRing.residue 𝒪[L] b = 0 := by
    simp only [b, map_sub, map_pow, IsLocalRing.ResidueField.residue_smul,
      hσ.restrictNormal_smul_residueField_eq_pow L, v.natCard_residueField_adicCompletion_eq_absNorm,
      sub_self]
  let j : 𝒪[L] →+* AlgebraicClosure Kv :=
    L.val.toRingHom.comp (valuation L).integer.subtype
  have hcoe : j b = σ y - y ^ v.asIdeal.absNorm := by
    simp only [b, map_sub, map_pow]
    have hact : j ((σ.restrictNormal L) • t) = σ y := by
      show ((↑((σ.restrictNormal L) • t) : L) : AlgebraicClosure Kv) = σ y
      rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
    rw [hact]
    rfl
  rw [← hcoe]
  refine ⟨(isLocalIntegral_coe_iff v (b : L)).mpr b.property, fun z hz hzi ↦ ?_⟩
  have hz' : z = L.val.toRingHom (b : L)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hz
  have hint : IsLocalIntegral v (L.val.toRingHom (b : L)⁻¹) := by
    rw [← hz']
    exact hzi
  let bi : 𝒪[L] := ⟨(b : L)⁻¹, (isLocalIntegral_coe_iff v _).mp hint⟩
  have hbi : j bi = z := hz'.symm
  have hj : Function.Injective j := L.val.injective.comp Subtype.val_injective
  have hmul : bi * b = 1 := by
    apply hj
    rw [map_mul, map_one, hbi]
    exact hz
  have hres := congrArg (IsLocalRing.residue 𝒪[L]) hmul
  simp only [map_mul, map_one, hb, mul_zero, zero_ne_one] at hres

private theorem residueFrobeniusPower_of_uniformizer_artin (x : Kvˣ) (hx : adicOrd v x = 1)
    (σ : GalKv) (hσ : ab σ = ClassFieldTheory.artinMap Kv x) :
    IsResidueFrobeniusPower v σ 1 := by
  apply residueFrobeniusPower_of_artinFrobenius v σ
  apply ClassFieldTheory.isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer Kv _ σ hσ
  apply v.isUniformizer_iff_valued_eq_exp_neg_one.mpr
  rw [adicOrd, neg_eq_iff_eq_neg] at hx
  rw [← hx, WithZero.exp_log ((Valued.v.ne_zero_iff).mpr x.ne_zero)]

end

/-- Paper: Complete IV.1.7.2, p. 395. Arithmetic normalization of rec_E.
Every lift of the image of a uniformizer acts by arithmetic Frobenius. -/
theorem reciprocity_uniformizer (x : Eˣ) (hx : adicOrd D.v x = 1)
    (σ : GE) (hσ : ab σ = localReciprocity F D.v (eta Eˣ x)) :
    IsResidueFrobeniusPower D.v σ 1 := by
  rw [localReciprocity_apply] at hσ
  exact residueFrobeniusPower_of_uniformizer_artin D.v x hx σ hσ

end Norm

variable {A : ClosureData D} {p : Points M A} (e : Pinned p)

section

open TauCeti

private theorem scalar_eval_hom (W : IntegralLocalTest M D.w.w)
    (x : W.test.carrier) (hx : IsTopologicallyNilpotent x) :
    ∃ ψ : PowerSeries V →+* W.test.carrier, ∀ b : O,
      HasSum (fun i : ℕ ↦ W.toV (PowerSeries.coeff i (series D M b)) * x ^ i)
        (ψ (series D M b)) := by
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : CompleteSpace W.test.plus := W.test.completeSpace_plus
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  let f := W.toV.codRestrict W.test.plus W.map_plus
  have hf : Continuous f := W.continuous_toV.subtype_mk W.map_plus
  let t : W.test.plus := ⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩
  have ht : PowerSeries.HasEval t := W.test.isTopologicallyNilpotent_plus hx
  refine ⟨W.test.plus.subtype.comp (PowerSeries.eval₂Hom hf ht), fun b ↦ ?_⟩
  rw [RingHom.comp_apply, PowerSeries.coe_eval₂Hom]
  have h := (PowerSeries.hasSum_eval₂ hf ht (series D M b)).map W.test.plus.subtype
    continuous_subtypeVal
  convert h using 1
  funext i
  rw [Function.comp_apply, map_mul, map_pow]
  rfl

-- After clearing denominators, [b] - [d'] is [b - d'] times a unit.
-- A nonzero difference scalar has some unit coordinate on the punctured tower.
private theorem translate_integral_injective (W : IntegralLocalTest M D.w.w)
    [Nontrivial W.test.carrier] (a t : Eˣ) (d : O) (hd : (d : E) = t)
    (he : (translate D a W).pt = (translate D t W).pt) :
    a = t := by
  by_contra ha
  let y := (a : E) - (t : E)
  have hy : y ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha (Units.ext h))
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  let d' := d * (D.w.p : O) ^ m
  have hd' : (d' : E) = (t : E) * (D.w.p : E) ^ m := by
    exact (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans (by
      rw [map_pow, map_natCast]; exact congrArg (· * _) hd)
  let u := Units.mk0 y hy
  have hu : ((b - d' : O) : E) = (u : E) * (D.w.p : E) ^ m :=
    (map_sub (D.v.adicCompletionIntegers F).subtype b d').trans
      ((congrArg₂ (· - ·) hb hd').trans (sub_mul _ _ _).symm)
  obtain ⟨n, hn⟩ := (translate D u W).pt.exists_isUnit
  obtain ⟨ψ, hψ⟩ := scalar_eval_hom (D := D) W
    (W.pt.coord (n * ⟨D.w.p ^ m, pow_pos D.w.prime.pos m⟩)) (W.pt.isTopologicallyNilpotent _)
  have hbd : ψ (series D M b) = ψ (series D M d') := by
    rw [(hψ b).unique (translate_spec D a W m b hb n),
      (hψ d').unique (translate_spec D t W m d' hd' n), he]
  have hunit : IsUnit (ψ (series D M (b - d'))) :=
    ((hψ _).unique (translate_spec D u W m _ hu n)).symm ▸ hn
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨v, hv, hsub⟩ := (completedAction D M).exists_act_sub_act_eq_mul b d'
  have hzero : ψ (series D M (b - d')) * ψ v = 0 :=
    (map_mul ψ _ _).symm.trans ((congrArg ψ hsub.symm).trans
      ((map_sub ψ _ _).trans (sub_eq_zero.mpr hbd)))
  exact (hunit.mul (hv.map ψ)).ne_zero hzero

private theorem translate_xi_coord (z : Point M (Zs D)) (n : ℕ+) :
    (translate D (localXi c D) z.x.toIntegralLocalTest).pt.coord n =
      z.x.pt.coord n ^ Nat.card k := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let b := algebraMap (𝓞 F) O (xiInteger c D)
  have hb : (b : E) = (localXi c D : E) * (D.w.p : E) ^ 0 := by rw [pow_zero, mul_one]; rfl
  have hsum := translate_spec D (localXi c D) z.x.toIntegralLocalTest 0 b hb n
  have hi : (⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ : ℕ+) = 1 := Subtype.ext (pow_zero _)
  have hin : n * ⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ = n :=
    (congrArg (n * ·) hi).trans (mul_one n)
  rw [hin] at hsum
  have hc (i : ℕ) : z.x.toV (PowerSeries.coeff i (series D M b)) =
      if i = Nat.card k then 1 else 0 := by
    have h := congrArg (PowerSeries.coeff i) (xi_reduction c D M)
    rw [PowerSeries.coeff_map, RingHom.comp_apply, PowerSeries.coeff_X_pow] at h
    let ρ : k →+* z.x.test.carrier := z.x.coeff
    have hcomm : z.x.toV = ρ.comp (IsLocalRing.residue V) := z.x.comm.symm
    simp only [b, series, (completedAction_spec D M).1, localDiscMap, PowerSeries.coeff_map,
      hcomm]
    exact (congrArg ρ h).trans (by
      by_cases he : i = Nat.card k
      · rw [ite_eq_left he, ite_eq_left he, map_one]
      · rw [ite_eq_right he, ite_eq_right he, map_zero])
  refine hsum.unique ?_
  have h := hasSum_ite_eq (Nat.card k) (z.x.pt.coord n ^ Nat.card k)
  convert h using 1
  funext i
  rw [hc]
  by_cases hi : i = Nat.card k
  · subst i
    simp only [↓reduceIte, one_mul]
  · simp only [hi, ↓reduceIte, zero_mul]

end

section

local notation "Index" => { N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex }

variable (p)

private theorem transport_pi_eval {ι R L : Type*} [Finite ι] [CommRing R]
    [Field L] [Algebra R L] (f : (ι → R) →ₐ[R] L) :
    ∃ r, ∀ t, f t = algebraMap R L (t r) := by
  let P : PrimeSpectrum (ι → R) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  have hmem : t - algebraMap R (ι → R) (t r) ∈ P.asIdeal := by
    rw [← hQ]
    change (Pi.evalRingHom (fun _ : ι ↦ R) r) (t - algebraMap R (ι → R) (t r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (t r)).symm ▸ Q.asIdeal.zero_mem
  change f (t - algebraMap R (ι → R) (t r)) = 0 at hmem
  rwa [map_sub, f.commutes, sub_eq_zero] at hmem

private theorem transport_label {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : ∃ r, IsSheet p R x r := by
  let := N.property
  let z := closedPoint p
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  obtain ⟨r, hr⟩ := transport_pi_eval (f.comp (R.split z.x).symm.toAlgHom)
  refine ⟨r, fun t ↦ ?_⟩
  calc
    (closedPoint p).value R.Y x t = f t := rfl
    _ = _ := by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
        hr (R.split z.x t)

-- Realize the translation by the monodromy component as a morphism of the
-- cover. Naturality then carries that same permutation across any fibre path.
private theorem translation_morphism {N : Index} (R : ScalarCover M N) (γ : Aut p.integralFiber) :
    ∃ d : R.Y ⟶ R.Y, (∀ U t r, R.split U (d.app U t) r =
      R.split U t ((theta p γ).val N * r)) ∧
      ∀ x, p.integralFiber.map d x = γ.asIso.hom.app R.Y x := by
  let a := (theta p γ).val N
  let app (U : X M (integral D)) : (R.Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    (R.split U).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (a * i)).comp
        (R.split U).toAlgHom)
  have happ (U : X M (integral D)) (t : (R.Y.alg U).obj) (i : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) i = R.split U t (a * i) :=
    congrFun ((R.split U).apply_symm_apply _) i
  let d : R.Y ⟶ R.Y := ⟨app, fun {U W} f t ↦ by
    apply (R.split W).injective
    funext i
    calc
      _ = _ := happ W (R.Y.pull f t) i
      _ = _ := R.diagonal f t (a * i)
      _ = f.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk f.a * i)) :=
        congrArg f.φ.toRingHom ((congrArg (R.split U t)
          (mul_left_comm (QuotientGroup.mk f.a) a i)).trans (happ U t _).symm)
      _ = _ := (R.diagonal f (app U t) i).symm⟩
  refine ⟨d, happ, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := transport_label p R x
  apply (sheet_existsUnique p R (a * r)).unique _ (theta_apply p R γ x r hr)
  intro t
  exact (hr (app _ t)).trans (congrArg (algebraMap _ _) (happ _ t r))

private theorem theta_of_transport (z : Point M (Z D)) (l : p.integralFiber ≅ z.fiber)
    (γ : Aut p.integralFiber) (f : LocalCompletion.Arrow (Z D) z.x z.x) (τ : z.Ω ≃+* z.Ω)
    (ht : Transport z (Aut.of (l.symm ≪≫ γ.asIso ≪≫ l)) f τ) :
    theta p γ = eta Eˣ f.a⁻¹ := by
  classical
  apply Subtype.ext
  funext N
  let R := (scalarCover_nonempty M N).some
  obtain ⟨d, hd, hγ⟩ := translation_morphism p R γ
  let x : z.fiber.obj R.Y :=
    (Algebra.ofId z.x.test.carrier z.Ω).comp
      ((Pi.evalAlgHom z.x.test.carrier (fun _ ↦ z.x.test.carrier) 1).comp
        (R.split z.x).toAlgHom)
  have hconj : (Aut.of (l.symm ≪≫ γ.asIso ≪≫ l)).asIso.hom.app R.Y x =
      z.fiber.map d x := by
    have hnat := l.hom.naturality_apply d (l.inv.app R.Y x)
    rw [hγ, l.inv_hom_id_app_apply] at hnat
    exact hnat
  have he (t : (R.Y.alg z.x).obj) :
      τ (algebraMap _ z.Ω (R.split z.x t (QuotientGroup.mk f.a * ((theta p γ).val N * 1)))) =
        τ (algebraMap _ z.Ω (R.split z.x t 1)) := by
    refine (ht.1 _).trans ?_
    refine (congrArg (algebraMap z.x.test.carrier z.Ω)
      ((R.diagonal f t ((theta p γ).val N * 1)).symm.trans
        (hd z.x (R.Y.pull f t) 1).symm)).trans ?_
    have h := ht.2 R.Y x t
    rw [hconj] at h
    exact h
  let r := QuotientGroup.mk f.a * ((theta p γ).val N * 1)
  have hr : QuotientGroup.mk f.a * ((theta p γ).val N * 1) = 1 := by
    by_contra h
    have htest := he ((R.split z.x).symm (Pi.single r (1 : z.x.test.carrier)))
    simp only [r, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
      map_one, map_zero] at htest
    exact one_ne_zero htest
  rw [mul_one] at hr
  exact (eq_inv_of_mul_eq_one_right hr).trans (map_inv (QuotientGroup.mk' N.val.toSubgroup) f.a).symm

end

section

private theorem theta_special_transport (γ : Aut p.s)
    (f : LocalCompletion.Arrow (Zs D) (e.b.z.over (barToS D)).x (e.b.z.over (barToS D)).x)
    (τ : (e.b.z.over (barToS D)).Ω ≃+* (e.b.z.over (barToS D)).Ω)
    (ht : let h := Functor.isoWhiskerLeft ((barToS D).restrict M) e.path
          Transport (e.b.z.over (barToS D)) (Aut.of (h.symm ≪≫ γ.asIso ≪≫ h)) f τ) :
    theta p (p.fromS γ) = eta Eˣ f.a⁻¹ := by
  let h := Functor.isoWhiskerLeft ((barToS D).restrict M) e.path
  let l := Functor.isoWhiskerLeft ((sToV D).restrict M) h
  refine (congrArg (theta p) (induced_apply ((sToV D).restrict M)
    (Ψ := p.s) (Iso.refl p.integralFiber) γ)).trans ?_
  refine theta_of_transport p ((e.b.z.over (barToS D)).over (sToV D)) l _
    ((sToV D).onArrow f) τ ?_
  exact ⟨ht.1, fun Y x t ↦ ht.2 (((sToV D).restrict M).obj Y) x t⟩

private theorem coefficient_scalar (z : Point M (Zs D))
    (hz : Function.Injective (algebraMap z.x.test.carrier z.Ω))
    (γ : Aut z.fiber) (f : LocalCompletion.Arrow (Zs D) z.x z.x)
    (τ : z.Ω ≃+* z.Ω) (hτ : ∀ x, τ x = x ^ Nat.card k) (ht : Transport z γ f τ) :
    f.a = localXi c D := by
  have : Nontrivial z.x.test.carrier := ⟨0, 1, fun h ↦ zero_ne_one
    ((map_zero (algebraMap z.x.test.carrier z.Ω)).symm.trans
      ((congrArg _ h).trans (map_one _)))⟩
  refine translate_integral_injective z.x.toIntegralLocalTest f.a (localXi c D)
    (algebraMap (𝓞 F) O (xiInteger c D)) rfl ?_
  apply PuncturedTowerPoint.ext
  funext n
  rw [← f.point, PuncturedTowerPoint.map_coord, translate_xi_coord]
  apply hz
  rw [← ht.1, hτ, map_pow]

end

/-- Paper: Complete proof of Proposition IV.1.7.2.1, p. 396. At the
arithmetic residue generator the coefficient contribution is ξ_v⁻¹. -/
theorem scalar_frobenius :
    theta p (e.overV.symm (1, frobeniusAt D)) = eta Eˣ (localXi c D)⁻¹ := by
  obtain ⟨f, τ, hτ, ht⟩ := e.coefficient
  have hf := coefficient_scalar _ e.b.geometric.1 _ f τ hτ ht
  let γ := e.toCoordinates.overSpecial.symm (1, frobeniusAt D)
  have hγ : p.fromS γ = e.overV.symm (1, frobeniusAt D) := by
    have hs : ⇑p.specialIso = ⇑p.fromS :=
      ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
    rw [← hs]
    exact e.overV.eq_symm_apply.mpr (e.toCoordinates.overSpecial.apply_symm_apply _)
  rw [← hγ, theta_special_transport e γ f τ ht, hf]

section

private theorem lgc354_geometric_sheet (σ : GE)
    (f : LocalCompletion.Arrow (Zbar D) e.b.z.x e.b.z.x)
    (τ : e.b.z.Ω ≃+* e.b.z.Ω)
    (ht : Transport e.b.z
      (Aut.of (e.path.symm ≪≫ (e.toCoordinates.overBar.symm σ).asIso ≪≫ e.path)) f τ) :
    thetaC p (e.overC.symm σ) = eta Eˣ f.a⁻¹ := by
  let γ := e.toCoordinates.overBar.symm σ
  have hbar : e.overV (p.fromS (p.fromBar γ)) = (σ, 1) := by
    have h := e.toCoordinates.horizontal γ
    have hs : ⇑p.specialIso = ⇑p.fromS :=
      ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
    rw [← hs]
    simpa only [Coordinates.overSpecial, ContinuousMulEquiv.trans_apply,
      γ, ContinuousMulEquiv.apply_symm_apply] using h
  have hgen : e.overV (p.fromη (p.fromC (e.overC.symm σ))) = (σ, 1) := by
    rw [e.toCoordinates.toIntegral, e.toCoordinates.toGeneric, e.overC.apply_symm_apply]
    simp only [map_one]
  have hsame := e.overV.injective (hgen.trans hbar.symm)
  rw [thetaC, ContinuousMonoidHom.coe_comp, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, Function.comp_apply, hsame]
  apply theta_special_transport e (p.fromBar γ) ((barToS D).onArrow f) τ
  dsimp only
  let T := (barToS D).restrict M
  let h : p.s ≅ (e.b.z.over (barToS D)).fiber := Functor.isoWhiskerLeft T e.path
  have hconj : Aut.of (h.symm ≪≫ (p.fromBar γ).asIso ≪≫ h) =
      Aut.of (Functor.isoWhiskerLeft T (e.path.symm ≪≫ γ.asIso ≪≫ e.path)) := by
    have hrestrict : p.fromBar γ = Aut.of (Functor.isoWhiskerLeft T γ.asIso) := by
      refine (induced_apply T (Iso.refl p.s) γ).trans ?_
      apply Aut.ext
      ext Y x
      rfl
    exact (congrArg (fun ξ : Aut p.s ↦ Aut.of (h.symm ≪≫ ξ.asIso ≪≫ h)) hrestrict).trans (by
      apply Aut.ext
      ext Y x
      rfl)
  change Transport (e.b.z.over (barToS D)) (Aut.of (h.symm ≪≫ (p.fromBar γ).asIso ≪≫ h))
    ((barToS D).onArrow f) τ
  refine Eq.mpr (congrArg (fun ξ ↦ Transport (e.b.z.over (barToS D)) ξ
    ((barToS D).onArrow f) τ) hconj) ?_
  exact ⟨ht.1, fun Y x t ↦ ht.2 (T.obj Y) x t⟩

end

section

open TauCeti

private local instance lgc354_prime : Fact D.w.p.Prime := ⟨D.w.prime⟩
private local instance lgc354_lt_nonunit : Fact (¬ IsUnit (D.w.p : ltIntegers A)) := ⟨lt_nonunit A⟩
private local instance lgc354_c_nonunit : Fact (¬ IsUnit (D.w.p : normedFieldPlus A.C)) :=
  ⟨nonunit_in_C A⟩

private theorem lgc354_tilt_unit (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n) :
    let ι := PreTilt.map D.w.p (Subring.inclusion (division_le A))
    PreTilt.map D.w.p a.τ.toRingHom (ι (e.b.parameter.e (residueStage D PowerSeries.X))) =
      ι (e.b.parameter.e (residueStage D
        ((e.b.standard.action.act a.unit.val).toPowerSeries.map (IsLocalRing.residue O)))) := by
  dsimp only
  apply PreTilt.ext
  intro i
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (PreTilt.coeff i (e.b.parameter.e (residueStage D PowerSeries.X)))
  have hu := e.b.parameter.units a.unit a.onLT a.division i x hx
  rw [PreTilt.coeff_map, PreTilt.coeff_map, PreTilt.coeff_map, ← hx, ← hu,
    ModP.map_mk, ModP.map_mk, ModP.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (a.restrict x).symm)

-- On the special fibre, translating by a nonzero difference gives a unit
-- in the first coordinate. Thus this coordinate alone detects the scalar.
private theorem lgc354_scalar_injective (W : IntegralLocalTest M D.w.w)
    [Nontrivial W.test.carrier] (a t : Eˣ) (d : O) (hd : (d : E) = t)
    (hπ : W.toV D.w.π = 0)
    (he : (translate D a W).pt.coord 1 = (translate D t W).pt.coord 1) :
    a = t := by
  by_contra ha
  let y := (a : E) - (t : E)
  have hy : y ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha (Units.ext h))
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  let d' := d * (D.w.p : O) ^ m
  have hd' : (d' : E) = (t : E) * (D.w.p : E) ^ m := by
    exact (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans (by
      rw [map_pow, map_natCast]; exact congrArg (· * _) hd)
  let u := Units.mk0 y hy
  have hu : ((b - d' : O) : E) = (u : E) * (D.w.p : E) ^ m :=
    (map_sub (D.v.adicCompletionIntegers F).subtype b d').trans
      ((congrArg₂ (· - ·) hb hd').trans (sub_mul _ _ _).symm)
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  have hn := (T.punctured (translate D u W)).isUnit
  rw [T.root_special (translate D u W) hπ] at hn
  obtain ⟨ψ, hψ⟩ := scalar_eval_hom (D := D) W
    (W.pt.coord (1 * ⟨D.w.p ^ m, pow_pos D.w.prime.pos m⟩)) (W.pt.isTopologicallyNilpotent _)
  have hbd : ψ (series D M b) = ψ (series D M d') := by
    rw [(hψ b).unique (translate_spec D a W m b hb 1),
      (hψ d').unique (translate_spec D t W m d' hd' 1), he]
  have hunit : IsUnit (ψ (series D M (b - d'))) :=
    ((hψ _).unique (translate_spec D u W m _ hu 1)).symm ▸ hn
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨v, hv, hsub⟩ := (completedAction D M).exists_act_sub_act_eq_mul b d'
  have hzero : ψ (series D M (b - d')) * ψ v = 0 :=
    (map_mul ψ _ _).symm.trans ((congrArg ψ hsub.symm).trans
      ((map_sub ψ _ _).trans (sub_eq_zero.mpr hbd)))
  exact (hunit.mul (hv.map ψ)).ne_zero hzero

local notation "Fq" => IsLocalRing.ResidueField O
local notation "OC" => normedFieldPlus A.C

variable (D)

private theorem lgc354_residue_char : CharP Fq D.w.p := by
  apply D.v.charP_residueField_adicCompletionIntegers («K» := F) D.w.p
  rw [D.q_spec.2.2, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 F ⧸ D.v.asIdeal) (residueChar D.v)

private theorem lgc354_fixed_lift (b : Fq) :
    ∃ a : O, a ^ D.q = a ∧ IsLocalRing.residue O a = b := by
  have : CharP Fq D.w.p := lgc354_residue_char D
  have : CharP (O ⧸ IsLocalRing.maximalIdeal O) D.w.p := lgc354_residue_char D
  let f := Perfection.lift D.w.p Fq Fq (RingHom.id _)
  let t := Perfection.teichmuller D.w.p (IsLocalRing.maximalIdeal O)
  let _ := Fintype.ofFinite Fq
  have hb : b ^ D.q = b := by
    rw [D.q_spec.2.1, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card b
  refine ⟨t (f b), ?_, Perfection.mk_teichmuller (f b)⟩
  exact (map_pow t (f b) D.q).symm.trans
    (congrArg t ((map_pow f b D.q).symm.trans (congrArg f hb)))

variable {D}

open PowerSeries

private theorem lgc354_zero (z : Point M (Zbar D)) : z.x.toV D.w.π = 0 := by
  have h : IsLocalRing.residue V D.w.π = 0 := by
    have hm : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      Valuation.maximalIdeal_eq_span_of_map_eq_exp_neg_one Valued.v D.w.uniformizer
    rw [IsLocalRing.residue_eq_zero_iff, hm]
    exact Ideal.mem_span_singleton_self _
  have hz : (Zbar D).base.ι D.w.π = 0 :=
    (congrArg (algebraMap k (AlgebraicClosure k)) h).trans (map_zero _)
  rw [← z.x.comm, RingHom.comp_apply, hz, map_zero]

private theorem lgc354_nil_fixed {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CharP R D.w.p] (x y : R) (hx : x ^ D.q = x) (hy : y ^ D.q = y)
    (h : IsTopologicallyNilpotent (x - y)) : x = y := by
  have hq : D.q = D.w.p ^ D.v.asIdeal.inertiaDeg ℤ := by
    rw [Place.q, absNorm_eq_residueChar_pow_inertiaDeg, D.q_spec.2.2]
  have hs : (x - y) ^ D.q = x - y := by
    rw [hq, sub_pow_char_pow, ← hq, hx, hy]
  have hp (n : ℕ) : (x - y) ^ (D.q ^ n) = x - y := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, ih, hs]
  have ht := h.comp (tendsto_pow_atTop_atTop_of_one_lt D.q_spec.1)
  simp only [Function.comp_def, hp] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

private def lgc354_stage (b : DivisionPoint M A) : PowerSeries O →+* b.z.x.test.plus :=
  b.tilt.toRingHom.comp ((PreTilt.map D.w.p (Subring.inclusion (division_le A))).comp
    (b.parameter.e.toRingHom.comp ((residueStage D).comp (PowerSeries.map (IsLocalRing.residue O)))))

-- On Teichmüller lifts the two maps differ by a topologically nilpotent
-- element fixed by the q-power map, so their values agree.
private theorem lgc354_constants (b : DivisionPoint M A) (d : O) :
    (lgc354_stage b (C d)).val = b.z.x.toV (D.loc.intMap d) := by
  let W := b.z.x
  have : Nontrivial W.test.carrier :=
    (algebraMap W.test.carrier b.z.Ω).domain_nontrivial
  have : CharP Fq D.w.p := lgc354_residue_char D
  let L := lgc354_stage b
  let j : Fq →+* W.test.carrier := W.test.plus.subtype.comp (b.tilt.toRingHom.comp
    ((PreTilt.map D.w.p (Subring.inclusion (division_le A))).comp
      (b.parameter.e.toRingHom.comp ((residueStage D).comp PowerSeries.C))))
  have : CharP W.test.carrier D.w.p := charP_of_injective_ringHom j.injective D.w.p
  obtain ⟨a, ha, had⟩ := lgc354_fixed_lift D (IsLocalRing.residue O d)
  have h₁ : (L (C d)).val = j (IsLocalRing.residue O a) := by
    rw [had]
    simp only [L, lgc354_stage, RingHom.comp_apply, map_C]
    rfl
  have h₂ : W.toV (D.loc.intMap d) = W.toV (D.loc.intMap a) := by
    have hd : D.π ∣ d - a := by
      rw [← Ideal.mem_span_singleton, ← D.prime.maximalIdeal_eq,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, had, sub_self]
    have he := map_dvd W.toV (map_dvd D.loc.intMap hd)
    rw [D.common, show W.toV D.w.π = 0 from lgc354_zero b.z, map_sub, map_sub, zero_dvd_iff, sub_eq_zero] at he
    exact he
  rw [h₁, h₂]
  apply lgc354_nil_fixed (D := D)
  · rw [← map_pow, ← map_pow, ha]
  · rw [← map_pow, ← map_pow, ha]
  let x : ltIntegers A := ⟨(A.integers (D.loc.intMap a)).val,
    subset_closure (Subfield.subset_closure (Or.inl ⟨a, rfl⟩)), (A.integers _).property⟩
  have hc := b.parameter.constants a x ha rfl
  have ht := b.constants (PreTilt.map D.w.p (Subring.inclusion (division_le A))
    (b.parameter.e (residueStage D (C (IsLocalRing.residue O a))))) (A.integers (D.loc.intMap a))
    (by rw [PreTilt.coeff_map, hc, ModP.map_mk]; rfl)
  have hcomm : b.z.x.coeff (A.red (A.integers (D.loc.intMap a))) = W.toV (D.loc.intMap a) :=
    (congrArg b.z.x.coeff (RingHom.congr_fun A.residue _)).trans (RingHom.congr_fun b.z.x.comm _)
  rw [← hcomm]
  exact ht

private theorem lgc354_subst {R : Type*} [CommRing R] {f : PowerSeries R} (hf : HasSubst f) :
    ∃ s : PowerSeries R →+* PowerSeries R, ∀ P, s P = P.subst f :=
  ⟨(substAlgHom (R := R) hf).toRingHom, fun P ↦ congrFun (coe_substAlgHom (R := R) hf) P⟩

private theorem lgc354_small {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace S]
    [IsLinearTopology S S] {φ : PowerSeries R →+* S} (h : IsTopologicallyNilpotent (φ PowerSeries.X))
    {P : PowerSeries R} (hc : constantCoeff P = 0) : IsTopologicallyNilpotent (φ P) := by
  obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr hc
  rw [map_mul]
  exact h.mul_right _

private theorem lgc354_cancel {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S] [IsLinearTopology S S]
    {G J : FormalGroup R} (l : FormalGroupIso G J) (φ ψ : PowerSeries R →+* S)
    (hc : ∀ a, φ (C a) = ψ (C a)) (hx : IsTopologicallyNilpotent (ψ PowerSeries.X))
    (he : φ l.toHom.toPowerSeries = ψ l.toHom.toPowerSeries) :
    φ PowerSeries.X = ψ PowerSeries.X := by
  obtain ⟨s, hs⟩ := lgc354_subst l.toHom.hasSubst
  have hsx : s PowerSeries.X = l.toHom.toPowerSeries :=
    (hs _).trans (subst_X l.toHom.hasSubst)
  have h : φ.comp s = ψ.comp s := by
    apply chart_series_hom_ext_plus
    · apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, hs, subst_C]
      exact hc a
    · rw [RingHom.comp_apply, RingHom.comp_apply, hsx, he]
    · rw [RingHom.comp_apply, hsx]
      exact lgc354_small hx l.toHom.zero_constantCoeff
  have hi := RingHom.congr_fun h l.invHom.toPowerSeries
  rwa [RingHom.comp_apply, RingHom.comp_apply, hs, l.subst_toHom_invHom] at hi

-- Evaluate at the original coordinate and identify the changed parameter with
-- the stage-zero map on every integral power series.
private theorem lgc354_eval (b : DivisionPoint M A) :
    ∃ φ : PowerSeries OC →+* b.z.x.test.plus,
      (φ PowerSeries.X).val = b.z.x.pt.coord 1 ∧
      (∀ d, (φ (C d)).val = b.z.x.coeff (A.red d)) ∧
      (∀ r : O, ∀ t : Eˣ, (t : E) = r →
        (φ ((series D M r).map A.integers)).val =
          (translate D t b.z.x.toIntegralLocalTest).pt.coord 1) ∧
      φ b.change.equiv.toHom.toPowerSeries = lgc354_stage b PowerSeries.X := by
  let j : OC →+* b.z.x.test.plus := (b.z.x.coeff.comp A.red).codRestrict _
    (fun d ↦ b.z.x.bounded _ trivial)
  obtain ⟨φ, hx, hc, hsum⟩ := chart_eval_series_plus b.z.x.test j (b.z.x.pt.isTopologicallyNilpotent 1)
  refine ⟨φ, hx, fun d ↦ congrArg Subtype.val (hc d), ?_, ?_⟩
  · intro r t ht
    have hs := translate_spec D t b.z.x.toIntegralLocalTest 0 r (by rw [pow_zero, mul_one, ht]) 1
    simp only [pow_zero, PNat.mk_one, mul_one] at hs
    have h (v : V) : (j (A.integers v)).val = b.z.x.toV v :=
      (congrArg b.z.x.coeff (RingHom.congr_fun A.residue v)).trans (RingHom.congr_fun b.z.x.comm v)
    have hh := hsum ((series D M r).map A.integers)
    simp only [coeff_map, h] at hh
    exact hh.unique hs
  · apply Subtype.ext
    have hh := (hsum b.change.equiv.toHom.toPowerSeries).unique b.division
    simp only [lgc354_stage, RingHom.comp_apply, map_X]
    exact hh

private theorem lgc354_standard (b : DivisionPoint M A) (φ : PowerSeries OC →+* b.z.x.test.plus)
    (hx : (φ PowerSeries.X).val = b.z.x.pt.coord 1)
    (hc : ∀ d, (φ (C d)).val = b.z.x.coeff (A.red d))
    (ht : φ b.change.equiv.toHom.toPowerSeries = lgc354_stage b PowerSeries.X)
    (r : O) :
    φ (b.change.equiv.toHom.toPowerSeries.subst ((series D M r).map A.integers)) =
      lgc354_stage b (b.standard.action.act r).toPowerSeries := by
  have : IsLinearTopology b.z.x.test.plus b.z.x.test.plus := b.z.x.test.isLinearTopology_plus
  obtain ⟨s, hs⟩ := lgc354_subst b.change.equiv.toHom.hasSubst
  let i := A.integers.comp D.loc.intMap
  have he : lgc354_stage b = (φ.comp s).comp (PowerSeries.map i) := by
    apply chart_series_hom_ext_plus
    · apply RingHom.ext
      intro d
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, map_C, hs,
        subst_C]
      apply Subtype.ext
      exact (lgc354_constants b d).trans ((RingHom.congr_fun b.z.x.comm (D.loc.intMap d)).symm.trans
        ((congrArg b.z.x.coeff (RingHom.congr_fun A.residue (D.loc.intMap d)).symm).trans
          (hc (i d)).symm))
    · rw [RingHom.comp_apply, RingHom.comp_apply, map_X, hs, subst_X b.change.equiv.toHom.hasSubst, ht]
    · rw [RingHom.comp_apply, RingHom.comp_apply, map_X, hs, subst_X b.change.equiv.toHom.hasSubst]
      refine lgc354_small ?_ b.change.equiv.toHom.zero_constantCoeff
      have h : IsTopologicallyNilpotent (φ PowerSeries.X).val := by
        rw [hx]
        exact b.z.x.pt.isTopologicallyNilpotent 1
      exact tendsto_subtype_rng.mpr h
  rw [b.change.linear, he, RingHom.comp_apply, RingHom.comp_apply, hs]

private theorem lgc354_pow (b : DivisionPoint M A) (n : ℕ) :
    lgc354_stage b (b.standard.action.act (D.π ^ n)).toPowerSeries =
      lgc354_stage b PowerSeries.X ^ (D.q ^ n) := by
  have hπ : lgc354_stage b (C D.π) = 0 := Subtype.ext
    ((lgc354_constants b D.π).trans (D.common.symm ▸ lgc354_zero b.z))
  induction n with
  | zero => rw [pow_zero, b.standard.action.act_one, FormalGroupHom.id_toPowerSeries, pow_zero, pow_one]
  | succ n ih =>
    have hs := (b.standard.action.act (D.π ^ n)).hasSubst
    rw [pow_succ', b.standard.action.act_mul_toPowerSeries, b.standard.uniformizer,
      subst_add hs, subst_mul hs, subst_C, subst_pow hs, subst_X hs]
    have hz : lgc354_stage b (MvPowerSeries.C D.π) = 0 := hπ
    rw [map_add, map_mul, hz, zero_mul, zero_add, map_pow, ih, pow_succ, pow_mul]

private theorem lgc354_move (b : DivisionPoint M A) (t : Eˣ) (r : O) (hr : (t : E) = r) :
    ∃ ψ : PowerSeries OC →+* b.z.x.test.plus,
      (ψ PowerSeries.X).val = (translate D t b.z.x.toIntegralLocalTest).pt.coord 1 ∧
      (∀ d, (ψ (C d)).val = b.z.x.coeff (A.red d)) ∧
      ψ b.change.equiv.toHom.toPowerSeries = lgc354_stage b (b.standard.action.act r).toPowerSeries := by
  obtain ⟨φ, hx, hc, he, ht⟩ := lgc354_eval b
  let : Algebra O V := D.loc.intMap.toAlgebra
  have hs : HasSubst ((series D M r).map A.integers) :=
    (((completedAction D M).act r).hasSubst.map A.integers)
  obtain ⟨s, hs'⟩ := lgc354_subst hs
  refine ⟨φ.comp s, ?_, fun d ↦ ?_, ?_⟩
  · rw [RingHom.comp_apply, hs', subst_X hs]
    exact he r t hr
  · rw [RingHom.comp_apply, hs', subst_C]
    exact hc d
  · rw [RingHom.comp_apply, hs']
    exact lgc354_standard b φ hx hc ht r

-- Compare transport followed by [πⁿ] with [u] in the standard coordinate,
-- then cancel the change of coordinate to recover the original scalar.
private theorem lgc354_return (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (π : Eˣ) (hπ : (π : E) = D.π) (f : LocalCompletion.Arrow (Zbar D) e.b.z.x e.b.z.x)
    (hf : ∀ x : PreTilt OC D.w.p, (f.φ.toRingHom (e.b.tilt x).val) ^ (D.q ^ n) =
      (e.b.tilt (PreTilt.map D.w.p a.τ.toRingHom x)).val) :
    π ^ n * f.a = Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit := by
  let W := e.b.z.x.toIntegralLocalTest
  let u := Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit
  have : Nontrivial W.test.carrier := (algebraMap W.test.carrier e.b.z.Ω).domain_nontrivial
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  have hp : ((π ^ n : Eˣ) : E) = ((D.π ^ n : O) : E) := by
    rw [Units.val_pow_eq_pow_val, hπ]
    exact (map_pow (D.v.adicCompletionIntegers F).subtype _ _).symm
  obtain ⟨φ, hx, hc, ht⟩ := lgc354_move e.b _ _ hp
  obtain ⟨ψ, hy, hd, hs⟩ := lgc354_move e.b u a.unit.val rfl
  let τ := (f.φ.toRingHom.comp W.test.plus.subtype).codRestrict W.test.plus
    (fun x ↦ f.φ.map_mem_plus _ x.property)
  have hh : (τ.comp φ) PowerSeries.X = ψ PowerSeries.X := by
    apply lgc354_cancel e.b.change.equiv
    · intro d
      apply Subtype.ext
      exact (congrArg f.φ.toRingHom (hc d)).trans
        ((RingHom.congr_fun f.coeff _).trans (hd d).symm)
    · have h : IsTopologicallyNilpotent (ψ PowerSeries.X).val := by
        rw [hy]
        exact (translate D u W).pt.isTopologicallyNilpotent 1
      exact tendsto_subtype_rng.mpr h
    · rw [RingHom.comp_apply, ht, hs, lgc354_pow, map_pow]
      apply Subtype.ext
      let x := PreTilt.map D.w.p (Subring.inclusion (division_le A))
        (e.b.parameter.e (residueStage D PowerSeries.X))
      have he := hf x
      dsimp only [x] at he
      rw [lgc354_tilt_unit e σ n a] at he
      simp only [lgc354_stage, RingHom.comp_apply, map_X]
      exact he
  refine lgc354_scalar_injective W _ u a.unit.val rfl (lgc354_zero e.b.z) ?_
  have hcoord {U Z : IntegralLocalTest M D.w.w} (h : U = Z) : HEq (U.pt.coord 1) (Z.pt.coord 1) := by
    subst Z
    rfl
  have hmul := hcoord (translate_mul D (π ^ n) f.a W)
  have hm : (translate D (π ^ n * f.a) W).pt.coord 1 =
      (translate D (π ^ n) (translate D f.a W)).pt.coord 1 := eq_of_heq hmul
  refine hm.trans ?_
  have hV : f.φ.toRingHom.comp e.b.z.x.toV = (translate D f.a W).toV := by
    rw [← e.b.z.x.comm, ← RingHom.comp_assoc, f.coeff]
    exact e.b.z.x.comm
  have hmap := translate_natural D (π ^ n) (W := W) (W' := translate D f.a W)
    ⟨⟨f.φ, f.point⟩, hV⟩
  exact (congrArg (fun P ↦ P.coord 1) hmap.symm).trans
    ((congrArg f.φ.toRingHom hx.symm).trans ((congrArg Subtype.val hh).trans hy))

end

/-- Paper: Complete IV.1.7.2, p. 396. On the dense test set the geometric
factor reads the inverse division character and the uniformizer to the
residue degree. The unit is fixed by the action on all division points. -/
theorem scalar_division (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (π : Eˣ) (hπ : (π : E) = D.π) :
    thetaC p (e.overC.symm σ) =
      eta Eˣ ((Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit)⁻¹ *
        π ^ n) := by
  obtain ⟨f, τ, hf, ht⟩ := e.geometric σ n a
  rw [lgc354_geometric_sheet e σ f τ ht, ← lgc354_return e σ n a π hπ f hf,
    mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

section

open TauCeti Polynomial IsLocalRing
local notation "P₀" => LubinTate.uniformizerPolynomial D.π D.q

private theorem lgc354_polynomial :
    IsLubinTatePolynomial D.π (Nat.card (ResidueField O)) P₀ := by
  rw [← D.q_spec.2.1]
  exact isLubinTatePolynomial_uniformizerPolynomial D.prime.not_isUnit D.q_spec.1

private theorem lgc354_datum_iterate (d : RelativeLubinTateDatum D.v D.v)
    (he : d.tau.toRingHom = RingHom.id O) (hf : d.frobHom.toPowerSeries = ((P₀) : PowerSeries O))
    (m : ℕ) : d.iterate m = (((P₀).comp^[m] Polynomial.X : Polynomial O) : PowerSeries O) := by
  have hp := lgc354_polynomial (D := D)
  rw [← hp.formalModule_act_uniformizer_pow D.prime]
  induction m with
  | zero =>
    rw [RelativeLubinTateDatum.iterate_zero, pow_zero, FormalModule.act_one,
      FormalGroupHom.id_toPowerSeries]
  | succ m ih =>
    rw [RelativeLubinTateDatum.iterate_succ, hf, he, PowerSeries.map_id, id_eq, ih,
      pow_succ, FormalModule.act_mul_toPowerSeries,
      IsLubinTateSeries.formalModule_act_uniformizer]

private theorem lgc354_standard_datum (S : StandardModule D) :
    ∃ d : RelativeLubinTateDatum D.v D.v, (d.xi : E) = D.π ∧
      (∀ r, (d.action.act r).toPowerSeries = (S.action.act r).toPowerSeries) ∧
      ∀ m, d.iterate m = (((P₀).comp^[m] Polynomial.X : Polynomial O) : PowerSeries O) := by
  let τ := RingEquiv.refl O
  have hid : τ.toRingHom = RingHom.id O := rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : FormalGroupHom S.law (S.law.map τ.toRingHom),
      φ.toPowerSeries = (S.action.act D.π).toPowerSeries := by
    rw [hid, FormalGroup.map_id]
    exact ⟨_, rfl⟩
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = D.π := by
    rw [hφ, S.action.coeff_one_act, Algebra.algebraMap_self_apply]
  have hval : Valued.v (D.π : E) = WithZero.exp (-1 : ℤ) :=
    D.v.valued_algebraMap_eq_exp_neg_one_of_irreducible D.prime
  have hred : IsLocalRing.residue O D.π = 0 := by
    by_contra hn
    exact D.prime.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  have hne : (D.π : E) ≠ 0 := fun h ↦ D.prime.ne_zero (Subtype.val_injective h)
  let d : RelativeLubinTateDatum D.v D.v :=
    { finite := inferInstance
      compat := fun _ ↦ rfl
      unramified := by rw [Algebra.algebraMap_self, Ideal.map_id]
      tau := τ
      tau_fix := fun _ ↦ rfl
      tau_frob := by
        intro x
        let : Fintype (IsLocalRing.ResidueField O) := Fintype.ofFinite _
        have hcard : D.v.asIdeal.absNorm = Fintype.card (IsLocalRing.ResidueField O) :=
          D.q_spec.2.1.trans Nat.card_eq_fintype_card
        rw [hcard]
        exact (_root_.FiniteField.pow_card (IsLocalRing.residue O x)).symm
      law := S.law
      action := S.action
      frobHom := φ
      frob_ord := by rw [adicOrd, hlin, hval, WithZero.log_exp, neg_neg]
      frob_reduction := by
        rw [hφ, S.uniformizer, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X,
          map_pow, PowerSeries.map_X]
        rw [hred, map_zero, zero_mul, zero_add, Place.q]
      frob_intertwine := fun a ↦ by
        rw [hφ, hid, PowerSeries.map_id, id_eq, ← S.action.act_mul_toPowerSeries,
          ← S.action.act_mul_toPowerSeries, mul_comm]
      xi := Units.mk0 _ hne
      xi_norm := by rw [hlin, Algebra.norm_self]; rfl }
  refine ⟨d, rfl, fun _ ↦ rfl, fun m ↦ ?_⟩
  exact lgc354_datum_iterate d hid
    (hφ.trans (S.uniformizer.trans (LubinTate.coe_uniformizerPolynomial _ _).symm)) m

variable (A)

private theorem lgc354_uniformizer_small :
    ‖(A.integers D.w.π : A.C)‖ < 1 := by
  apply (A.kernel _).mp
  have h := DFunLike.congr_fun A.residue D.w.π
  have hmem : D.w.π ∈ IsLocalRing.maximalIdeal V := by
    rw [← D.common, ← localUniformizer_span_eq_maximalIdeal D.loc D.π D.prime]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [RingHom.comp_apply, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).mpr
      hmem, map_zero] at h
  exact h

private theorem lgc354_root_small {x : A.C} (hx : ∃ n : ℕ, (ltStep A)^[n] x = 0) :
    ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at hn
    rw [hn, norm_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have h := ih hn
    have hp := lgc354_uniformizer_small A
    by_contra! hge
    have hle : ‖x‖ ≤ ‖x ^ D.q‖ := by
      rw [norm_pow]
      exact le_self_pow₀ hge (Nat.ne_of_gt (zero_lt_one.trans D.q_spec.1))
    have hlt : ‖(A.integers D.w.π : A.C) * x‖ < ‖x ^ D.q‖ := by
      rw [norm_mul]
      exact (mul_lt_of_lt_one_left (zero_lt_one.trans_le hge) hp).trans_le hle
    rw [ltStep, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
      max_eq_right hlt.le] at h
    exact (hge.trans hle).not_gt h

private theorem lgc354_iterate [Algebra O A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C)) (x : A.C) (n : ℕ) :
    aeval x ((LubinTate.uniformizerPolynomial D.π D.q).comp^[n] Polynomial.X) =
      (ltStep A)^[n] x := by
  induction n with
  | zero => exact aeval_X x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aeval_comp, ih,
      LubinTate.uniformizerPolynomial_def, map_add, map_pow, map_mul, aeval_C, aeval_X,
      hi, D.common, add_comm, ltStep]

private theorem lgc354_eval_root [Algebra O A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C))
    (x : A.C) (hx : ‖x‖ < 1) :
    ∃ φ : PowerSeries O →ₐ[O] A.C, φ PowerSeries.X = x ∧
      ∀ a : PowerSeries O, HasSum (fun n : ℕ ↦
        (A.integers (D.loc.intMap (PowerSeries.coeff n a)) : A.C) * x ^ n) (φ a) := by
  let R := normedFieldPlus A.C
  let i := A.integers.comp D.loc.intMap
  have : CompleteSpace R := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : IsUltrametricDist R :=
    ⟨fun a b c ↦ IsUltrametricDist.dist_triangle_max (a : A.C) (b : A.C) (c : A.C)⟩
  have : IsLinearTopology R R := isLinearTopology_of_norm_le_one (fun x : R ↦ x.property)
  let y : R := ⟨x, hx.le⟩
  have hy : PowerSeries.HasEval y := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have ci : Continuous i := (continuous_integers A).comp D.loc.intMap_continuous
  let φ := PowerSeries.eval₂Hom ci hy
  have ev (a : PowerSeries O) : φ a = PowerSeries.eval₂ i y a :=
    congrFun (PowerSeries.coe_eval₂Hom ci hy) a
  let ψ : PowerSeries O →ₐ[O] A.C :=
    { R.subtype.comp φ with
      commutes' := fun b ↦ by
        rw [hi, ← PowerSeries.C_eq_algebraMap]
        exact congrArg R.subtype ((ev _).trans (PowerSeries.eval₂_C i y b)) }
  have hψ (a : PowerSeries O) : ψ a = R.subtype (PowerSeries.eval₂ i y a) :=
    congrArg R.subtype (ev a)
  refine ⟨ψ, by rw [hψ, PowerSeries.eval₂_X]; rfl, fun a ↦ ?_⟩
  rw [hψ]
  have h := (PowerSeries.hasSum_eval₂ ci hy a).map R.subtype continuous_subtypeVal
  simp only [Function.comp_def, map_mul, map_pow] at h
  exact h

variable {A}

-- Both evaluations are algebra homomorphisms at the very same root of a
-- distinguished polynomial. Weierstrass division identifies them on all series.
private theorem lgc354_action (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (m : ℕ) (φ : PowerSeries O →+* AlgebraicClosure E)
    (hc : ∀ d : O, φ (PowerSeries.C d) = algebraMap E _ (d : E))
    (hz : φ (((P₀).comp^[m] Polynomial.X : Polynomial O) : PowerSeries O) = 0) :
    σ (φ PowerSeries.X) = φ (e.b.standard.action.act a.unit.val).toPowerSeries := by
  let i := (normedFieldPlus A.C).subtype.comp (A.integers.comp D.loc.intMap)
  let : Algebra O A.C := i.toAlgebra
  have hi (d : O) : algebraMap O A.C d = (A.integers (D.loc.intMap d) : A.C) := rfl
  let ψ : PowerSeries O →ₐ[O] A.C :=
    { e.j.comp φ with
      commutes' := fun d ↦ by
        rw [← PowerSeries.C_eq_algebraMap]
        exact (congrArg e.j (hc d)).trans ((e.overE d).trans (hi d).symm) }
  let y := ψ PowerSeries.X
  have hy : aeval y ((P₀).comp^[m] Polynomial.X) = 0 := by
    dsimp only [y]
    rw [← PowerSeries.algHom_coe_eq_aeval ψ]
    exact (congrArg e.j hz).trans (map_zero _)
  have ht : ∃ l, (ltStep A)^[l] y = 0 := ⟨m, (lgc354_iterate A hi y m).symm.trans hy⟩
  have hsmall := lgc354_root_small A ht
  let x : ltIntegers A := ⟨y, subset_closure (Subfield.subset_closure (Or.inr ht)), hsmall.le⟩
  obtain ⟨ev, hev, hs⟩ := lgc354_eval_root A hi y hsmall
  have hd := (lgc354_polynomial (D := D)).isDistinguishedAt_iterate m
  have he : ev = ψ := (hd.eq_aevalRoot hy hev).trans (hd.eq_aevalRoot hy (φ := ψ) rfl).symm
  have h := (a.division.2.2.2 x ht).unique (hs _)
  rw [he] at h
  apply e.j.injective
  exact (a.extendsGal _ (Subring.inclusion (division_le A) x) rfl).trans
    ((a.restrict x).symm.trans h)

private theorem lgc354_point (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (m : ℕ) (f : PowerSeries O)
    (hf : f = (((P₀).comp^[m] Polynomial.X : Polynomial O) : PowerSeries O))
    (P : (E ⊗[O] (PowerSeries O ⧸ Ideal.span {f})) →ₐ[E] AlgebraicClosure E) :
    σ (P (1 ⊗ₜ[O] Ideal.Quotient.mk _ PowerSeries.X)) =
      P (1 ⊗ₜ[O] Ideal.Quotient.mk _ (e.b.standard.action.act a.unit.val).toPowerSeries) := by
  let R := PowerSeries O ⧸ Ideal.span {f}
  let φ := P.toRingHom.comp ((Algebra.TensorProduct.includeRight
    (R := O) (A := E) (B := R)).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f})))
  refine lgc354_action e σ n a m φ ?_ ?_
  · intro d
    have h1 : (1 : E) ⊗ₜ[O] (algebraMap O R d) = algebraMap E (E ⊗[O] R) (d : E) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    exact (congrArg P h1).trans (P.commutes _)
  · rw [← hf]
    have h0 : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [RingHom.comp_apply, RingHom.comp_apply, h0, map_zero, map_zero]

end

section

open TauCeti TauCeti.ClassFieldTheory ValuativeRel IsLocalRing

local notation "OC" => normedFieldPlus A.C

-- Residue Frobenius determines the action on prime-to-p roots of unity.
open scoped NormedField in
private theorem lgc354_lift_root (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (x : AlgebraicClosure E) (f : ℕ) (hf : f ≠ 0) (hx : x ^ D.q ^ f = x) :
    σ x = x ^ D.q ^ n := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, zero_pow (pow_ne_zero _ (zero_lt_one.trans D.q_spec.1).ne')]
  let m := D.q ^ f - 1
  have hm : 1 < D.q ^ f := Nat.one_lt_pow hf D.q_spec.1
  have hpow : x ^ m = 1 := by
    apply mul_right_cancel₀ hx0
    rw [← pow_succ, Nat.sub_add_cancel hm.le, hx, one_mul]
  have hu : IsUnit (m : O) := by
    let : Fintype (ResidueField O) := Fintype.ofFinite _
    apply (residue_ne_zero_iff_isUnit _).mp
    dsimp only [m]
    rw [map_natCast, Nat.cast_sub hm.le, Nat.cast_pow, D.q_spec.2.1, Nat.card_eq_fintype_card,
      _root_.FiniteField.cast_card_eq_zero, zero_pow hf, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have : IsLocalRing OC := by
    have h : normedFieldPlus A.C = Valued.integer A.C :=
      SetLike.ext fun _ ↦ Valued.integer.mem_iff_norm_le_one.symm
    rw [h]
    infer_instance
  have hunit : IsUnit (m : OC) := by
    rw [← map_natCast (A.integers.comp D.loc.intMap)]
    exact hu.map _
  have hj : e.j x ^ m = 1 := by rw [← map_pow, hpow, map_one]
  have hnorm : ‖e.j x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.sub_pos_of_lt hm).ne').mp (by rw [← norm_pow, hj, norm_one])
  let y : OC := ⟨e.j x, hnorm.le⟩
  have hy : y ^ m = 1 := Subtype.ext hj
  have he : a.τ y = y ^ D.q ^ n := by
    apply eq_of_residue_eq_of_pow_eq_one hunit
    · rw [← map_pow, hy, map_one]
    · rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine le_maximalIdeal (RingHom.ker_ne_top A.red) ?_
    rw [RingHom.mem_ker, map_sub, a.residue, map_pow, sub_self]
  apply e.j.injective
  rw [a.extendsGal x y rfl, he, map_pow]
  rfl

private theorem lgc354_unramified (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n) :
    unramifiedCoordinate E (ab σ) = zHat.gen ^ n := by
  rw [← zpow_natCast]
  apply (unramifiedCoordinate_mk_eq_gen_zpow_iff σ (n : ℤ)).mpr
  rw [zpow_natCast]
  refine (restrictMaximalUnramifiedHom_eq_frobenius_pow_iff (σ := σ) (n := n)).mpr ?_
  rw [D.v.natCard_residueField_adicCompletion_eq_absNorm]
  exact lgc354_lift_root e σ n a

private theorem lgc354_unit_difference (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (π : Eˣ) (hπ : (π : E) = D.π) :
    ∃ x : Eˣ, Valued.v (x : E) = 1 ∧ ab σ = artinMap E
      (((Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit)⁻¹ * π ^ n) * x) := by
  let y := Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit
  have hv : normalizedValuation E y = 1 := (normalizedValuation_eq_one_iff y).mpr
    ((D.v.valuation_integers_adicCompletionIntegers («K» := F)).valuation_unit a.unit)
  have hp : IsUniformizer E π := by
    rw [D.v.isUniformizer_iff_valued_eq_exp_neg_one, hπ]
    exact D.v.valued_algebraMap_eq_exp_neg_one_of_irreducible D.prime
  have hy : unramifiedCoordinate E (artinMap E (y⁻¹ * π ^ n)) = zHat.gen ^ n := by
    rw [unramifiedCoordinate_artinMap, map_mul, map_inv, hv, inv_one, one_mul,
      map_pow, (isUniformizer_def π).mp hp, map_pow, zHat.ofInt_ofAdd, zpow_one]
  have h : (artinMap E (y⁻¹ * π ^ n))⁻¹ * ab σ ∈ (TauCeti.unitFiltration E 0).map (artinMap E) := by
    rw [map_artinMap_unitFiltration_zero, ← ker_unramifiedCoordinate]
    show unramifiedCoordinate E ((artinMap E (y⁻¹ * π ^ n))⁻¹ * ab σ) = 1
    rw [map_mul, map_inv, hy, lgc354_unramified e σ n a, inv_mul_cancel]
  obtain ⟨x, hx, hxe⟩ := h
  have hvx := (TauCeti.mem_unitFiltration_zero x).mp hx
  let v : O := ⟨(x : E), (D.v.mem_adicCompletionIntegers_iff_valuation_le_one (x : E)).mpr hvx.le⟩
  have hu : IsUnit v :=
    (D.v.valuation_integers_adicCompletionIntegers («K» := F)).isUnit_of_one' (x := v) hvx
  have hv' : Valued.v (v : E) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  refine ⟨x, hv', ?_⟩
  rw [map_mul, hxe, mul_inv_cancel_left]

private theorem artin_lifts_on_abelian {B : Type} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] (L : IntermediateField B (AlgebraicClosure B))
    [FiniteDimensional B L] [IsAbelianGalois B L] (rec : Bˣ → Gal(AlgebraicClosure B / B))
    (hlift : ∀ y, ab (rec y) = artinMap B y) :
    (∀ (a b : Bˣ), ∀ z ∈ L, rec (a * b) z = rec a (rec b z)) ∧
    ∀ (y : L) (hy : Algebra.norm B y ≠ 0), ∀ z ∈ L, rec (Units.mk0 _ hy) z = z := by
  let ι : L →ₐ[B] SeparableClosure B := IntermediateField.inclusion (le_separableClosure B _ L)
  let ρ : Field.absoluteGaloisGroup B →* Gal(L/B) := ι.restrictNormalHom.comp
    (absoluteGaloisGroupRestrictEquiv B).toMulEquiv.toMonoidHom
  have hρ (σ : Gal(AlgebraicClosure B / B)) (z : L) :
      ((ρ σ z : L) : AlgebraicClosure B) = σ (z : AlgebraicClosure B) := by
    calc
      _ = ((absoluteGaloisGroupRestrictEquiv B σ (ι z) : SeparableClosure B) : AlgebraicClosure B) :=
        congrArg Subtype.val (ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv B σ) z)
      _ = _ := coe_absoluteGaloisGroupRestrictEquiv_apply B σ (ι z)
  constructor
  · intro a b z hz
    have hab : ab (rec a * rec b) = artinMap B (a * b) := by
      have hmul : ab (rec a * rec b) = ab (rec a) * ab (rec b) :=
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup B)).topologicalClosure).map_mul _ _
      rw [hmul, hlift, hlift, map_mul]
    have hres : ρ (rec (a * b)) = ρ (rec a * rec b) := by
      have h₁ := artinMap_restrict B L ι (a * b) (rec (a * b)) (hlift (a * b))
      have h₂ := artinMap_restrict B L ι (a * b) (rec a * rec b) hab
      exact Group.Abelianization.of_injective (Additive.ofMul.injective (h₁.symm.trans h₂))
    let zL : L := ⟨z, hz⟩
    calc
      rec (a * b) z = (ρ (rec (a * b)) zL : AlgebraicClosure B) := (hρ _ zL).symm
      _ = rec a (rec b z) := by rw [hres]; exact hρ _ zL
  · intro y hy z hz
    let a := Units.mk0 (Algebra.norm B y) hy
    have ha : a ∈ normGroup B L := by
      refine mem_normGroup_iff_exists_normUnits.mpr ⟨Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy), ?_⟩
      apply Units.ext
      exact Algebra.coe_normUnits (S := L) B (Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy))
    have hres : ρ (rec a) = 1 :=
      (restrictNormalHom_eq_one_iff_mem_normGroup_of_mk_eq_artinMap B L ι a _ (hlift a)).mpr ha
    let zL : L := ⟨z, hz⟩
    exact (hρ (rec a) zL).symm.trans (by rw [hres]; rfl)

-- Choose a system of lifts that takes a specified value at one element.
private theorem lgc354_lifts (x : Eˣ) (σ : GE) (hσ : ab σ = artinMap E x) :
    ∃ r : Eˣ → GE, IsLocalArtinMap D.v r ∧ r x = σ := by
  classical
  choose r hr using fun y : Eˣ ↦ QuotientGroup.mk_surjective (artinMap E y)
  let R := Function.update r x σ
  have hx : R x = σ := Function.update_self _ _ _
  have hlift (y : Eˣ) : ab (R y) = artinMap E y := by
    by_cases he : y = x
    · subst y
      rw [hx, hσ]
    · have hy : R y = r y := Function.update_of_ne he σ r
      rw [hy]
      exact hr y
  refine ⟨R, ⟨fun y hy ↦ residueFrobeniusPower_of_uniformizer_artin D.v y hy _ (hlift y), ?_⟩, hx⟩
  intro L hfin hab
  exact artin_lifts_on_abelian L R hlift

-- A unit in the level-m kernel is one modulo the m-th power of the maximal ideal.
private theorem lgc354_congruence (π x : Eˣ) (hπ : (π : E) = D.π)
    (hx : Valued.v (x : E) = 1) (m : ℕ+)
    (h : ∃ (l : ℤ) (b : O), (x : E) = (π : E) ^ l * (b : E) ∧
      b - 1 ∈ maximalIdeal O ^ (m : ℕ)) :
    (⟨(x : E), hx.le⟩ : O) - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
  obtain ⟨l, b, hb, hm⟩ := h
  have hu : IsUnit b := by
    by_contra hnu
    have hmem : b ∈ maximalIdeal O := (mem_maximalIdeal b).mpr hnu
    have h1 := sub_mem hmem (Ideal.pow_le_self m.ne_zero hm)
    rw [sub_sub_cancel] at h1
    exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal _).ne_top h1
  have hv : Valued.v (b : E) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  have hπv : Valued.v (π : E) = WithZero.exp (-1 : ℤ) := by
    rw [hπ]
    exact D.v.valued_algebraMap_eq_exp_neg_one_of_irreducible D.prime
  have hl : l = 0 := by
    have hval := hx
    rw [hb, map_mul, hv, mul_one, map_zpow₀, hπv, ← WithZero.exp_zsmul,
      WithZero.exp_eq_one, zsmul_eq_mul, Int.cast_id, mul_neg_one,
      neg_eq_zero] at hval
    exact hval
  rw [hl, zpow_zero, one_mul] at hb
  rw [show (⟨(x : E), hx.le⟩ : O) = b from Subtype.ext hb]
  exact hm

private theorem lgc354_fixed (r : Eˣ → GE) (hr : IsLocalArtinMap D.v r)
    (y π x : Eˣ) (n : ℕ) (σ : GE) (hσ : r (y * π ^ n * x) = σ)
    {ι : Type} (z : ι → AlgebraicClosure E)
    (hfin : FiniteDimensional E (IntermediateField.adjoin E (Set.range z)))
    (hab : IsAbelianGalois E (IntermediateField.adjoin E (Set.range z)))
    (hπ : ∀ t ∈ IntermediateField.adjoin E (Set.range z), r (π ^ n) t = t)
    (hy : ∀ i, r y (z i) = σ (z i)) :
    ∀ t ∈ IntermediateField.adjoin E (Set.range z), r x t = t := by
  have hmul := (hr.2 _ hfin hab).1
  have hle : IntermediateField.adjoin E (Set.range z) ≤
      IntermediateField.fixedField (Subgroup.zpowers (r x)) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_zpowers_iffTC]
    have hz := IntermediateField.subset_adjoin E (Set.range z) (Set.mem_range_self i)
    apply (r (y * π ^ n)).injective
    rw [← hmul _ _ _ hz, hσ, hmul _ _ _ hz, hπ _ hz, hy]
  exact fun t ht ↦ (IntermediateField.mem_fixedField_zpowers_iffTC _ _).mp (hle ht)

private theorem lgc354_level (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (d : RelativeLubinTateDatum D.v D.v) (hπ : (d.xi : E) = D.π)
    (ha : ∀ r, (d.action.act r).toPowerSeries = (e.b.standard.action.act r).toPowerSeries)
    (m : ℕ+) (hi : d.iterate m =
      (((LubinTate.uniformizerPolynomial D.π D.q).comp^[m] Polynomial.X : Polynomial O) : PowerSeries O))
    (x : Eˣ) (hx : Valued.v (x : E) = 1) (r : Eˣ → GE) (hr : IsLocalArtinMap D.v r)
    (hσ : r ((Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit)⁻¹ *
      d.xi ^ n * x) = σ) :
    (⟨(x : E), hx.le⟩ : O) - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
  let I := Ideal.span {d.iterate m}
  let z : ((E ⊗[O] (PowerSeries O ⧸ I)) →ₐ[E] AlgebraicClosure E) → AlgebraicClosure E :=
    fun P ↦ P (1 ⊗ₜ[O] Ideal.Quotient.mk I PowerSeries.X)
  obtain ⟨hfin, hab, _, hker, hact⟩ :=
    relativeLubinTate_reciprocity d m (AlgebraicClosure E) r hr
  apply lgc354_congruence d.xi x hπ hx m
  apply (hker x).mp
  refine lgc354_fixed r hr _ _ _ _ σ hσ z hfin hab ?_ ?_
  · apply (hker (d.xi ^ n)).mpr
    refine ⟨(n : ℤ), 1, ?_, ?_⟩
    · rw [zpow_natCast, OneMemClass.coe_one, mul_one, Units.val_pow_eq_pow_val]
    · rw [sub_self]
      exact zero_mem _
  · intro P
    let y := Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom
    have he : a.unit.val * (a.unit⁻¹ : Oˣ).val - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
      rw [Units.mul_inv, sub_self]
      exact zero_mem _
    rw [← map_inv]
    have h := hact a.unit⁻¹ a.unit.val he P ((r (y a.unit⁻¹)).toAlgHom.comp P) (fun _ ↦ rfl)
    rw [ha] at h
    exact h.trans (lgc354_point e σ n a m _ hi P).symm

-- The unramified coordinate leaves a unit x to determine. Its Artin image
-- fixes every division field, so x is 1 modulo every power of the maximal ideal.
private theorem lgc354_artin (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n) :
    ∃ π : Eˣ, (π : E) = D.π ∧ ab σ = artinMap E
      ((Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit)⁻¹ * π ^ n) := by
  obtain ⟨d, hπ, ha, hi⟩ := lgc354_standard_datum e.b.standard
  obtain ⟨x, hx, hσ⟩ := lgc354_unit_difference e σ n a d.xi hπ
  obtain ⟨r, hr, he⟩ := lgc354_lifts _ _ hσ
  have h : (⟨(x : E), hx.le⟩ : O) - 1 ∈ (⨅ i : ℕ, maximalIdeal O ^ i) := by
    apply Ideal.mem_iInf.mpr
    intro i
    exact Ideal.pow_le_pow_right (Nat.le_succ i)
      (lgc354_level e σ n a d hπ ha ⟨i + 1, Nat.succ_pos i⟩ (hi _) x hx r hr he)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot, sub_eq_zero] at h
  have h1 : x = 1 := Units.ext (congrArg Subtype.val h)
  rw [h1, mul_one] at hσ
  exact ⟨d.xi, hπ, hσ⟩

end

section

open ProfiniteGrp.ProfiniteCompletion

private theorem lgc354_coefficient (s : Gk) :
    theta p (e.overV.symm (1, s)) = xiPowers c D ((degree D s)⁻¹) := by
  let Z := GrpCat.of (Multiplicative ℤ)
  let j : ℤ → Gk := fun n ↦ (degree D).symm (intZ (Multiplicative.ofAdd n))
  have hd : DenseRange (intZ ∘ (Multiplicative.ofAdd : ℤ → Multiplicative ℤ)) := by
    rw [DenseRange, Multiplicative.ofAdd.surjective.range_comp]
    exact ProfiniteGrp.ProfiniteCompletion.denseRange Z
  have hj : DenseRange j := (degree D).symm.surjective.denseRange.comp hd
    (degree D).symm.continuous
  let lhs : Gk → Ehat := fun s ↦ theta p (e.overV.symm (1, s))
  let rhs : Gk → Ehat := fun s ↦ xiPowers c D ((degree D s)⁻¹)
  have hl : Continuous lhs := (theta p).continuous.comp
    (e.overV.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hr : Continuous rhs := (xiPowers c D).continuous.comp (degree D).continuous.inv
  refine congrFun (hj.equalizer hl hr (funext fun n ↦ ?_)) s
  have hn : (intZ (Multiplicative.ofAdd n)) = intZ (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
    have he : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using ofAdd_zsmul n (1 : ℤ)
    exact (congrArg intZ he).trans (map_zpow (ProfiniteGrp.ProfiniteCompletion.eta Z).hom _ _)
  have hF : (degree D).symm (intZ (Multiplicative.ofAdd (1 : ℤ))) = frobeniusAt D :=
    (degree D).symm_apply_eq.mpr (degree_frobenius D).symm
  have hpow : j n = frobeniusAt D ^ n := by
    dsimp only [j]
    rw [hn, map_zpow, hF]
  have hpair : ((1 : GE), frobeniusAt D ^ n) = ((1 : GE), frobeniusAt D) ^ n := by
    exact Prod.ext (one_zpow n).symm rfl
  have hξ : xiPowers c D (intZ (Multiplicative.ofAdd (1 : ℤ))) = ScalarGlobalCFT.eta Eˣ (localXi c D) :=
    (xiPowers_apply c D 1).trans (congrArg (ScalarGlobalCFT.eta Eˣ) (zpow_one _))
  dsimp only [Function.comp_apply, lhs, rhs]
  rw [hpow, hpair, map_zpow, map_zpow, scalar_frobenius e, map_zpow, degree_frobenius]
  simp only [map_inv, map_zpow, hξ, inv_zpow]

private theorem lgc354_character_from_dense (σ : GE) (s : Gk)
    (hgeom : ∀ (σ : GE) (n : ℕ), Nonempty (DivisionAction e.b e.j σ n) →
      thetaC p (e.overC.symm σ) = (localReciprocity F D.v).symm (ab σ)) :
    theta p (e.overV.symm (σ, s)) = (localReciprocity F D.v).symm (ab σ) *
      xiPowers c D ((degree D s)⁻¹) := by
  let S : Set GE := {σ | ∃ n : ℕ, Nonempty (DivisionAction e.b e.j σ n)}
  have hd : DenseRange ((↑) : S → GE) := by
    rw [DenseRange, Subtype.range_coe]
    exact e.dense
  have hab : Continuous (fun σ : GE ↦ ab σ) := QuotientGroup.continuous_mk
  have hgeometric : thetaC p (e.overC.symm σ) = (localReciprocity F D.v).symm (ab σ) := by
    refine congrFun (hd.equalizer ((thetaC p).continuous.comp e.overC.symm.continuous)
      ((localReciprocity F D.v).symm.continuous.comp hab) (funext fun τ ↦ ?_)) σ
    obtain ⟨n, hn⟩ := τ.property
    exact hgeom τ n hn
  have hgen : e.overV (p.fromη (p.fromC (e.overC.symm σ))) = (σ, 1) := by
    rw [e.toCoordinates.toIntegral, e.toCoordinates.toGeneric, e.overC.apply_symm_apply]
    simp only [map_one]
  have hf : theta p (e.overV.symm (σ, 1)) = thetaC p (e.overC.symm σ) :=
    congrArg (theta p) (e.overV.symm_apply_eq.mpr hgen.symm)
  have hprod : ((σ, s) : GE × Gk) = (σ, 1) * (1, s) :=
    Prod.ext (mul_one σ).symm (one_mul s).symm
  rw [hprod, map_mul, map_mul, hf, hgeometric, lgc354_coefficient]

end

/-- Paper: Complete Proposition IV.1.7.2.1 (iv:character), (IV.1.7.2.2)
(iv:explicit), p. 395. Character in division-tower coordinates. Inversion
in the multiplicative model of ℤ̂ is negation of the degree. -/
theorem scalar_character (σ : GE) (s : Gk) :
    theta p (e.overV.symm (σ, s)) = (localReciprocity F D.v).symm (ab σ) *
      xiPowers c D ((degree D s)⁻¹) := by
  apply lgc354_character_from_dense e σ s
  rintro τ n ⟨a⟩
  obtain ⟨π, hπ, hτ⟩ := lgc354_artin e τ n a
  rw [scalar_division e τ n a π hπ, hτ, ← localReciprocity_apply F D.v,
    ContinuousMulEquiv.symm_apply_apply]

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. Arithmetic generic
restriction replaces s by the residue of the coefficient automorphism. -/
theorem scalar_arithmetic (σ : GE) (τ : GK) :
    theta p (p.fromη (e.overK.symm (σ, τ))) = (localReciprocity F D.v).symm (ab σ) *
      xiPowers c D ((degree D (res A τ))⁻¹) := by
  have h := e.toCoordinates.toIntegral (e.overK.symm (σ, τ))
  rw [e.overK.apply_symm_apply] at h
  have he := e.overV.symm_apply_eq.mpr h.symm
  exact he ▸ scalar_character e σ (res A τ)

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. The geometric generic
fibre keeps only the Artin factor. -/
theorem scalar_geometric_generic (σ : GE) :
    thetaC p (e.overC.symm σ) = (localReciprocity F D.v).symm (ab σ) := by
  have h := e.toCoordinates.toGeneric (e.overC.symm σ)
  rw [e.overC.apply_symm_apply] at h
  have he := e.overK.symm_apply_eq.mpr h.symm
  simpa only [thetaC, ContinuousMonoidHom.coe_comp, Function.comp_apply, ← he,
    map_one, inv_one, mul_one] using scalar_arithmetic e σ 1

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. On the geometric closed
fibre the same formula holds, along the actual closed immersion. -/
theorem scalar_geometric_closed (σ : GE) :
    theta p (p.fromS (p.fromBar (e.toCoordinates.overBar.symm σ))) =
      (localReciprocity F D.v).symm (ab σ) := by
  let γ := e.toCoordinates.overBar.symm σ
  have h := e.toCoordinates.horizontal γ
  have hspecial : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  have he : e.overV (p.fromS (p.fromBar γ)) = (σ, 1) := by
    rw [← hspecial]
    simpa only [Coordinates.overSpecial, ContinuousMulEquiv.trans_apply,
      γ, ContinuousMulEquiv.apply_symm_apply] using h
  rw [← e.overV.symm_apply_eq.mpr he.symm]
  simpa only [map_one, inv_one, mul_one] using scalar_character e σ 1

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. Sign of (IV.1.7.1.5). -/
theorem thetaAb_eq : thetaAb e.toCoordinates = (localReciprocity F D.v).symm := by
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective z
  have h := thetaAb_apply e.toCoordinates (e.overC.symm σ)
  have hcancel : e.toCoordinates.overC (e.overC.symm σ) = σ := e.overC.apply_symm_apply σ
  rw [hcancel] at h
  exact h.trans (scalar_geometric_generic e σ)

section Global

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. The reverse map is
the scalar projection followed by λ_v and completed local reciprocity. -/
theorem reverseMap_artin (γ : Aut (globalFiber M Ω)) :
    reverseMap Ω e γ = localReciprocity F D.v (lambdaV F D.v (globalCoordinates M Ω γ).2) := by
  rw [reverseMap_apply, thetaAb_eq e, ContinuousMulEquiv.symm_symm]

/-- Paper: Complete IV.1.7.2 and IV.1.9.3, pp. 395, 403. Identification
with the coordinate comparison used for the product of local completions. -/
theorem reverseMap_eq_coordinateComparison :
    reverseMap Ω e = coordinateComparison M Ω D.v := by
  apply ContinuousMonoidHom.ext
  intro γ
  apply (localReciprocity F D.v).symm.injective
  rw [reverseMap_artin e, ContinuousMulEquiv.symm_apply_apply]
  exact (coordinateComparison_apply M Ω D.v γ).symm

end Global

section

open TauCeti TauCeti.ClassFieldTheory ValuativeRel

private theorem sw341_05_norm_artin {B L : Type} [Field B] [CharZero B] [Field L]
    [ValuativeRel B] [ValuativeRel L] [TopologicalSpace B] [TopologicalSpace L]
    [IsNonarchimedeanLocalField B] [IsNonarchimedeanLocalField L]
    (f : B →+* L)
    (hfin : letI := f.toAlgebra; FiniteDimensional B L)
    (hval : letI := f.toAlgebra; ValuativeExtension B L) (x : Lˣ)
    (τ : Field.absoluteGaloisGroup L) (hτ : ab τ = artinMap L x) :
    letI := f.toAlgebra
    ab (Field.absoluteGaloisGroup.map f τ) = artinMap B (Algebra.normUnits B x) := by
  let := f.toAlgebra
  let := hfin
  let := hval
  let σ := Field.absoluteGaloisGroup.map f τ
  have hσ : ab σ = artinMap B (Algebra.normUnits B x) := by
    let j : AlgebraicClosure B →ₐ[B] AlgebraicClosure L := IsAlgClosed.lift
    let : Algebra (AlgebraicClosure B) (AlgebraicClosure L) := j.toAlgebra
    have : IsScalarTower B (AlgebraicClosure B) (AlgebraicClosure L) :=
      IsScalarTower.of_algebraMap_eq (fun y ↦ (j.commutes y).symm)
    let J := AlgEquiv.ofBijective j (algebraMap_algebraicClosure_bijective B L)
    let i := J.symm.toAlgHom.comp (IsScalarTower.toAlgHom B L (AlgebraicClosure L))
    let ι : L →ₐ[B] SeparableClosure B := i.codRestrict
      (separableClosure B (AlgebraicClosure B)).toSubalgebra (fun y ↦ mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable B (i y)))
    obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj B L ι J.symm.toRingEquiv (fun _ ↦ rfl)
    have hcomm (y : AlgebraicClosure L) : J.symm (τ.toRingEquiv y) = σ.toRingEquiv (J.symm y) := by
      apply J.injective
      rw [J.apply_symm_apply]
      exact ((absoluteGaloisGroup_mapOfAlgebra_commutes B L τ (J.symm y)).trans
        (congrArg τ.toRingEquiv (J.apply_symm_apply y))).symm
    have eq := artinMap_norm L ι x τ hτ
    rw [hγ τ σ hcomm, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_cancel_comm] at eq
    exact eq
  exact hσ

private theorem localIntegral_iff_bound (A : ClosureData D) (x : AlgebraicClosure K) :
    IsLocalIntegral D.w.w x ↔ ‖A.emb x‖ ≤ 1 := by
  let L := AlgebraicClosure K
  let vL : Valuation L NNReal := NormedField.valuation.comap A.emb
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  have hle (y : L) : vL y ≤ 1 ↔ ‖A.emb y‖ ≤ 1 := by
    simp only [vL, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
  have heq : (vL.comap (algebraMap K L)).IsEquiv (valuation K) := by
    refine Valuation.isEquiv_of_val_le_one fun y ↦ ?_
    rw [Valuation.comap_apply, hle, show A.emb (algebraMap K L y) = A.inc y from
      RingHom.congr_fun A.extendsK y, A.bounded]
    exact (ValuativeRel.isEquiv Valued.v (valuation K)).le_one_iff_le_one
  let : ValuativeExtension K L := ⟨fun {a b} ↦ by
    rw [vL.vle_iff_le, (valuation K).vle_iff_le]
    exact heq a b⟩
  have h := (D.w.w.valuation_integers_adicCompletionIntegers («K» := H)).isIntegral_iff_valuation_le_one x
  exact h.trans (((ValuativeRel.isEquiv_ofValuation vL).le_one_iff_le_one).symm.trans (hle x))

-- Choose a Teichmüller lift in the finite field generated by an algebraic lift.
private theorem sw341_05_residue_root_lift (A : ClosureData D) (a : AlgebraicClosure k) :
    ∃ (y : AlgebraicClosure K) (Y : normedFieldPlus A.C) (f : ℕ),
      A.emb y = Y ∧ A.red Y = a ∧ f ≠ 0 ∧ y ^ (Nat.card 𝓀[K] ^ f) = y := by
  obtain ⟨b, rfl⟩ := A.surj a
  obtain ⟨x, hx⟩ := A.dense.exists_dist_lt (b : A.C) zero_lt_one
  have hdist : ‖A.emb x - (b : A.C)‖ < 1 := by
    simpa only [dist_comm (b : A.C), dist_eq_norm] using hx
  have hnorm : ‖A.emb x‖ ≤ 1 := by
    calc
      ‖A.emb x‖ = ‖(A.emb x - (b : A.C)) + (b : A.C)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖A.emb x - (b : A.C)‖ ‖(b : A.C)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hdist.le b.property
  let L := IntermediateField.adjoin K {x}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let xL : L := ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hbnd (z : L) : valuation L z ≤ 1 ↔ ‖A.emb (z : AlgebraicClosure K)‖ ≤ 1 :=
    (isLocalIntegral_coe_iff D.w.w z).symm.trans (localIntegral_iff_bound A _)
  let j₀ : L →+* A.C := A.emb.comp L.val.toRingHom
  let j : 𝒪[L] →+* normedFieldPlus A.C :=
    (j₀.comp (valuation L).integer.subtype).codRestrict _ fun z ↦ (hbnd _).mp z.property
  let t : 𝒪[L] := ⟨xL, (hbnd xL).mpr hnorm⟩
  let ω := teichmullerLift L (IsLocalRing.residue 𝒪[L] t)
  have hω : IsLocalRing.residue 𝒪[L] (ω - t) = 0 := by
    rw [map_sub, residue_teichmullerLift, sub_self]
  have hred : A.red (j ω) = A.red (j t) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, A.kernel]
    have hval := (Valuation.integer.residue_eq_zero_iff_valuation_lt_one (valuation L)).mp hω
    have hh : ‖j₀ ((ω - t : 𝒪[L]) : L)‖ < 1 := by
      let w : L := (ω - t : 𝒪[L])
      by_cases he : w = 0
      · rw [show ((ω - t : 𝒪[L]) : L) = 0 from he, map_zero, norm_zero]
        exact zero_lt_one
      have hInv : ¬ valuation L w⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact not_le.mpr ((one_lt_inv₀ ((valuation L).pos_iff.mpr he)).mpr hval)
      have hn : ¬ ‖j₀ w⁻¹‖ ≤ 1 := fun h ↦ hInv ((hbnd _).mpr h)
      rw [map_inv₀, norm_inv, not_le] at hn
      exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero j₀).mpr he))).mp hn
    exact hh
  have he : A.red (j t) = A.red b := by
    rw [← sub_eq_zero, ← map_sub, A.kernel]
    exact hdist
  refine ⟨((ω : L) : AlgebraicClosure K), j ω, inertiaDegree K L, rfl, hred.trans he,
    (show 0 < inertiaDegree K L from inertiaDegree_pos).ne', ?_⟩
  rw [← natCard_residueField K L]
  exact congrArg (fun z : 𝒪[L] ↦ ((z : L) : AlgebraicClosure K)) (teichmullerLift_pow_natCard L _)

private theorem sw341_05_residue_power (A : ClosureData D) (τ : GK) (n : ℕ)
    (h : ∀ (y : AlgebraicClosure K) (f : ℕ), f ≠ 0 → y ^ (Nat.card 𝓀[K] ^ f) = y → τ y = y ^ n)
    (a : AlgebraicClosure k) : res A τ a = a ^ n := by
  obtain ⟨y, Y, f, hy, hY, hf, hpow⟩ := sw341_05_residue_root_lift A a
  obtain ⟨Z, hZ, ha⟩ := res_spec A τ y Y hy
  have hZY : Z = Y ^ n := Subtype.ext (by
    rw [← hZ, h y f hf hpow, map_pow, hy, Subring.coe_pow])
  rw [← hY, ← ha, hZY, map_pow]

private theorem sw341_05_residue_degree (A : ClosureData D) (x : Kˣ) (τ : GK)
    (hτ : ab τ = artinMap K x) :
    degree D (res A τ) = intZ (Multiplicative.ofAdd (adicOrd D.w.w x)) := by
  let m : ℤ := adicOrd D.w.w x
  let φ : GK := arithFrobLift K
  have hφ : IsArithFrobeniusLift K φ := isArithFrobeniusLift_arithFrobLift K
  have hm : (normalizedValuation K x).toAdd = m := by
    have h := congrArg WithZero.log (normalizedValuationWithZero_coe x)
    rw [D.w.w.normalizedValuationWithZero_adicCompletion, WithZero.log_inv,
      ← WithZero.toAdd_unzero_eq_log WithZero.coe_ne_zero, WithZero.unzero_coe] at h
    exact h.symm
  have ht : unramifiedZHatHom K τ = zHat.gen ^ m := by
    calc
      _ = unramifiedCoordinate K (ab τ) := (unramifiedCoordinate_mk («K» := K) τ).symm
      _ = _ := by
        rw [hτ, unramifiedCoordinate_artinMap, ← ofAdd_toAdd (normalizedValuation K x), hm,
          zHat.ofInt_ofAdd]
  let τ' : Field.absoluteGaloisGroup K := τ
  let φ' : Field.absoluteGaloisGroup K := φ
  have hi' : τ' * φ' ^ (-m) ∈ inertiaSubgroup K := by
    apply unramifiedZHatHom_eq_one_iff.mp
    calc
      _ = unramifiedZHatHom K τ' * unramifiedZHatHom K (φ' ^ (-m)) :=
        (unramifiedZHatHom K).map_mul τ' (φ' ^ (-m))
      _ = zHat.gen ^ m * (zHat.gen ^ (-m)) := by
        exact congrArg₂ (· * ·) ht
          (((unramifiedZHatHom K).map_zpow φ' (-m)).trans
            (congrArg (· ^ (-m)) (unramifiedZHatHom_apply_of_isArithFrobeniusLift hφ)))
      _ = 1 := by rw [zpow_neg, mul_inv_cancel]
  have hi : τ * φ ^ (-m) ∈ inertiaSubgroup K := hi'
  have hr : res A (τ * φ ^ (-m)) = 1 := by
    ext a
    rw [sw341_05_residue_power A _ 1
      (fun y f hf hy ↦ (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hi y f hf hy).trans
        (pow_one y).symm), pow_one, AlgEquiv.one_apply]
  have hF : res A φ = frobeniusAt D := by
    ext a
    rw [sw341_05_residue_power A φ (Nat.card 𝓀[K]) (isArithFrobeniusLift_iff.mp hφ),
      frobeniusAt_apply, D.w.w.natCard_residueField_adicCompletion_eq_absNorm,
      D.w.w.natCard_residueField_adicCompletionIntegers_eq_absNorm]
  have hmul : res A τ = frobeniusAt D ^ m := by
    rw [map_mul, map_zpow, hF, zpow_neg, mul_inv_eq_one] at hr
    exact hr
  have he : Multiplicative.ofAdd m = Multiplicative.ofAdd (1 : ℤ) ^ m := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using ofAdd_zsmul m (1 : ℤ)
  rw [hmul, map_zpow, degree_frobenius]
  exact ((map_zpow (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (Multiplicative ℤ))).hom
    (Multiplicative.ofAdd (1 : ℤ)) m).symm).trans (congrArg intZ he.symm)

end

section Diagonal

variable [Algebra (D.v.adicCompletion F) (D.w.w.adicCompletion H)]

/-- Paper: Complete IV.1.7.2, p. 396. The diagonal uses the inclusion
of absolute Galois groups and the coefficient action of the very same τ. -/
@[expose] def diagonal (e : Pinned p) (τ : GK) : Aut p.η :=
  e.overK.symm (Field.absoluteGaloisGroup.map (algebraMap E K) τ, τ)

open TauCeti TauCeti.ClassFieldTheory in
/-- Paper: Complete IV.1.7.2, p. 396. For every lift of rec_K(x) the
diagonal character is the image of the unit N(x)/ξ_v^m, m = ord_w(x). -/
theorem diagonal_character (h : IsCompatibleCompletion D.v D.w.w D.loc)
    (x : Kˣ) (τ : GK) (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x)) :
    ∃ u : Oˣ, ((u : O) : E) = Algebra.norm E (x : K) / (localXi c D : E) ^ adicOrd D.w.w x ∧
      theta p (p.fromη (diagonal e τ)) =
        eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u) := by
  have hθ := scalar_arithmetic e (Field.absoluteGaloisGroup.map (algebraMap E K) τ) τ
  rw [localReciprocity_apply] at hτ
  have hd := sw341_05_residue_degree A x τ hτ
  let : FiniteDimensional E K := (localDegree_spec D h).1
  let : ValuativeExtension E K :=
    ValuativeExtension.of_continuous_algebraMap (compatible_completion_continuous D h)
  have hfin : letI := (algebraMap E K).toAlgebra; FiniteDimensional E K := by
    rw [toAlgebra_algebraMap]
    infer_instance
  have hvalExt : letI := (algebraMap E K).toAlgebra; ValuativeExtension E K := by
    rw [toAlgebra_algebraMap]
    infer_instance
  have hn := sw341_05_norm_artin (algebraMap E K) hfin hvalExt x τ hτ
  rw [toAlgebra_algebraMap] at hn
  let m := adicOrd D.w.w (x : K)
  let a := Algebra.normUnits E x
  let t := a * localXi c D ^ (-m)
  have hval_n : adicOrd D.v (a : E) = localDegree D.v * m := by
    rw [Algebra.coe_normUnits, adicOrd_norm D.loc h _ x.ne_zero]
  have hval_ξ : adicOrd D.v (localXi c D : E) = localDegree D.v :=
    adicOrd_normParameter c _ (xiInteger_spec c D)
  have hval : Valued.v (t : E) = 1 := by
    have hnz := Valued.v.ne_zero_iff.mpr a.ne_zero
    have hξnz := Valued.v.ne_zero_iff.mpr (localXi c D).ne_zero
    have hN : Valued.v (a : E) = WithZero.exp (-(localDegree D.v * m : ℤ)) := by
      rw [← hval_n, adicOrd, neg_neg, WithZero.exp_log hnz]
    have hξ : Valued.v (localXi c D : E) = WithZero.exp (-(localDegree D.v : ℤ)) := by
      rw [← hval_ξ, adicOrd, neg_neg, WithZero.exp_log hξnz]
    dsimp only [t]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hN, hξ,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [zsmul_eq_mul, Int.cast_id, neg_mul_neg, mul_comm m, neg_add_cancel, WithZero.exp_zero]
  let z : O := ⟨t, hval.le⟩
  have hz : IsUnit z := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hval
  let u := hz.unit
  have hu : Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u = t :=
    Units.ext (congrArg Subtype.val hz.unit_spec)
  refine ⟨u, ?_, ?_⟩
  · rw [show ((u : O) : E) = (t : E) from congrArg Units.val hu]
    dsimp only [t]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Algebra.coe_normUnits, zpow_neg, div_eq_mul_inv]
  · have hpow : xiPowers c D ((degree D (res A τ))⁻¹) = eta Eˣ (localXi c D ^ (-m)) := by
      have he : (intZ (Multiplicative.ofAdd m))⁻¹ = intZ (Multiplicative.ofAdd (-m)) :=
        (map_inv (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (Multiplicative ℤ))).hom _).symm
      rw [hd, he]
      exact xiPowers_apply c D (-m)
    rw [diagonal, hθ, hn, ← localReciprocity_apply F D.v, ContinuousMulEquiv.symm_apply_apply,
      hpow, ← map_mul, hu]

section

open TauCeti TauCeti.ClassFieldTheory

private theorem localArtinMap_of_lifts (rec : Kˣ → GK)
    (hlift : ∀ y, ab (rec y) = artinMap K y) : IsLocalArtinMap D.w.w rec := by
  refine ⟨fun y hy ↦ residueFrobeniusPower_of_uniformizer_artin D.w.w y hy (rec y) (hlift y), ?_⟩
  intro L hfinite habelian
  exact artin_lifts_on_abelian L rec hlift

end

/-- Paper: Complete IV.1.7.2, p. 396. The inverse of the sheet unit is
the scalar on division points in Proposition III.2.6.2.1, p. 274.
The congruence allows any global integral representative at each level. -/
theorem diagonal_signed_local_symbol (h : IsCompatibleCompletion D.v D.w.w D.loc)
    (x : Kˣ) (τ : GK) (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x))
    (u : Oˣ) (hu : theta p (p.fromη (diagonal e τ)) =
      eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u))
    (m : ℕ+) (a : 𝓞 F)
    (ha : algebraMap (𝓞 F) O a * u - 1 ∈ IsLocalRing.maximalIdeal O ^ (m : ℕ))
    (P Q : (K ⊗[V] (PowerSeries V ⧸ M.divisionIdeal D.loc m)) →ₐ[K] AlgebraicClosure K)
    (hPQ : ∀ t, Q t = τ (P t)) :
    IsScalarDivisionPoint M D.loc m (AlgebraicClosure K) a P Q := by
  classical
  obtain ⟨u', hval, hθ⟩ := diagonal_character e h x τ hτ
  have he : u' = u := by
    apply Units.map_injective (f := (D.v.adicCompletionIntegers F).subtype.toMonoidHom)
      Subtype.val_injective
    apply (TauCeti.ClassFieldTheory.injective_artinMap E)
    rw [← localReciprocity_apply F D.v, ← localReciprocity_apply F D.v, ← hθ, hu]
  subst u'
  choose r hr using fun y : Kˣ ↦
    QuotientGroup.mk_surjective (TauCeti.ClassFieldTheory.artinMap K y)
  let liftAt := Function.update r x τ
  have hx : liftAt x = τ := Function.update_self _ _ _
  have hrec : IsLocalArtinMap D.w.w liftAt := by
    apply localArtinMap_of_lifts
    intro y
    by_cases hy : y = x
    · subst y
      rw [hx, hτ, localReciprocity_apply]
    · have hne : liftAt y = r y := Function.update_of_ne hy τ r
      rw [hne]
      exact hr y
  have hξ : (localXi c D : E) = algebraMap F E (xiInteger c D : F) := rfl
  have hval' : ((u : O) : E) = Algebra.norm E (x : K) *
      algebraMap F E (xiInteger c D : F) ^ (-adicOrd D.w.w x) := by
    rw [hval, hξ, zpow_neg, div_eq_mul_inv]
  exact (localSymbol_galois M D.loc m (AlgebraicClosure K) h _ (xiInteger_spec c D)
    liftAt hrec x _ rfl u hval' a ha).1 P Q (fun t ↦ hx.symm ▸ hPQ t)

end Diagonal

section

open TauCeti ValuativeRel

private theorem artin_residue_frobenius (A : ClosureData D) [Fintype k]
    (x : Kˣ) (hx : adicOrd D.w.w x = 1) (τ : GK)
    (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x)) :
    res A τ = _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) := by
  rw [localReciprocity_apply] at hτ
  have hF := residueFrobeniusPower_of_uniformizer_artin D.w.w x hx τ hτ
  have hcard : D.w.w.asIdeal.absNorm = Nat.card k :=
    (D.w.w.natCard_residueField_adicCompletionIntegers_eq_absNorm («K» := H)).symm
  apply AlgEquiv.ext
  intro a
  obtain ⟨y, rfl⟩ := A.surj a
  obtain ⟨z, hz⟩ := A.dense.exists_dist_lt (y : A.C) zero_lt_one
  have hdist : ‖A.emb z - (y : A.C)‖ < 1 := by
    simpa only [dist_comm (y : A.C), dist_eq_norm] using hz
  have hnorm : ‖A.emb z‖ ≤ 1 := by
    calc
      ‖A.emb z‖ = ‖(A.emb z - (y : A.C)) + (y : A.C)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖A.emb z - (y : A.C)‖ ‖(y : A.C)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hdist.le y.property
  let Y : normedFieldPlus A.C := ⟨A.emb z, hnorm⟩
  have hY : A.red Y = A.red y := by
    rw [← sub_eq_zero, ← map_sub, A.kernel]
    exact hdist
  obtain ⟨Z, hZ, hred⟩ := res_spec A τ z Y rfl
  have hn := hF z ((localIntegral_iff_bound A z).mpr hnorm)
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, hcard] at hn
  let b := τ z - z ^ Nat.card k
  have hb : ‖A.emb b‖ < 1 := by
    apply lt_of_le_of_ne ((localIntegral_iff_bound A b).mp hn.1)
    intro he
    have hb0 : b ≠ 0 := by
      intro hzero
      rw [hzero, map_zero, norm_zero] at he
      exact zero_ne_one he
    apply hn.2 b⁻¹ (inv_mul_cancel₀ hb0)
    apply (localIntegral_iff_bound A b⁻¹).mpr
    rw [map_inv₀, norm_inv, he, inv_one]
  have he : A.red Z = A.red (Y ^ Nat.card k) := by
    rw [← sub_eq_zero, ← map_sub, A.kernel]
    simpa only [b, map_sub, map_pow, hZ, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow] using hb
  rw [_root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card,
    ← hY, ← hred, he, map_pow]

open Polynomial IntermediateField in
private theorem arithmetic_frobenius_generates [Fintype k] :
    (Subgroup.zpowers
      (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).topologicalClosure = ⊤ := by
  have hfix : fixedField (Subgroup.zpowers
      (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [mem_fixedField_zpowers_iffTC, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hx
    have hroot : ((Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).map
        (algebraMap k (AlgebraicClosure k))).IsRoot x := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
        eval_X, Nat.card_eq_fintype_card, hx, sub_self]
    have hsplit : (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).Splits := splits_X_pow_nat_card_sub_X
    exact IntermediateField.mem_bot.mpr
      (hsplit.mem_range_of_isRoot (X_pow_sub_X_ne_zero Finite.one_lt_card) hroot)
  rw [← fixingSubgroup_fixedField_eq_topologicalClosure, hfix, fixingSubgroup_bot]

private theorem xiPowers_on_frobenius_ne_one [Fintype k] :
    xiPowers c D (degree D (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) ≠
      1 := by
  let f := (xiPowers c D).comp (degree D).toContinuousMonoidHom
  intro h
  have hker : IsClosed (f.toMonoidHom.ker : Set Gk) := isClosed_singleton.preimage f.continuous
  have hle := (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k
    (AlgebraicClosure k))).topologicalClosure_minimal (Subgroup.zpowers_le.mpr h) hker
  rw [arithmetic_frobenius_generates] at hle
  let s := (degree D).symm (intZ (Multiplicative.ofAdd (1 : ℤ)))
  have hs : f s = 1 := hle (Subgroup.mem_top s)
  have hpow : xiPowers c D (intZ (Multiplicative.ofAdd (1 : ℤ))) = eta Eˣ (localXi c D) :=
    (xiPowers_apply c D 1).trans (congrArg (eta Eˣ) (zpow_one (localXi c D)))
  have hs' : xiPowers c D (intZ (Multiplicative.ofAdd (1 : ℤ))) = 1 :=
    (congrArg (xiPowers c D) ((degree D).apply_symm_apply _)).symm.trans hs
  have hξ : eta Eˣ (localXi c D) = 1 := hpow.symm.trans hs'
  have hunit : localXi c D = 1 := by
    apply ClassFieldTheory.injective_artinMap E
    simp only [← localReciprocity_apply F D.v, hξ, map_one]
  have hpos : 0 < localDegree D.v := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hval : adicOrd D.v (localXi c D : E) = localDegree D.v :=
    adicOrd_normParameter c _ (xiInteger_spec c D)
  rw [hunit, Units.val_one, adicOrd, map_one, WithZero.log_one, neg_zero] at hval
  omega

private theorem uniformizer_norm_ne_xi [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    ∃ x : Kˣ, adicOrd D.w.w (x : K) = 1 ∧ Algebra.norm E (x : K) ≠ (localXi c D : E) := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have hπval := D.w.w.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  have hπord : adicOrd D.w.w (π : K) = 1 := by
    rw [adicOrd, hπval, WithZero.log_exp, neg_neg]
  by_cases hn : Algebra.norm E (π : K) = (localXi c D : E)
  · let q := Nat.card k
    let a : V := (q : V) + 1
    have hred : IsLocalRing.residue V a = 1 := by
      simp only [a, q, map_add, map_natCast, map_one, Nat.card_eq_fintype_card,
        _root_.FiniteField.cast_card_eq_zero, zero_add]
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (hred ▸ one_ne_zero)
    let b := Units.map (D.w.w.adicCompletionIntegers H).subtype.toMonoidHom u
    have hb : (b : K) = (q : K) + 1 := by
      show (D.w.w.adicCompletionIntegers H).subtype (u : V) = _
      rw [hu, map_add, map_natCast, map_one]
    have hbval : Valued.v (b : K) = 1 :=
      (HeightOneSpectrum.adicCompletionIntegers.integers H D.w.w).valuation_unit u
    refine ⟨π * b, ?_, ?_⟩
    · rw [adicOrd, Units.val_mul, map_mul, hbval, mul_one, hπval, WithZero.log_exp, neg_neg]
    · rw [Units.val_mul, map_mul, hn, hb]
      have hdeg : 0 < Module.finrank E K := (localDegree_spec D h).2.2.symm ▸ (localDegree_spec D h).2.1
      have hnorm : Algebra.norm E ((q : K) + 1) ≠ 1 := by
        have hq : 0 < q := Nat.card_pos
        rw [← Nat.cast_succ, Algebra.norm_natCast]
        exact_mod_cast (Nat.one_lt_pow hdeg.ne' (by omega : 1 < q + 1)).ne'
      exact fun he ↦ hnorm (mul_left_cancel₀ (localXi c D).ne_zero (he.trans (mul_one _).symm))
  · exact ⟨π, hπord, hn⟩

end

/-- Simultaneous nontriviality of the norm, the degree correction and
the diagonal unit on a lift with nonzero valuation. -/
theorem diagonal_example (e : Pinned p) :
    ∃ ι : E →+* K, letI := ι.toAlgebra
      IsCompatibleCompletion D.v D.w.w D.loc ∧
      ∃ (x : Kˣ) (τ : GK) (u : Oˣ), adicOrd D.w.w x = 1 ∧
        ab τ = localReciprocity H D.w.w (eta Kˣ x) ∧ degree D (res A τ) ≠ 1 ∧
        xiPowers c D (degree D (res A τ)) ≠ 1 ∧
        ((u : O) : E) = Algebra.norm E (x : K) / (localXi c D : E) ∧
        theta p (p.fromη (diagonal e τ)) =
          eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u) ∧
        theta p (p.fromη (diagonal e τ)) ≠ 1 := by
  obtain ⟨ι, hι⟩ := exists_isCompatibleCompletion D.loc
  refine ⟨ι, ?_⟩
  let : Algebra E K := ι.toAlgebra
  refine ⟨hι, ?_⟩
  obtain ⟨x, hx, hnorm⟩ := uniformizer_norm_ne_xi (c := c) hι
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (localReciprocity H D.w.w (eta Kˣ x))
  let : Fintype k := Fintype.ofFinite k
  have hp : xiPowers c D (degree D (res A τ)) ≠ 1 := by
    rw [artin_residue_frobenius A x hx τ hτ]
    exact xiPowers_on_frobenius_ne_one
  have hd : degree D (res A τ) ≠ 1 := fun hd ↦ hp (hd ▸ map_one (xiPowers c D))
  obtain ⟨u, hu, hθ⟩ := diagonal_character e hι x τ hτ
  rw [hx, zpow_one] at hu
  refine ⟨x, τ, u, hx, hτ, hd, hp, hu, hθ, fun h ↦ ?_⟩
  have he : Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u = 1 := by
    apply TauCeti.ClassFieldTheory.injective_artinMap E
    simp only [← localReciprocity_apply F D.v, hθ.symm.trans h, map_one]
  have he' : ((u : O) : E) = 1 := congrArg (fun y : Eˣ ↦ (y : E)) he
  exact hnorm ((div_eq_iff (localXi c D).ne_zero).mp (hu.symm.trans he') |>.trans (one_mul _))

end Masullo.PartIV.Chapter1.LocalGlobalComparison
