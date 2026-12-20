module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Datum
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Action_Imports

/-! Complete, (III.2.6.1.3), p. 273. Calculate the action on division points by
changing the linear term of the relative Frobenius by a unit of prescribed norm.

Choose a unit u with norm b. Over the completed maximal unramified extension
a new parameter h intertwines relative Frobenius and the polynomial uπX + X^q.
Its twist by the residue degree equals h composed with [b]. A transformed
division point y = h(t) is algebraic and lies in the maximal abelian extension.
For nonzero y the primitive polynomial shows that bξ is a norm from L(y), so
rec(bξ) fixes y. Comparing the two evaluations of h gives rec(bξ)t = [b⁻¹]t. -/

noncomputable section
namespace Masullo.ADIII.DivisionAction

open NumberField IsDedekindDomain IsLocalRing TauCeti Multiplicative DivisionRoots RelativeParameter

section
variable {F : Type*} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}

local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

private theorem ord_eq_normalized (x : Kvˣ) :
    adicOrd v (x : Kv) = (normalizedValuation Kv x).toAdd := by
  rw [adicOrd, ← WithZero.log_inv, ← v.normalizedValuationWithZero_adicCompletion,
    normalizedValuationWithZero_coe]
  rfl

variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

/-- The integral congruence in the Artin normalization implies the valuation inequality
for Frobenius on a finite normal extension. -/
private theorem residue_frobenius {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra Kv L] [ValuativeExtension Kv L]
    [FiniteDimensional Kv L] [Algebra L Ω] [IsScalarTower Kv L Ω] [Normal Kv L]
    (σ : Gal(Ω/Kv)) (hσ : IsResidueFrobeniusPower v σ 1)
    (y : (ValuativeRel.valuation L).integer) :
    ValuativeRel.valuation L (σ.restrictNormal L (y : L) -
      (y : L) ^ v.asIdeal.absNorm) < 1 := by
  let := Algebra.compHom L (v.adicCompletionIntegers F).subtype
  have : IsScalarTower Ov Kv L := .of_algebraMap_eq fun _ ↦ rfl
  have hi (a : L) (ha : ValuativeRel.valuation L a ≤ 1) :
      IsLocalIntegral v (algebraMap L Ω a) := by
    have h := (v.valuation_integers_adicCompletionIntegers (K := F)
      |>.isIntegral_iff_valuation_le_one a).mpr ha
    rw [IsLocalIntegral, IsScalarTower.algebraMap_eq Kv L Ω, RingHom.comp_assoc]
    exact RingHom.IsIntegralElem.map h _
  have h := hσ _ (hi y y.property)
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one,
    ← σ.restrictNormal_commutes L, ← map_pow, ← map_sub] at h
  by_contra! hn
  have hn0 := (Valuation.ne_zero_iff _).mp (ne_of_gt (zero_lt_one.trans_le hn))
  exact h.2 _ (by rw [← map_mul, inv_mul_cancel₀ hn0, map_one])
    (hi _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hn))

/-- Compare an element with a uniformizer on a finite unramified field
contained in a finite abelian extension. -/
private theorem restriction {Lw : Type*} [Field Lw] [ValuativeRel Lw] [TopologicalSpace Lw]
    [IsNonarchimedeanLocalField Lw] [Algebra Kv Lw] [ValuativeExtension Kv Lw]
    [FiniteDimensional Kv Lw] [Algebra Lw Ω] [IsScalarTower Kv Lw Ω]
    [IsUnramified Kv Lw] [IsGalois Kv Lw]
    (T : IntermediateField Kv Ω) [FiniteDimensional Kv T] [IsAbelianGalois Kv T]
    (hT : ∀ z : Lw, algebraMap Lw Ω z ∈ T) {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec) (x : Kvˣ) :
    (rec x).restrictNormal Lw =
      frobeniusAlgEquiv (K := Kv) (L := Lw) ^ adicOrd v (x : Kv) := by
  let r : Kvˣ →* Gal(Lw/Kv) := MonoidHom.mk' (fun y ↦ (rec y).restrictNormal Lw) (by
    intro a b
    apply AlgEquiv.ext
    intro z
    apply (algebraMap Lw Ω).injective
    rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    exact (hr.2 T inferInstance inferInstance).1 a b _ (hT z))
  let φ := frobeniusAlgEquiv (K := Kv) (L := Lw)
  have hf (y : Kvˣ) (hy : adicOrd v (y : Kv) = 1) : r y = φ := by
    refine eq_frobeniusAlgEquiv_of_valuation_sub_pow_lt_one _ fun a ↦ ?_
    rw [v.natCard_residueField_adicCompletion_eq_absNorm]
    exact residue_frobenius _ (hr.1 y hy) a
  obtain ⟨π, hp⟩ := normalizedValuation_surjective (K := Kv) (ofAdd 1)
  have hπ := hf π (by rw [ord_eq_normalized, hp]; rfl)
  let n := adicOrd v (x : Kv)
  have h := hf (π ^ (1 - n) * x) (by
    rw [ord_eq_normalized, map_mul, map_zpow, hp, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul, mul_one, ← ord_eq_normalized, sub_add_cancel])
  rw [map_mul, map_zpow, hπ] at h
  change r x = φ ^ n
  apply mul_left_cancel (a := φ ^ (1 - n))
  rw [h, ← zpow_add, sub_add_cancel, zpow_one]

private theorem unramified_action [IsAlgClosed Ω] {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec) (x : Kvˣ) {n : ℕ} (hx : adicOrd v (x : Kv) = n)
    (z : maximalUnramifiedExtension Kv Ω) :
    rec x z = ((maximalUnramifiedFrobenius Kv Ω ^ n) z : Ω) ∧
      (z : Ω) ∈ maximalAbelianExtension Kv Ω := by
  obtain ⟨f, _, hzf⟩ := mem_maximalUnramifiedExtension_iff.mp z.property
  let A := unramifiedExtension Kv Ω f
  let := finiteIntermediateFieldValuativeRel Kv Ω A
  let := finiteIntermediateFieldTopology Kv Ω A
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv Ω A
  have := finiteIntermediateField_valuativeExtension Kv Ω A
  have : IsUnramified Kv A := isUnramified_unramifiedExtension
  have := IsUnramified.isGalois Kv A
  have : IsCyclic Gal(A/Kv) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, zpowers_frobeniusAlgEquiv⟩
  have : IsAbelianGalois Kv A := .of_isCyclic Kv A
  refine ⟨?_, A.le_maximalAbelianExtension hzf⟩
  have h := restriction A (fun a : A ↦ a.property) hr x
  rw [hx] at h
  have he := (rec x).restrictNormal_commutes A ⟨z, hzf⟩
  rw [h] at he
  rw [← zpow_natCast]
  exact he.symm.trans (coe_maximalUnramifiedFrobenius_zpow_apply_of_mem n hzf).symm

end

universe uF uH

section Reduction

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "K" => v.adicCompletion F
local notation "L" => w.adicCompletion H
local notation "O" => v.adicCompletionIntegers F
local notation "R" => w.adicCompletionIntegers H

variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω] [IsAlgClosure (w.adicCompletion H) Ω]

section Base

variable [FiniteDimensional (v.adicCompletion F) (w.adicCompletion H)] [ValuativeExtension (v.adicCompletion F) (w.adicCompletion H)]
  [IsUnramified (v.adicCompletion F) (w.adicCompletion H)] [IsGalois (v.adicCompletion F) (w.adicCompletion H)]

private theorem tau_power (D : RelativeLubinTateDatum v w) (n : ℕ) (a : R) :
    (frobeniusAlgEquiv («K» := K) («L» := L) ^ n) (a : L) = ((D.tau ^ n) a : L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frobenius_lift D, pow_succ']
    rfl

private theorem tau_period (D : RelativeLubinTateDatum v w) (a : R) :
    (D.tau ^ inertiaDegree K L) a = a := by
  apply Subtype.ext
  rw [← tau_power, ← orderOf_frobeniusAlgEquiv («K» := K) («L» := L),
    pow_orderOf_eq_one, AlgEquiv.one_apply]

private theorem unramified_embedding [IsAlgClosed Ω] :
    ∃ i : L →ₐ[K] maximalUnramifiedExtension K Ω, ∀ x, (i x : Ω) = algebraMap L Ω x := by
  let j := IsScalarTower.toAlgHom K L Ω
  have h (x : L) : j x ∈ maximalUnramifiedExtension K Ω := by
    apply unramifiedExtension_le_maximalUnramifiedExtension K Ω (inertiaDegree K L)
    apply map_unramifiedExtension_le (inertiaDegree K L) j
    refine ⟨x, ?_, rfl⟩
    rw [IsUnramified.unramifiedExtension_inertiaDegree_eq_top]
    exact IntermediateField.mem_top
  exact ⟨j.codRestrict _ h, fun x ↦ rfl⟩

private theorem norm_product (D : RelativeLubinTateDatum v w) (a : R) :
    (↑(∏ n ∈ Finset.range (inertiaDegree K L), (D.tau ^ n) a : R) : L) =
      algebraMap K L (Algebra.norm K (a : L)) := by
  classical
  let φ := frobeniusAlgEquiv («K» := K) («L» := L)
  have hp : Subgroup.zpowers φ = ⊤ := zpowers_frobeniusAlgEquiv
  let e := (finEquivZPowers (isOfFinOrder_of_finite φ)).trans
    ((MulEquiv.subgroupCongr hp).toEquiv.trans Subgroup.topEquiv.toEquiv)
  have ho : orderOf φ = inertiaDegree K L := orderOf_frobeniusAlgEquiv
  rw [SubmonoidClass.coe_finsetProd, ← ho, Finset.prod_range, Algebra.norm_eq_prod_automorphisms]
  exact Fintype.prod_equiv e _ _ fun n ↦ (tau_power D n a).symm

private theorem lift_unit (b : Oˣ) :
    ∃ u : Rˣ, Algebra.norm K ((u : R) : L) = (b : O) := by
  have hu : Units.map (algebraMap O K).toMonoidHom b ∈ TauCeti.unitFiltration K 0 :=
    v.mem_unitFiltration_zero_adicCompletion_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp b.isUnit)
  rw [← map_normUnits_unitFiltration K L 0] at hu
  obtain ⟨a, ha, he⟩ := hu
  have hv := w.mem_unitFiltration_zero_adicCompletion_iff.mp ha
  let r : R := ⟨a, hv.le⟩
  have h : IsUnit r := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hv
  refine ⟨h.unit, ?_⟩
  exact (TauCeti.Algebra.coe_normUnits K a).symm.trans (congrArg Units.val he)

private theorem ord_xi (D : RelativeLubinTateDatum v w) :
    adicOrd v (D.xi : K) = inertiaDegree K L := by
  let π : L := (PowerSeries.coeff 1 D.frobHom.toPowerSeries : R)
  have hn0 : Algebra.norm K π ≠ 0 := fun h ↦ D.xi.ne_zero (D.xi_norm.trans h)
  let u := Units.mk0 π (Algebra.norm_ne_zero_iff.mp hn0)
  have hu : D.xi = Algebra.normUnits K u :=
    Units.ext (D.xi_norm.trans (TauCeti.Algebra.coe_normUnits K u).symm)
  have hp : adicOrd w (u : L) = 1 := D.frob_ord
  rw [ord_eq_normalized, hu, toAdd_normalizedValuation_norm, ← ord_eq_normalized, hp, mul_one]

private theorem ord_unit (b : Oˣ) :
    adicOrd v (Units.map (algebraMap O K).toMonoidHom b : Kˣ) = 0 := by
  have hu : Units.map (algebraMap O K).toMonoidHom b ∈ TauCeti.unitFiltration K 0 :=
    v.mem_unitFiltration_zero_adicCompletion_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp b.isUnit)
  rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff] at hu
  rw [ord_eq_normalized, hu, toAdd_one]

variable {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (maximalIdeal S) S] [IsAlgClosed (ResidueField S)]

private theorem maximal_map (i : R →+* S) (hi : ∀ a, Irreducible a → Irreducible (i a))
    (a : R) (ha : a ∈ maximalIdeal R) : i a ∈ maximalIdeal S := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
  rw [(hi _ hp).maximalIdeal_eq, Ideal.mem_span_singleton]
  exact map_dvd i ha

open PowerSeries

private theorem residue_characteristic (D : RelativeLubinTateDatum v w) (i : R →+* S)
    (hi : ∀ a, Irreducible a → Irreducible (i a)) :
    ∃ p l : ℕ, p.Prime ∧ CharP (ResidueField S) p ∧ v.asIdeal.absNorm = p ^ l := by
  let := Fintype.ofFinite (ResidueField O)
  obtain ⟨p, hp, f, hpprime, hcard⟩ := FiniteField.card' (ResidueField O)
  have he : v.asIdeal.absNorm = Nat.card (ResidueField O) :=
    (Ideal.absNorm_eq_natCard _).trans
      (Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers («K» := F)).toEquiv)
  have hq : v.asIdeal.absNorm = p ^ (f : ℕ) := by
    rw [he, Nat.card_eq_fintype_card, hcard]
  have : Fact p.Prime := ⟨hpprime⟩
  have hv : (p : O) ∈ maximalIdeal O :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast, CharP.cast_eq_zero])
  have hv' := Ideal.mem_map_of_mem (algebraMap O R) hv
  rw [D.unramified, map_natCast] at hv'
  have hs := maximal_map i hi _ hv'
  rw [map_natCast, ← residue_eq_zero_iff, map_natCast] at hs
  exact ⟨p, f, hpprime, (CharP.charP_iff_prime_eq_zero hpprime).mpr hs, hq⟩

private theorem reduction_map (D : RelativeLubinTateDatum v w) (i : R →+* S)
    (hi : ∀ a, Irreducible a → Irreducible (i a)) :
    (D.frobHom.toPowerSeries.map i).map (residue S) = X ^ v.asIdeal.absNorm := by
  have h : (D.frobHom.toPowerSeries - X ^ v.asIdeal.absNorm).map (residue R) = 0 := by
    rw [map_sub, D.frob_reduction, map_pow, map_X, sub_self]
  have he : ((D.frobHom.toPowerSeries - X ^ v.asIdeal.absNorm).map i).map (residue S) = 0 := by
    ext n
    rw [coeff_map, coeff_map, map_zero, residue_eq_zero_iff]
    apply maximal_map i hi
    rw [← residue_eq_zero_iff, ← coeff_map, h, map_zero]
  rwa [map_sub, map_pow, map_X, map_sub, map_pow, map_X, sub_eq_zero] at he

private theorem fixed_uniformizer (D : RelativeLubinTateDatum v w) (i : R →+* S)
    (hi : ∀ a, Irreducible a → Irreducible (i a)) (σ : S ≃+* S)
    (hσ : ∀ a, σ (i a) = i (D.tau a)) : ∃ π : S, Irreducible π ∧ σ π = π := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨i (algebraMap O R π), hi _ ?_, by rw [hσ, D.tau_fix]⟩
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← D.unramified, hp.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton]

/-- Iterating the eigenvector equation through the residue degree multiplies
the eigenvector by the norm of the multiplier. -/
private theorem eigen_norm (D : RelativeLubinTateDatum v w) (i : R →+* S) (σ : S ≃+* S)
    (hσ : ∀ a, σ (i a) = i (D.tau a)) {b : Oˣ} {u : Rˣ}
    (hu : Algebra.norm K ((u : R) : L) = (b : O)) {c : S} (hc : σ c = i u * c) :
    (σ ^ inertiaDegree K L) c = c * coeff 1 ((D.action.act b).toPowerSeries.map i) := by
  have he (n : ℕ) : (σ ^ n) c =
      c * i (∏ j ∈ Finset.range n, (D.tau ^ j) (u : R)) := by
    induction n with
    | zero => rw [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; rfl
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      change (σ ^ n) (σ c) = _
      rw [hc, map_mul, pow_commutes i D.tau σ hσ, ih, map_mul, mul_comm, mul_assoc]
  have hn : (∏ j ∈ Finset.range (inertiaDegree K L), (D.tau ^ j) (u : R)) =
      algebraMap O R (b : O) := by
    apply Subtype.ext
    rw [norm_product D, hu, D.compat]
  rw [he, hn, coeff_map, D.action.coeff_one_act]

private theorem intertwine (D : RelativeLubinTateDatum v w) (i : R →+* S) (σ : S ≃+* S)
    (hσ : ∀ a, σ (i a) = i (D.tau a)) (a : O) :
    (D.frobHom.toPowerSeries.map i).subst ((D.action.act a).toPowerSeries.map i) =
      (((D.action.act a).toPowerSeries.map i).map σ.toRingHom).subst
        (D.frobHom.toPowerSeries.map i) := by
  have h := twist_map i D.tau σ hσ 1 (D.action.act a).toPowerSeries
  rw [pow_one, pow_one] at h
  rw [h]
  refine (PowerSeries.map_subst (h := i) (D.action.act a).hasSubst D.frobHom.toPowerSeries).symm.trans ?_
  rw [D.frob_intertwine]
  exact PowerSeries.map_subst D.frobHom.hasSubst _

private theorem parameter (D : RelativeLubinTateDatum v w) (i : R →+* S)
    (hi : ∀ a, Irreducible a → Irreducible (i a)) (σ : S ≃+* S)
    (hσ : ∀ a, σ (i a) = i (D.tau a))
    (hf : ∀ z, residue S (σ z) = residue S z ^ v.asIdeal.absNorm)
    {b : Oˣ} {u : Rˣ} (hu : Algebra.norm K ((u : R) : L) = (b : O)) :
    ∃ h : PowerSeries S, constantCoeff h = 0 ∧ IsUnit (coeff 1 h) ∧
      (h.map σ.toRingHom).subst (D.frobHom.toPowerSeries.map i) =
        C (i (coeff 1 D.frobHom.toPowerSeries * u)) * h + h ^ v.asIdeal.absNorm ∧
      h.map (σ ^ inertiaDegree K L).toRingHom = h.subst ((D.action.act b).toPowerSeries.map i) := by
  let n := inertiaDegree K L
  obtain ⟨π, hp, hπ⟩ := fixed_uniformizer D i hi σ hσ
  obtain ⟨p, l, hp', hchar, hq⟩ := residue_characteristic D i hi
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨c, hc, he⟩ := eigenvector σ v.one_lt_absNorm hf hp hπ (u.isUnit.map i)
  have hA : (D.frobHom.toPowerSeries.map i).map (σ ^ n).toRingHom =
      D.frobHom.toPowerSeries.map i := by
    rw [twist_map i D.tau σ hσ]
    ext k
    rw [coeff_map, coeff_map, coeff_map]
    exact congrArg i (tau_period D _)
  have ht (a : R) : (σ ^ n) (i a) = i a := by
    rw [pow_commutes i D.tau σ hσ, tau_period]
  let d := Units.map i.toMonoidHom u
  have hd : (d : S) = i u := rfl
  obtain ⟨h, h0, h1, hA', hs⟩ := comparison (hi _ (irreducible_linear D)) σ d c he
    v.one_lt_absNorm hq hf (by rw [constantCoeff_map, D.frobHom.zero_constantCoeff, map_zero])
    (coeff_map _ _ _) (reduction_map D i hi) n (by rw [hd, ← map_mul, ht]) hA
    (by rw [constantCoeff_map, (D.action.act b).zero_constantCoeff, map_zero])
    (eigen_norm D i σ hσ hu he) (intertwine D i σ hσ b)
  exact ⟨h, h0, h1.symm ▸ hc, by rw [map_mul, ← hd]; exact hA', hs⟩

/-- Norm transitivity and the norm clause of reciprocity fix the transformed point. -/
private theorem artin_norm (D : RelativeLubinTateDatum v w)
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec)
    (hL : ∀ x : L, algebraMap L Ω x ∈ maximalAbelianExtension K Ω)
    {b : Oˣ} {u : Rˣ} (hu : Algebra.norm K ((u : R) : L) = (b : O))
    {y : Ω} (hy : y ∈ maximalAbelianExtension K Ω)
    (hn : y ≠ 0 → ∃ (n : ℕ) (z : IntermediateField.adjoin L {y}),
      Algebra.norm L z =
        algebraMap R L ((D.tau ^ n) (coeff 1 D.frobHom.toPowerSeries * u))) :
    rec (Units.map (algebraMap O K).toMonoidHom b * D.xi) y = y := by
  by_cases h0 : y = 0
  · rw [h0, map_zero]
  obtain ⟨n, z, hz⟩ := hn h0
  let E := (IntermediateField.adjoin L {y}).restrictScalars K
  have : IsAbelianGalois K E := by
    rw [← le_maximalAbelianExtension_iff]
    intro a ha
    apply IntermediateField.adjoin_induction L (motive := fun x _ ↦ x ∈ maximalAbelianExtension K Ω)
      _ hL _ _ _ (show a ∈ IntermediateField.adjoin L {y} from ha)
    · rintro _ rfl
      exact hy
    · exact fun _ _ _ _ ↦ add_mem
    · exact fun _ _ ↦ inv_mem
    · exact fun _ _ _ _ ↦ mul_mem
  have : FiniteDimensional L E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral («R» := L) y)
  have := FiniteDimensional.trans K L E
  let x := Units.map (algebraMap O K).toMonoidHom b * D.xi
  have hx : Algebra.norm K (z : E) = (x : K) := by
    rw [← Algebra.norm_norm (S := L)]
    change Algebra.norm K (Algebra.norm L z) = (b : O) * (D.xi : K)
    rw [hz]
    change Algebra.norm K (((D.tau ^ n) _ : R) : L) = _
    rw [← tau_power D, Algebra.norm_eq_of_algEquiv]
    change Algebra.norm K (((coeff 1 D.frobHom.toPowerSeries : R) : L) * ((u : R) : L)) = _
    rw [map_mul, hu, D.xi_norm, mul_comm]
  have hnz : Algebra.norm K (z : E) ≠ 0 := hx ▸ x.ne_zero
  have he : Units.mk0 (Algebra.norm K (z : E)) hnz = x := Units.ext hx
  change rec x y = y
  rw [← he]
  exact (hr.2 E inferInstance inferInstance).2 z hnz y
    (IntermediateField.mem_adjoin_simple_self L y)

variable {B : Type*} [Field B] [Algebra S B]

/-- The transformed point, once known to be algebraic, is abelian. Indeed every
automorphism fixing the maximal abelian field fixes the old point as well as
all the coefficients in the completed unramified extension. -/
private theorem abelian_value [IsAlgClosure K Ω]
    (k : Ω →+* B) (e : PowerSeries S →ₐ[S] B)
    (he : IsIntegral S (e X)) {t : Ω} (ht : t ∈ maximalAbelianExtension K Ω)
    (hx : e X = k t) (h : PowerSeries S) {y : Ω} (hy : k y = e h)
    (hext : ∀ ρ ∈ (maximalAbelianExtension K Ω).fixingSubgroup, ∃ g : B →+* B,
      (∀ z, g (k z) = k (ρ z)) ∧ ∀ a : S, g (algebraMap S B a) = algebraMap S B a) :
    y ∈ maximalAbelianExtension K Ω := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (maximalAbelianExtension K Ω),
    IntermediateField.mem_fixedField_iff]
  intro ρ hρ
  obtain ⟨g, hg, hg'⟩ := hext ρ hρ
  have ht' := ((maximalAbelianExtension K Ω).mem_fixingSubgroup_iff ρ).mp hρ t ht
  apply k.injective
  rw [← hg, hy]
  exact fix_eval e he g hg' (by rw [hx, hg, ht']) h

private theorem inverse_action (D : RelativeLubinTateDatum v w) (i : R →+* S) (b : Oˣ) :
    ((D.action.act b).toPowerSeries.map i).subst ((D.action.act (↑b⁻¹)).toPowerSeries.map i)
      = X := by
  have h : ((D.action.act b).toPowerSeries.subst (D.action.act (↑b⁻¹)).toPowerSeries).map i =
      ((D.action.act b).toPowerSeries.map i).subst ((D.action.act (↑b⁻¹)).toPowerSeries.map i) :=
    PowerSeries.map_subst (D.action.act (↑b⁻¹)).hasSubst _
  rw [← h, ← D.action.act_mul_toPowerSeries, Units.mul_inv, D.action.act_one,
    FormalGroupHom.id_toPowerSeries]
  exact map_X i

/-- Calculate the symbol of bξ at one root by extending its evaluation to S.
The change of parameter turns bξ into a norm from the field of the new point. -/
private theorem changed_point (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    {W : Polynomial R} {U : PowerSeries R} (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec)
    (hL : ∀ x : L, algebraMap L Ω x ∈ maximalAbelianExtension K Ω)
    (i : R →+* S) (hi : ∀ a, Irreducible a → Irreducible (i a)) (σ : S ≃+* S)
    (hσ : ∀ a, σ (i a) = i (D.tau a))
    (hf : ∀ z, residue S (σ z) = residue S z ^ v.asIdeal.absNorm)
    (k : Ω →+* B) (hk : ∀ a, algebraMap S B (i a) = k (algebraMap R Ω a))
    (hext : ∀ ρ ∈ (maximalAbelianExtension K Ω).fixingSubgroup, ∃ g : B →+* B,
      (∀ z, g (k z) = k (ρ z)) ∧ ∀ a : S, g (algebraMap S B a) = algebraMap S B a)
    (b : Oˣ) (g : B →+* B)
    (hg : ∀ z, g (k z) = k (rec (Units.map (algebraMap O K).toMonoidHom b * D.xi) z))
    (hg' : ∀ a, g (algebraMap S B a) = algebraMap S B ((σ ^ inertiaDegree K L) a))
    (t : Ω) (ht : Polynomial.aeval t W = 0) :
    rec (Units.map (algebraMap O K).toMonoidHom b * D.xi) t =
      hw.isDistinguishedAt.aevalRoot ht (D.action.act (↑b⁻¹)).toPowerSeries := by
  obtain ⟨u, hu⟩ := lift_unit (w := w) b
  obtain ⟨h, h0, h1, he, hs⟩ := parameter D i hi σ hσ hf hu
  obtain ⟨e, hx, he', hm⟩ := extend_eval i k hk (maximal_map i hi) hw.isDistinguishedAt ht
  have hz : e ((D.iterate m).map i) = 0 := by
    have hz := congrArg (hw.isDistinguishedAt.aevalRoot ht) hw.eq_mul
    rw [map_mul, hw.isDistinguishedAt.aevalRoot_coe, ht, zero_mul] at hz
    rw [hm, hz, map_zero]
  obtain ⟨hint, y, hy, hn⟩ := primary_point («L» := L) i k hk D.tau σ hσ v.one_lt_absNorm m
    ((irreducible_mul_units u).mpr (irreducible_linear D))
    D.frobHom.zero_constantCoeff D.iterate_zero (iterate_constant D) (iterate_last D) h0 he e hz
  have ht' : t ∈ maximalAbelianExtension K Ω := by
    let T := (IntermediateField.adjoin L (W.rootSet Ω)).restrictScalars K
    have : IsAbelianGalois K T := abelian_roots D m hw
    exact T.le_maximalAbelianExtension (IntermediateField.subset_adjoin L _
      (hw.isDistinguishedAt.monic.mem_rootSet.mpr ht))
  have ha := abelian_value k e he' ht' hx h hy hext
  have hfix : g (e h) = e h := by
    rw [← hy, hg, artin_norm D hr hL hu ha hn]
  have hsub (a : O) : HasSubst ((D.action.act a).toPowerSeries.map i) :=
    .of_constantCoeff_zero' (by rw [constantCoeff_map, (D.action.act a).zero_constantCoeff, map_zero])
  apply k.injective
  rw [← hg, ← hx, action_of_fix e g _ hg' h0 h1 (hsub b) (hsub (↑b⁻¹))
    (inverse_action D i b) hs hint hfix, hm]

/-- The arithmetic Frobenius normalization forces the inverse unit action
for bξ. In particular ξ fixes the roots. -/
private theorem unit_times_xi (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec)
    (b : Oˣ) (t : Ω) (ht : Polynomial.aeval t W = 0) :
    rec (Units.map (algebraMap O K).toMonoidHom b * D.xi) t =
      hw.isDistinguishedAt.aevalRoot ht (D.action.act (↑b⁻¹)).toPowerSeries := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure K Ω := IsAlgClosure.ofAlgebraic K L Ω
  obtain ⟨ι, hι⟩ := unramified_embedding (v := v) (w := w) (Ω := Ω)
  obtain ⟨S, _, _, _, _, _, B, _, k, j, a, σ, hj, ha, hp, hf, hext⟩ :=
    UnramifiedComparison.exists_extension ι
  let e := w.integerEquivAdicCompletionIntegers («K» := H)
  let i : R →+* S := a.comp e.symm.toRingHom
  have hi (x : R) (hx : Irreducible x) : Irreducible (i x) :=
    hp _ (hx.map e.symm.toMulEquiv)
  have hk (x : R) : j (i x) = k (algebraMap R Ω x) := by
    change j (a (e.symm x)) = _
    rw [ha, hι, w.coe_integerEquivAdicCompletionIntegers_symm, IsScalarTower.algebraMap_apply R L Ω]
    rfl
  obtain ⟨π, hπ⟩ := normalizedValuation_surjective («K» := K) (ofAdd 1)
  have ho : adicOrd v (π : K) = (1 : ℕ) := by rw [ord_eq_normalized, hπ]; rfl
  have hs := unramified_action hr π ho
  have hL (x : L) : algebraMap L Ω x ∈ maximalAbelianExtension K Ω :=
    hι x ▸ (hs (ι x)).2
  have hσ (x : R) : σ (i x) = i (D.tau x) := by
    obtain ⟨g, hg, hg'⟩ := hext (rec π) 1 fun z ↦ (hs z).1
    have he : (rec π).restrictNormal L = frobeniusAlgEquiv («K» := K) («L» := L) := by
      refine eq_frobeniusAlgEquiv_of_valuation_sub_pow_lt_one _ fun y ↦ ?_
      rw [v.natCard_residueField_adicCompletion_eq_absNorm]
      exact residue_frobenius _ (hr.1 π ho) y
    apply hj
    rw [pow_one] at hg'
    rw [← hg', hk, hg, hk, IsScalarTower.algebraMap_apply R L Ω,
      IsScalarTower.algebraMap_apply R L Ω, ← AlgEquiv.restrictNormal_commutes, he]
    exact congrArg (fun z : L ↦ k (algebraMap L Ω z)) (frobenius_lift D x)
  rw [v.natCard_residueField_adicCompletion_eq_absNorm] at hf
  let x := Units.map (algebraMap O K).toMonoidHom b * D.xi
  have hx : adicOrd v (x : K) = inertiaDegree K L := by
    dsimp only [x]
    rw [ord_eq_normalized, map_mul, toAdd_mul, ← ord_eq_normalized, ← ord_eq_normalized, ord_unit, ord_xi D, zero_add]
  obtain ⟨g, hg, hg'⟩ := hext (rec x) _ fun z ↦ (unramified_action hr x hx z).1
  let := j.toAlgebra
  refine changed_point D m hw hr hL i hi σ hσ hf k hk ?_ b g hg hg' t ht
  intro ρ hρ
  obtain ⟨g', h1, h2⟩ := hext ρ 0 fun z ↦
    ((maximalAbelianExtension K Ω).mem_fixingSubgroup_iff ρ).mp hρ _ (hs z).2
  exact ⟨g', h1, h2⟩

private theorem unit_base (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)] {rec : Kˣ → Gal(Ω/K)}
    (hr : IsLocalArtinMap v rec) (b : Oˣ) (a : L) :
    rec (Units.map (algebraMap O K).toMonoidHom b) (algebraMap L Ω a) = algebraMap L Ω a := by
  let x := Units.map (algebraMap O K).toMonoidHom b
  have h := restriction (T.restrictScalars K) T.algebraMap_mem hr x
  rw [ord_unit, zpow_zero] at h
  rw [← AlgEquiv.restrictNormal_commutes, h, AlgEquiv.one_apply]

private theorem xi_fixes (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)] (hT : T = IntermediateField.adjoin L (W.rootSet Ω))
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec) : ∀ z ∈ T, rec D.xi z = z := by
  have h := restriction (T.restrictScalars K) T.algebraMap_mem hr D.xi
  rw [ord_xi D, zpow_natCast, ← orderOf_frobeniusAlgEquiv («K» := K) («L» := L),
    pow_orderOf_eq_one] at h
  intro z hz
  rw [hT] at hz
  apply IntermediateField.adjoin_induction L (motive := fun t _ ↦ rec D.xi t = t) _ _ _ _ _ hz
  · intro t ht
    have he := unit_times_xi D m hw hr 1 t (Polynomial.aeval_eq_zero_of_mem_rootSet ht)
    rwa [map_one, one_mul, inv_one, Units.val_one, D.action.act_one,
      FormalGroupHom.id_toPowerSeries, hw.isDistinguishedAt.aevalRoot_X] at he
  · intro a
    rw [← AlgEquiv.restrictNormal_commutes, h, AlgEquiv.one_apply]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

private theorem unit_action (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)] (hT : T = IntermediateField.adjoin L (W.rootSet Ω))
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec) (hξ : ∀ z ∈ T, rec D.xi z = z)
    (b : Oˣ) (a : O) (hab : a * b - 1 ∈ maximalIdeal O ^ (m : ℕ))
    (t : Ω) (ht : Polynomial.aeval t W = 0) :
    rec (Units.map (algebraMap O K).toMonoidHom b) t =
      hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries := by
  obtain ⟨x, hx, he, hgen⟩ := exists_generator (Ω := Ω) D m hw
  have hx' : x ∈ T := by
    rw [hT]
    exact IntermediateField.subset_adjoin _ _ (hw.isDistinguishedAt.monic.mem_rootSet.mpr hx)
  have h₁ := unit_times_xi D m hw hr b x hx
  rw [(hr.2 (T.restrictScalars K) inferInstance inferInstance).1 _ _ x hx', hξ x hx'] at h₁
  have h₂ := Ideal.mul_mem_right (↑b⁻¹ : O) _ hab
  rw [sub_mul, mul_assoc, Units.mul_inv, mul_one, one_mul] at h₂
  exact extend_scalar D m hw hx hgen _ (unit_base T hr b) a (h₁.trans (he _ _ h₂).symm) t ht

private theorem decompose (D : RelativeLubinTateDatum v w)
    (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)]
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec) (x : Kˣ) (hx : ∀ z ∈ T, rec x z = z) :
    ∃ (n : ℤ) (u : Oˣ), x = D.xi ^ n * Units.map (algebraMap O K).toMonoidHom u := by
  have h := restriction (T.restrictScalars K) T.algebraMap_mem hr x
  have he : (rec x).restrictNormal L = 1 := AlgEquiv.ext fun a ↦ (algebraMap L Ω).injective
    (((rec x).restrictNormal_commutes L a).trans (hx _ (T.algebraMap_mem a)))
  have hd : (inertiaDegree K L : ℤ) ∣ adicOrd v (x : K) := by
    rw [← orderOf_frobeniusAlgEquiv («K» := K) («L» := L)]
    exact orderOf_dvd_iff_zpow_eq_one.mpr (h.symm.trans he)
  obtain ⟨n, hn⟩ := hd
  have hv := ord_xi D
  let y := x * D.xi ^ (-n)
  have hy : Valued.v (y : K) = 1 := by
    rw [← v.mem_unitFiltration_zero_adicCompletion_iff, mem_unitFiltration_zero,
      ← normalizedValuation_eq_one_iff]
    apply Multiplicative.toAdd.injective
    dsimp only [y]
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, ← ord_eq_normalized, ← ord_eq_normalized, hn, hv,
      smul_eq_mul, neg_mul, mul_comm n, add_neg_cancel, toAdd_one]
  let b : O := ⟨y, hy.le⟩
  have hb : IsUnit b := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hy
  refine ⟨n, hb.unit, ?_⟩
  have he : Units.map (algebraMap O K).toMonoidHom hb.unit = y := Units.ext rfl
  rw [he]; dsimp only [y]; rw [mul_comm, mul_assoc, zpow_neg, inv_mul_cancel, mul_one]

private theorem unit_kernel (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec)
    (hu : ∀ (b : Oˣ) (a : O), a * b - 1 ∈ maximalIdeal O ^ (m : ℕ) →
        ∀ (t : Ω) (ht : Polynomial.aeval t W = 0),
          rec (Units.map (algebraMap O K).toMonoidHom b) t =
            hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries)
    (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)] (hT : T = IntermediateField.adjoin L (W.rootSet Ω))
    (b : Oˣ) :
    (∀ z ∈ T, rec (Units.map (algebraMap O K).toMonoidHom b) z = z) ↔
       (b : O) - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
  constructor
  · intro h
    have hi : (↑b⁻¹ : O) - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
      apply detect_identity (Ω := Ω) D m hw
      intro t ht
      have ht' : t ∈ T := by
        rw [hT]
        exact IntermediateField.subset_adjoin _ _ (hw.isDistinguishedAt.monic.mem_rootSet.mpr ht)
      exact (hu b (↑b⁻¹) (by rw [Units.inv_mul, sub_self]; exact zero_mem _) t ht).symm.trans (h t ht')
    have hh := neg_mem (Ideal.mul_mem_left _ (b : O) hi)
    rwa [mul_sub, Units.mul_inv, mul_one, neg_sub] at hh
  · intro h z hz
    rw [hT] at hz
    apply IntermediateField.adjoin_induction L
      (motive := fun t _ ↦ rec (Units.map (algebraMap O K).toMonoidHom b) t = t) _ _ _ _ _ hz
    · intro t ht
      have he := hu b 1 (by rwa [one_mul]) t (Polynomial.aeval_eq_zero_of_mem_rootSet ht)
      rw [D.action.act_one, FormalGroupHom.id_toPowerSeries, hw.isDistinguishedAt.aevalRoot_X] at he
      exact he
    · exact unit_base T hr b
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro x _ hx
      rw [map_inv₀, hx]
    · intro x y _ _ hx hy
      rw [map_mul, hx, hy]

private theorem kernel (D : RelativeLubinTateDatum v w) (m : ℕ+)
    (T : IntermediateField L Ω) [FiniteDimensional K (T.restrictScalars K)]
    [IsAbelianGalois K (T.restrictScalars K)] {rec : Kˣ → Gal(Ω/K)}
    (hr : IsLocalArtinMap v rec) (hf : ∀ z ∈ T, rec D.xi z = z)
    (hu : ∀ b : Oˣ, (∀ z ∈ T, rec (Units.map (algebraMap O K).toMonoidHom b) z = z) ↔
       (b : O) - 1 ∈ maximalIdeal O ^ (m : ℕ)) (x : Kˣ) :
    (∀ z ∈ T, rec x z = z) ↔
      ∃ (k : ℤ) (h : O), (x : K) = (D.xi : K) ^ k * (h : K) ∧
        h - 1 ∈ maximalIdeal O ^ (m : ℕ) := by
  let E := T.restrictScalars K
  let r : Kˣ →* Gal(E/K) := MonoidHom.mk' (fun y ↦ AlgEquiv.restrictNormalHom E (rec y)) (by
    intro a b
    refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
    rw [← map_mul, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    exact (hr.2 E inferInstance inferInstance).1 a b z z.property)
  have hk (y : Kˣ) : (∀ z ∈ T, rec y z = z) ↔ r y = 1 := by
    constructor
    · intro h
      exact AlgEquiv.ext fun z ↦ Subtype.ext
        ((AlgEquiv.restrictNormalHom_apply E (rec y) z).trans (h z z.property))
    intro h z hz
    exact (AlgEquiv.restrictNormalHom_apply E (rec y) ⟨z, hz⟩).symm.trans
      (congrArg (fun σ : Gal(E/K) ↦ (σ ⟨z, hz⟩ : Ω)) h)
  have hξ := (hk _).mp hf
  constructor
  · intro hx
    obtain ⟨k, b, he⟩ := decompose D T hr x hx
    refine ⟨k, b, ?_, (hu b).mp ((hk _).mpr ?_)⟩
    · rw [he, Units.val_mul, Units.val_zpow_eq_zpow_val]
      rfl
    · have hm := (hk x).mp hx
      rwa [he, map_mul, map_zpow, hξ, one_zpow, one_mul] at hm
  · rintro ⟨k, a, he, ha⟩
    have hu' : IsUnit a := isUnit_of_mem_nonunits_one_sub_self a
      ((mem_maximalIdeal _).mp (by rw [← neg_sub]; exact neg_mem (Ideal.pow_le_self m.ne_zero ha)))
    have he' : x = D.xi ^ k * Units.map (algebraMap O K).toMonoidHom hu'.unit := by
      apply Units.ext
      rw [he, Units.val_mul, Units.val_zpow_eq_zpow_val]
      rfl
    rw [hk, he', map_mul, map_zpow, hξ, one_zpow, one_mul]
    exact (hk _).mp ((hu hu'.unit).mpr ha)

end Base

/-- The splitting field of a distinguished factor is finite over the ground field. -/
private theorem finite_roots [FiniteDimensional K L] [Algebra R Ω] [IsScalarTower R L Ω]
    (W : Polynomial R) :
    FiniteDimensional K ((IntermediateField.adjoin L (W.rootSet Ω)).restrictScalars K) := by
  let f := W.map (algebraMap R L)
  let T := IntermediateField.adjoin L (f.rootSet Ω)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : Polynomial.IsSplittingField L T f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional L T := Polynomial.IsSplittingField.finiteDimensional T f
  have : FiniteDimensional L (T.restrictScalars K) := ‹FiniteDimensional L T›
  rw [← Polynomial.rootSet_map (T := L) («R» := Ω) W]
  exact FiniteDimensional.trans K L (T.restrictScalars K)

/-- Paper: Complete, (III.2.6.1.3), p. 273. The division field described using
the roots of a Weierstrass polynomial, with its Artin kernel and unit action. -/
public theorem roots_reciprocity (D : RelativeLubinTateDatum v w) (m : ℕ+)
    [Algebra R Ω] [IsScalarTower R L Ω] {W : Polynomial R} {U : PowerSeries R}
    (hw : (D.iterate m).IsWeierstrassFactorization W U)
    {rec : Kˣ → Gal(Ω/K)} (hr : IsLocalArtinMap v rec) :
    let T := IntermediateField.adjoin L (W.rootSet Ω)
    FiniteDimensional K (T.restrictScalars K) ∧ IsAbelianGalois K (T.restrictScalars K) ∧
    (∀ z ∈ T, rec D.xi z = z) ∧
    (∀ x : Kˣ, (∀ z ∈ T, rec x z = z) ↔ ∃ (k : ℤ) (h : O),
      (x : K) = (D.xi : K) ^ k * (h : K) ∧ h - 1 ∈ maximalIdeal O ^ (m : ℕ)) ∧
    (∀ (b : Oˣ) (a : O), a * b - 1 ∈ maximalIdeal O ^ (m : ℕ) →
      ∀ (t : Ω) (ht : Polynomial.aeval t W = 0), rec (Units.map (algebraMap O K).toMonoidHom b) t =
        hw.isDistinguishedAt.aevalRoot ht (D.action.act a).toPowerSeries) := by
  have := D.finite
  let := valuative (algebraMap O R) D.compat D.unramified
  let := unramified (algebraMap O R) D.compat D.unramified
  have := IsUnramified.isGalois K L
  intro T
  have hf : FiniteDimensional K (T.restrictScalars K) := finite_roots W
  have ha : IsAbelianGalois K (T.restrictScalars K) := abelian_roots D m hw
  have hξ := xi_fixes D m hw T rfl hr
  have hu := unit_action D m hw T rfl hr hξ
  exact ⟨hf, ha, hξ, kernel D m T hr hξ (unit_kernel D m hw hr hu T rfl), hu⟩

end Reduction
end Masullo.ADIII.DivisionAction
