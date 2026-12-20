module

public import Masullo.PartIV.Chapter2.ElementaryDivisors
public import Masullo.PartIV.Chapter2.StrataGrassmannian_Lattices
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.KrullDimension
import Masullo.PartIV.Chapter2.StrataGrassmannian_Imports

/-! Complete IV.2.4.1, pp. 418–419. Lattices and comparisons on one formal branch.
The base of a finite type model is affine. Its functor of points includes nonreduced tests. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

section DiscExpansionAux

private theorem completeDVR_expansion (K O : Type u) [Field K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra K O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (z : O) (hz : Irreducible z) :
    ∃ e : O ≃+* PowerSeries (IsLocalRing.ResidueField O), e z = PowerSeries.X ∧
      ∀ x, PowerSeries.constantCoeff (e x) = IsLocalRing.residue O x := by
  let E := IsLocalRing.ResidueField O
  have hm : Ideal.span {z} = IsLocalRing.maximalIdeal O :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer z).1 hz).symm
  obtain ⟨s, hs⟩ := TauCeti.exists_residueFieldSection K O
  obtain ⟨φ, hsur, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    s (fun a => ⟨a, hs a⟩) (fun _ : Unit => z) (by rw [Set.range_const, hm])
  have hX' : φ (PowerSeries.X : PowerSeries E) = z := hX ()
  have hinj : Function.Injective φ := by
    intro f g hfg
    apply sub_eq_zero.mp
    by_contra h
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (show (f - g : PowerSeries E) ≠ 0 from h) PowerSeries.irreducible_X
    have hzero : φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    rw [hu, map_mul, map_pow, hX'] at hzero
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero _ hz.ne_zero) hzero
  let e := (RingEquiv.ofBijective φ ⟨hinj, hsur⟩).symm
  refine ⟨e, e.toEquiv.eq_symm_apply.1 hX'.symm, ?_⟩
  have hresX : IsLocalRing.residue O z = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 (hm ▸ Ideal.mem_span_singleton_self z)
  intro x
  let f := e x
  obtain ⟨q, hq⟩ : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hq' := congrArg (fun p => IsLocalRing.residue O (φ p)) hq
  have hc (a : E) : IsLocalRing.residue O (φ (PowerSeries.C a)) = a := by
    exact (congrArg (IsLocalRing.residue O) (RingHom.congr_fun hC a)).trans (hs a)
  have hf : φ f = x := e.symm_apply_apply x
  simp only [map_sub, map_mul, hf, hc, hX', hresX, zero_mul] at hq'
  exact (sub_eq_zero.mp hq').symm

end DiscExpansionAux

section RegularExpansion

-- The principal-ideal form of adic completeness for the completed ring.
private theorem rel343_15_completion_span_complete {A : Type u} [CommRing A] (p : A) :
    IsAdicComplete (Ideal.span {algebraMap A (AdicCompletion (Ideal.span {p}) A) p})
      (AdicCompletion (Ideal.span {p}) A) := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    AdicCompletion.isAdicComplete_self (Ideal.span {p}) (Submodule.fg_span_singleton p)

private theorem rel343_15_regular_expansion (C D : Type u) [CommRing C] [CommRing D]
    (t : C) [IsAdicComplete (Ideal.span {t}) C]
    (ht : IsLeftRegular t) (q : C →+* D) (hq : RingHom.ker q = Ideal.span {t})
    (s : D →+* C) (hs : ∀ a, q (s a) = a) :
    ∃ e : C ≃+* PowerSeries D, e t = PowerSeries.X ∧
      ∀ a, e (s a) = PowerSeries.C a := by
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp s) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨q x, Ideal.Quotient.eq.2 ?_⟩
    rw [← hq, RingHom.mem_ker, map_sub, hs, sub_self]
  obtain ⟨φ, hsur, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    s hsurj (fun _ : Unit => t) (by rw [Set.range_const])
  have hX' : φ (PowerSeries.X : PowerSeries D) = t := hX ()
  have hqt : q t = 0 := by
    apply RingHom.mem_ker.mp
    rw [hq]
    exact Ideal.mem_span_singleton_self t
  have hconst (p : PowerSeries D) : q (φ p) = PowerSeries.constantCoeff p := by
    obtain ⟨w, hw⟩ : PowerSeries.X ∣ p - PowerSeries.C (PowerSeries.constantCoeff p) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have he := congrArg (fun p => q (φ p)) hw
    have hc (a : D) : q (φ (PowerSeries.C a)) = a :=
      (congrArg q (RingHom.congr_fun hC a)).trans (hs a)
    simp only [map_sub, map_mul, hX', hqt, hc, zero_mul] at he
    exact sub_eq_zero.mp he
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).2
    intro p hp
    apply PowerSeries.ext
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨w, hw⟩ := PowerSeries.X_pow_dvd_iff.2 ih
      have he := hp
      rw [hw, map_mul, map_pow, hX'] at he
      have hzero := (ht.pow n) (he.trans (mul_zero _).symm)
      have hc : PowerSeries.coeff 0 w = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, ← hconst, hzero, map_zero]
      rw [hw, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hc]
      exact map_zero _ |>.symm
  let e := (RingEquiv.ofBijective φ ⟨hinj, hsur⟩).symm
  exact ⟨e, e.toEquiv.eq_symm_apply.1 hX'.symm,
    fun a => e.toEquiv.eq_symm_apply.1 (RingHom.congr_fun hC a).symm⟩

end RegularExpansion

section LocalizedQuotient

open Algebra.TensorProduct

private theorem rel343_15_localized_weierstrass_quotient
    (V B K W : Type u) [CommRing V] [CommRing B] [CommRing K] [CommRing W]
    [Algebra V B] [Algebra V K] [Algebra B W] [Algebra K W] [Algebra V W]
    [IsScalarTower V B W] [IsScalarTower V K W]
    (a : V) [IsLocalization.Away (algebraMap V B a) W]
    (L : Type u) [CommRing L] [Algebra (PowerSeries B) L]
    [IsLocalization.Away (PowerSeries.C (algebraMap V B a)) L]
    (I : Ideal V) [IsAdicComplete I V] [IsAdicComplete (I.map (algebraMap V B)) B]
    {d e : PowerSeries V} {P : Polynomial V}
    (h : d.IsWeierstrassFactorizationAt P e I) :
    let dB := PowerSeries.map (algebraMap V B) d
    let J := Ideal.span {dB}
    let Q := PowerSeries V ⧸ Ideal.span {d}
    ∃ b : (L ⧸ J.map (algebraMap (PowerSeries B) L)) ≃+* (W ⊗[K] (K ⊗[V] Q)),
      ∀ x : B, b (Ideal.Quotient.mk _ (algebraMap (PowerSeries B) L (PowerSeries.C x))) =
        algebraMap B W x ⊗ₜ[K] 1 := by
  let f := algebraMap V B
  let dB := PowerSeries.map f d
  let aB := PowerSeries.C (f a)
  let J := Ideal.span {dB}
  let Q := PowerSeries V ⧸ Ideal.span {d}
  let QB := PowerSeries B ⧸ J
  let U := L ⧸ J.map (algebraMap (PowerSeries B) L)
  have hB : dB.IsWeierstrassFactorizationAt (P.map f) (PowerSeries.map f e) (I.map f) := by
    refine ⟨⟨h.isDistinguishedAt.toIsWeaklyEisensteinAt.map f,
      h.isDistinguishedAt.monic.map f⟩, h.isUnit.map _, ?_⟩
    change PowerSeries.map f d = _
    rw [h.eq_mul, map_mul, Polynomial.polynomial_map_coe]
  let bQ : B ⊗[V] Q ≃ₐ[B] QB :=
    (Algebra.TensorProduct.congr AlgEquiv.refl h.algEquivQuotient.symm).trans
      ((AdjoinRoot.algebraTensorAlgEquiv B P).trans hB.algEquivQuotient)
  have htype : algebraMap B QB (f a) = Ideal.Quotient.mk J aB := rfl
  have : IsLocalization.Away (algebraMap B QB (f a)) U := by
    rw [htype]
    exact IsLocalization.Away.quotient aB J
  let l : U ≃ₐ[QB] QB ⊗[B] W := IsLocalization.algEquiv
    (Submonoid.powers (algebraMap B QB (f a))) _ _
  let t : QB ⊗[B] W ≃ₐ[B] (B ⊗[V] Q) ⊗[B] W :=
    Algebra.TensorProduct.congr bQ.symm AlgEquiv.refl
  let c := Algebra.TensorProduct.comm B (B ⊗[V] Q) W
  let b₁ := Algebra.TensorProduct.cancelBaseChange V B B W Q
  let b₂ := Algebra.TensorProduct.cancelBaseChange V K K W Q
  refine ⟨l.toRingEquiv.trans (t.toRingEquiv.trans (c.toRingEquiv.trans
    (b₁.toRingEquiv.trans b₂.symm.toRingEquiv))), fun x => ?_⟩
  have hU : (Ideal.Quotient.mk _ (algebraMap (PowerSeries B) L (PowerSeries.C x)) : U) =
      algebraMap QB U (algebraMap B QB x) := rfl
  rw [hU]
  change b₂.symm (b₁ (c (t (l (algebraMap QB U (algebraMap B QB x)))))) = _
  rw [l.commutes]
  change b₂.symm (b₁ (c (bQ.symm (algebraMap B QB x) ⊗ₜ[B] (1 : W)))) = _
  rw [bQ.symm.commutes]
  change b₂.symm (b₁ (c ((x ⊗ₜ[V] (1 : Q)) ⊗ₜ[B] (1 : W)))) = _
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def,
    mul_one, Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.one_def]

end LocalizedQuotient

section FamilyResidue

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

-- Adapted from ModuliDescent.complete_ringTower. Solve the telescope equation levelwise. Nilpotence gives uniqueness, so the solutions
-- automatically commute with the transition maps.
private theorem rel343_15_complete_ringTower {A : ℕ → Type*} [∀ n, CommRing (A n)]
    {L : Type*} [CommRing L] {t : ∀ n, A (n + 1) →+* A n} {π : ∀ n, L →+* A n}
    (l : TauCeti.IsRingTowerLimit t π) {I : Ideal L} (hI : I.FG)
    (h : ∀ n, I ^ n ≤ RingHom.ker (π n)) : IsAdicComplete I L := by
  have sep : IsHausdorff I L := by
    refine ⟨fun x hx => l.ext fun n => ?_⟩
    have hn := hx n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hn
    rw [map_zero]
    exact h n hn
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI).mpr
    ⟨TauCeti.isDerivedComplete_iff.mpr ?_, sep⟩
  intro a ha
  have hd (n : ℕ) : Function.Bijective (TauCeti.telescope (A n) (π n a)) := by
    apply TauCeti.isDerivedComplete_span_singleton_iff.mp
    apply TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n)
    have hz : π n a ^ n = 0 := (map_pow _ _ _).symm.trans (h n (Ideal.pow_mem_pow ha n))
    rw [Ideal.span_singleton_pow, hz, Ideal.span_singleton_zero, Submodule.bot_smul]
  have natural (x : ℕ → L) (n : ℕ) :
      TauCeti.telescope (A n) (π n a) (fun k => π n (x k)) =
        fun k => π n (TauCeti.telescope L a x k) := by
    funext k
    simp only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul]
  constructor
  · intro x y e
    exact funext fun k => l.ext fun n => congrFun ((hd n).1
      ((natural x n).trans (by rw [e, natural]))) k
  · intro y
    choose z hz using fun n => (hd n).2 (fun k => π n (y k))
    have compat (n : ℕ) : (fun k => t n (z (n + 1) k)) = z n := by
      apply (hd n).1
      rw [hz]
      funext k
      have e := congrArg (t n) (congrFun (hz (n + 1)) k)
      simp only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul, l.τ_π] at e ⊢
      exact e
    refine ⟨fun k => l.lift (fun n => z n k) (fun n => congrFun (compat n) k),
      funext fun k => l.ext fun n => ?_⟩
    simpa only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul, l.π_lift]
      using congrFun (hz n) k

private theorem rel343_15_localCoeffRing_complete {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*)
    [CommRing R] [Algebra (𝓞 F) R] :
    IsAdicComplete ((IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).map
      (LocalCoeffRing.fromInt F H w R)) (LocalCoeffRing F H w R) := by
  have fg : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).FG := by
    rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)]
    exact Submodule.fg_span_singleton _
  refine rel343_15_complete_ringTower (LocalCoeffRing.isRingTowerLimit F H w R) (fg.map _) fun n => ?_
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, LocalCoeffRing.π_fromInt]
  have he : algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w n) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [he, TensorProduct.zero_tmul]


private theorem rel343_15_divisionFactor_weierstrass (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    ∃ (P : Polynomial (w.adicCompletionIntegers H)) (e : PowerSeries (w.adicCompletionIntegers H)),
      (G.localDivisionFactor v w j).IsWeierstrassFactorizationAt P e
        (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) := by
  cases j with
  | zero =>
    refine ⟨Polynomial.X, 1, ⟨⟨⟨?_⟩, Polynomial.monic_X⟩, isUnit_one, ?_⟩⟩
    · intro n hn
      have hn' : n = 0 := by simpa only [Polynomial.natDegree_X, Nat.lt_one_iff] using hn
      rw [hn', Polynomial.coeff_X_zero]
      exact Ideal.zero_mem _
    · rw [Polynomial.coe_X, mul_one]
      exact PowerSeries.map_X _
  | succ j =>
    obtain ⟨P, e, hm, hE, _, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw j
    exact ⟨P, e, ⟨⟨⟨hE.mem⟩, hm⟩, e.isUnit, hfactor.trans (mul_comm _ _)⟩⟩

private theorem rel343_15_division_residue_finite (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let V := w.adicCompletionIntegers H
    let K := FractionRing V
    let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
    ∃ i : K →+* E,
      (∀ a : V, i (algebraMap V K a) = IsLocalRing.residue _
        (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)))) ∧
      letI := i.toAlgebra
      Module.Finite K E ∧ Algebra.IsSeparable K E ∧
      Nonempty (E ≃ₐ[K] K ⊗[V] (PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w j})) := by
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  let V := w.adicCompletionIntegers H
  let K := FractionRing V
  let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
  let a : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let : IsDiscreteValuationRing V :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers H))
  have ha : Irreducible a := by
    have h := localUniformizer_irreducible (canonicalLocalGround g hw) _
      (canonicalLocalUniformizer_irreducible v)
    rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g hw).intMap_extends] at h
    exact h
  have : IsLocalization.Away a K := ha.isLocalizationAway_fractionRing
  let I := Ideal.span {G.localDivisionFactor v w j}
  let Q := PowerSeries V ⧸ I
  let T := Localization.Away (algebraMap V Q a)
  obtain ⟨e, he⟩ := divisionDisc_residueField_iso G hw j
  have he' (x : PowerSeries V) : e (IsLocalRing.residue _
      (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) x))) =
      algebraMap Q T (Ideal.Quotient.mk I x) := he x
  obtain ⟨P, u, hP⟩ := rel343_15_divisionFactor_weierstrass G hw j
  have hfin : Module.Finite V Q := by
    have : Module.Finite V (AdjoinRoot P) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis' hP.isDistinguishedAt.monic).basis
    let eQ : AdjoinRoot P ≃ₐ[V] Q := hP.algEquivQuotient
    exact Module.Finite.equiv eQ.toLinearEquiv
  let l : K →+* T := IsLocalization.Away.lift (g := (algebraMap Q T).comp (algebraMap V Q)) a
    (IsLocalization.Away.algebraMap_isUnit (algebraMap V Q a))
  have hl (x : V) : l (algebraMap V K x) = algebraMap Q T (algebraMap V Q x) :=
    IsLocalization.Away.lift_eq a _ x
  let : Algebra K T := l.toAlgebra
  have : IsScalarTower V K T := IsScalarTower.of_algebraMap_eq fun x =>
    ((IsScalarTower.algebraMap_apply V Q T x).trans (hl x).symm)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Q (Submonoid.powers a)) T := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have : Algebra.IsPushout V K Q T :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers a) K Q T).symm
  have hT : Module.Finite K T := Module.Finite.equiv (Algebra.IsPushout.equiv V K Q T).toLinearEquiv
  let i : K →+* E := e.symm.toRingHom.comp l
  let : Algebra K E := i.toAlgebra
  refine ⟨i, fun x => ?_, ?_⟩
  · apply e.injective
    exact (e.apply_symm_apply (l (algebraMap V K x))).trans
      ((hl x).trans (he' (PowerSeries.C x)).symm)
  · let et : E ≃ₐ[K] T := AlgEquiv.ofCommutes e fun x => e.apply_symm_apply (l x)
    have : Module.Finite K E := Module.Finite.equiv et.symm.toLinearEquiv
    have : CharZero K := inferInstanceAs (CharZero (FractionRing (w.adicCompletionIntegers H)))
    exact ⟨‹Module.Finite K E›, Algebra.IsSeparable.of_integral K E,
      ⟨et.trans (Algebra.IsPushout.equiv V K Q T).symm⟩⟩

private theorem rel343_15_family_factor_regular (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    IsLeftRegular (divisionFactorDisc G v w R j) := by
  let V := w.adicCompletionIntegers H
  let B := LocalCoeffRing F H w R
  let J := IsLocalRing.maximalIdeal V
  let f : V →+* B := LocalCoeffRing.fromInt F H w R
  have := rel343_15_localCoeffRing_complete (canonicalLocalGround g hw) R
  obtain ⟨P, e, h⟩ := rel343_15_divisionFactor_weierstrass G hw j
  have hdist : (P.map f).IsDistinguishedAt (J.map f) :=
    ⟨h.isDistinguishedAt.toIsWeaklyEisensteinAt.map f, h.isDistinguishedAt.monic.map f⟩
  have hP : ((P.map f : Polynomial B) : PowerSeries B) ∈ nonZeroDivisors (PowerSeries B) :=
    mem_nonZeroDivisors_iff_left.mpr fun q hq =>
      (hdist.isWeierstrassDivisorAt'.eq_zero_of_mul_eq (r := 0)
        (by simp) (by rw [hq]; simp)).1
  let D := LocalDisc F H w R
  let L := LocalDiscInv F H v w R
  let d : D := familyDivisionFactor G v w R j
  have hd : d ∈ nonZeroDivisors D := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    let eD := LocalDisc.ringEquiv F H w R
    apply eD.injective
    rw [map_zero]
    have hx' := congrArg eD hx
    rw [map_mul, map_zero] at hx'
    have hd' : eD d = ((P.map f : Polynomial B) : PowerSeries B) * PowerSeries.map f e := by
      change PowerSeries.map f (G.localDivisionFactor v w j) = _
      rw [h.eq_mul, map_mul, Polynomial.polynomial_map_coe]
    rw [hd', mul_assoc] at hx'
    exact (IsUnit.mul_right_inj (h.isUnit.map (PowerSeries.map f))).mp
      ((mem_nonZeroDivisors_iff_left.mp hP _ hx').trans (mul_zero _).symm)
  have ht : divisionFactorInv G v w R j ∈ nonZeroDivisors L :=
    IsLocalization.nonZeroDivisors_le_comap
      (Submonoid.powers (localDiscUniformizer F H v w R)) L hd
  have ht' : IsRegular (divisionFactorInv G v w R j) := isRegular_iff_mem_nonZeroDivisors.mpr ht
  exact ht'.adicCompletion.left

end FamilyResidue

section Disc
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete IV.2.4.1, p. 418. Expansion at the divisor, including the parameter. -/
theorem divisionDisc_expansion (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
    ∃ e : DivisionDisc G v w (𝓞 F) j ≃+* PowerSeries E,
      e (divisionFactorDisc G v w (𝓞 F) j) = PowerSeries.X ∧
      ∀ x, PowerSeries.constantCoeff (e x) = IsLocalRing.residue _ x := by
  let V := w.adicCompletionIntegers H
  let K := FractionRing V
  let O := DivisionDisc G v w (𝓞 F) j
  let T := LocalDiscInv F H v w (𝓞 F)
  let π : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let : IsDiscreteValuationRing V :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers H))
  have hπ : Irreducible π := by
    have h := localUniformizer_irreducible (canonicalLocalGround g hw) _
      (canonicalLocalUniformizer_irreducible v)
    rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g hw).intMap_extends] at h
    exact h
  let : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  let q : V →+* T := (algebraMap (LocalDisc F H w (𝓞 F)) T).comp
    ((LocalDisc.fromBase F H w (𝓞 F)).comp PowerSeries.C)
  have hq : IsUnit (q π) := IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w (𝓞 F))
  let k : K →+* O := (algebraMap T O).comp (IsLocalization.Away.lift π hq)
  let : Algebra K O := k.toAlgebra
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  have := divisionDisc_isAdicComplete G hw j
  exact completeDVR_expansion K O _ (divisionFactorDisc_irreducible G hw j)

/-- Paper: Complete IV.2.4.1, p. 418. The coefficient maps from the fraction field of
V_w extend the given maps on V_w. They specify both factors of the family tensor product. -/
theorem divisionDisc_family_expansion (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
    let V := w.adicCompletionIntegers H
    let K := FractionRing V
    let B := LocalCoeffRing F H w R
    let π := LocalCoeffRing.fromInt F H w R (algebraMap (𝓞 H) V
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)))
    let W := Localization.Away π
    ∃ (i : K →+* E) (l : K →+* W),
      (∀ a : V, i (algebraMap V K a) = IsLocalRing.residue _
        (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)))) ∧
      (∀ a : V, l (algebraMap V K a) = algebraMap B W (LocalCoeffRing.fromInt F H w R a)) ∧
      letI := i.toAlgebra
      letI := l.toAlgebra
      Module.Finite K E ∧ Algebra.IsSeparable K E ∧
      ∃ e : DivisionDisc G v w R j ≃+* PowerSeries (E ⊗[K] W),
        e (divisionFactorDisc G v w R j) = PowerSeries.X ∧
        ∀ a : B, e (toDivisionDisc G v w R j (PowerSeries.C a)) =
          PowerSeries.C (1 ⊗ₜ[K] algebraMap B W a) := by
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  let V := w.adicCompletionIntegers H
  let K := FractionRing V
  let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
  let B := LocalCoeffRing F H w R
  let a : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let f : V →+* B := LocalCoeffRing.fromInt F H w R
  let π := f a
  let W := Localization.Away π
  let : IsDiscreteValuationRing V :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers H))
  have ha : Irreducible a := by
    have h := localUniformizer_irreducible (canonicalLocalGround g hw) _
      (canonicalLocalUniformizer_irreducible v)
    rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g hw).intMap_extends] at h
    exact h
  have : IsLocalization.Away a K := ha.isLocalizationAway_fractionRing
  obtain ⟨i, hi, hfin, hsep, ⟨e⟩⟩ := rel343_15_division_residue_finite G hw j
  let l : K →+* W := IsLocalization.Away.lift (g := (algebraMap B W).comp f) a
    (IsLocalization.Away.algebraMap_isUnit π)
  have hl (x : V) : l (algebraMap V K x) = algebraMap B W (f x) :=
    IsLocalization.Away.lift_eq a _ x
  refine ⟨i, l, hi, hl, hfin, hsep, ?_⟩
  let : Algebra K E := i.toAlgebra
  let : Algebra K W := l.toAlgebra
  let : Algebra V B := f.toAlgebra
  have : IsScalarTower V B W := inferInstanceAs (IsScalarTower V B (Localization.Away π))
  have : IsScalarTower V K W := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply V B W x).trans (hl x).symm
  obtain ⟨P, u, hP⟩ := rel343_15_divisionFactor_weierstrass G hw j
  have := rel343_15_localCoeffRing_complete (canonicalLocalGround g hw) R
  let L := LocalDiscInv F H v w R
  let D := LocalDisc F H w R
  have hp : (PowerSeries.C π : D) = localDiscUniformizer F H v w R := by
    change PowerSeries.C (f a) = PowerSeries.map f (PowerSeries.C a)
    exact (PowerSeries.map_C _ _).symm
  let eD := LocalDisc.ringEquiv F H w R
  let : Algebra (PowerSeries B) L := ((algebraMap D L).comp eD.symm.toRingHom).toAlgebra
  have hloc : IsLocalization.Away (localDiscUniformizer F H v w R) L :=
    instIsLocalizationLocalDiscInv F H v w R
  have : IsLocalization.Away (PowerSeries.C π) L := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv
      (Submonoid.powers (localDiscUniformizer F H v w R)) L eD
    rw [Submonoid.map_powers] at h
    have he : eD (localDiscUniformizer F H v w R) = PowerSeries.C π :=
      (congrArg eD hp).symm
    rwa [he] at h
  obtain ⟨b, hb⟩ := rel343_15_localized_weierstrass_quotient V B K W a L
    (IsLocalRing.maximalIdeal V) hP
  let C := DivisionDisc G v w R j
  let z := divisionFactorDisc G v w R j
  let I := Ideal.span {divisionFactorInv G v w R j}
  let J := Ideal.span {z}
  have hI : I = (Ideal.span {PowerSeries.map (algebraMap V B) (G.localDivisionFactor v w j)}).map
      (algebraMap (PowerSeries B) L) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let q₁ : C →+* (L ⧸ I) := (AdicCompletion.evalOneₐ I).toRingHom
  have hsur : Function.Surjective q₁ := AdicCompletion.evalOneₐ_surjective I
  have hker : RingHom.ker q₁ = J := by
    rw [show RingHom.ker q₁ = I.map (algebraMap L C) from
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton]
    rfl
  let c : (W ⊗[K] (K ⊗[V] (PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w j}))) ≃ₐ[W]
      W ⊗[K] E := Algebra.TensorProduct.congr AlgEquiv.refl e.symm
  let b' : (L ⧸ I) ≃+* (W ⊗[K] E) := (Ideal.quotEquivOfEq hI).trans
    (b.trans c.toRingEquiv)
  let q := b'.toRingHom.comp q₁
  let q₂ := (toDivisionDisc G v w R j).comp PowerSeries.C
  have hq₂ (x : B) : q (q₂ x) = algebraMap W (W ⊗[K] E) (algebraMap B W x) := by
    change b' (q₁ (algebraMap L C (algebraMap D L (PowerSeries.C x)))) = _
    rw [show q₁ (algebraMap L C (algebraMap D L (PowerSeries.C x))) =
      Ideal.Quotient.mk I (algebraMap D L (PowerSeries.C x)) from AdicCompletion.evalOneₐ_of I _]
    change c (b (Ideal.quotEquivOfEq hI (Ideal.Quotient.mk I (algebraMap D L (PowerSeries.C x))))) = _
    rw [Ideal.quotEquivOfEq_mk]
    change c (b (Ideal.Quotient.mk _ (algebraMap (PowerSeries B) L (PowerSeries.C x)))) = _
    rw [hb]
    change algebraMap B W x ⊗ₜ[K] e.symm 1 = _
    rw [map_one]
    rfl
  have hu : IsUnit (q₂ π) := by
    change IsUnit (toDivisionDisc G v w R j (PowerSeries.C π))
    rw [hp]
    exact (IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R)).map
      (algebraMap L C)
  let k : W →+* C := IsLocalization.Away.lift π hu
  have hk (x : B) : k (algebraMap B W x) = q₂ x := IsLocalization.Away.lift_eq π hu x
  let : Algebra W C := k.toAlgebra
  have hq (x : W) : q (k x) = algebraMap W (W ⊗[K] E) x := by
    have he : q.comp k = algebraMap W (W ⊗[K] E) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers π)
      ext x
      exact (congrArg q (hk x)).trans (hq₂ x)
    exact RingHom.congr_fun he x
  have hc : IsAdicComplete J C :=
    rel343_15_completion_span_complete (divisionFactorInv G v w R j)
  have hqker : RingHom.ker q = J := by
    rw [RingHom.ker_comp_of_injective _ b'.injective, hker]
  have hqs : Function.Surjective q := b'.surjective.comp hsur
  let qe := AlgEquiv.ofCommutes
    ((Ideal.quotEquivOfEq hqker.symm).trans (RingHom.quotientKerEquivOfSurjective hqs))
    (R := W) (fun x => hq x)
  have : Algebra.FormallyEtale K E := (Algebra.FormallyEtale.iff_isSeparable K E).2 hsep
  have : Algebra.FormallySmooth W (W ⊗[K] E) := inferInstance
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete qe.symm.toAlgHom
  have hsec (y : W ⊗[K] E) : q (s y) = y := by
    have h := AlgHom.congr_fun hs y
    exact (congrArg qe h).trans (qe.apply_symm_apply y)
  obtain ⟨h, hz, hbase⟩ := rel343_15_regular_expansion C (W ⊗[K] E) z
    (rel343_15_family_factor_regular G hw j R) q hqker s.toRingHom hsec
  let eC := (Algebra.TensorProduct.comm K W E).toRingEquiv
  let eP := RingEquiv.ofBijective (PowerSeries.map eC.toRingHom)
    ⟨PowerSeries.map_injective _ eC.injective, PowerSeries.map_surjective _ eC.surjective⟩
  refine ⟨h.trans eP, ?_, fun x => ?_⟩
  · change PowerSeries.map eC.toRingHom (h z) = _
    rw [hz, PowerSeries.map_X]
  · have hx : s (algebraMap W (W ⊗[K] E) (algebraMap B W x)) = q₂ x :=
      (s.commutes _).trans (hk x)
    change PowerSeries.map eC.toRingHom (h (q₂ x)) = _
    rw [← hx]
    change PowerSeries.map eC.toRingHom (h (s.toRingHom _)) = _
    rw [hbase, PowerSeries.map_C, Algebra.TensorProduct.algebraMap_apply]
    rfl
end Disc

/-- Paper: Complete IV.2.4.1, p. 418. Affine test points over the specified base. -/
@[expose] def strataPoints {B : Type u} [CommRing B] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of B)) (R : Type u) [CommRing R] [Algebra B R] :=
  {p : Spec (CommRingCat.of R) ⟶ X //
    p ≫ π = Spec.map (CommRingCat.ofHom (algebraMap B R))}

/-- Paper: Complete IV.2.4.1, p. 418. A finite type scheme with a specified description
of its points. Naturality is imposed by the scalar extension equations in each application. -/
structure FiniteModel (B : Type u) [CommRing B]
    (P : ∀ R : Type u, [CommRing R] → [Algebra B R] → Type u) where
  X : Scheme.{u}
  π : X ⟶ Spec (CommRingCat.of B)
  ft : LocallyOfFiniteType π
  qc : QuasiCompact π
  pt (R : Type u) [CommRing R] [Algebra B R] : P R ≃ strataPoints π R

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

/-- Paper: Complete IV.2.4.1, p. 418. The sum of the positive root pairings. -/
@[expose] def smithDimension (μ : Fin r → ℤ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (μ i - μ j).toNat

/-- Paper: Complete IV.2.4.1, p. 418. The first differences count the blocks
whose length exceeds b. -/
theorem smithRank_difference (μ : Fin r → ℤ) (N b : ℕ) :
    smithRank μ N b = smithRank μ N (b+1) +
      (Finset.univ.filter fun i => (b : ℤ) < N - μ i).card := by
  unfold smithRank
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

private theorem smithRank_le_of_eq {μ ν : Fin r → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
    (N : ℕ) (a : ∀ i, (μ i).natAbs ≤ N) (b : ∀ i, (ν i).natAbs ≤ N)
    (e : ∀ j ≤ 2*N, smithRank μ N j = smithRank ν N j) (i : Fin r) : μ i ≤ ν i := by
  by_contra! hi
  let k := ((N : ℤ) - μ i).toNat
  have hk : (k : ℤ) = N - μ i := Int.toNat_of_nonneg (by have := a i; omega)
  have hk' : k < 2*N := by have := b i; omega
  have hd := smithRank_difference μ N k
  rw [e _ hk'.le, e _ hk', smithRank_difference ν N k] at hd
  have hs : (Finset.univ.filter fun j => (k : ℤ) < N - μ j) ⊂
      Finset.univ.filter fun j => (k : ℤ) < N - ν j := by
    constructor
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hij : i ≤ j := by
        by_contra! hji
        have := hμ hji.le
        omega
      have := hν hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro h
      have bad := (Finset.mem_filter.mp (h
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩))).2
      omega
  exact (Finset.card_lt_card hs).ne (Nat.add_left_cancel hd).symm

/-- Paper: Complete IV.2.4.1, p. 418. The ranks determine the decreasing type. -/
theorem smithRank_injective {μ ν : Fin r → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
    (N : ℕ) (a : ∀ i, (μ i).natAbs ≤ N) (b : ∀ i, (ν i).natAbs ≤ N)
    (e : ∀ j ≤ 2*N, smithRank μ N j = smithRank ν N j) : μ = ν := by
  funext i
  exact le_antisymm (smithRank_le_of_eq hμ hν N a b e i)
    (smithRank_le_of_eq hν hμ N b a (fun j h => (e j h).symm) i)

/-- Paper: Complete IV.2.4.1, p. 418. The geometric double coset, in arbitrary
fixed integral bases, with negative powers allowed. -/
@[expose] def smithCoset (μ : Fin r → ℤ) (C : Mat (LaurentSeries R) r) : Prop :=
  ∃ A B : GL (Fin r) (PowerSeries R),
    let i := algebraMap (PowerSeries R) (LaurentSeries R)
    C = A.val.map i * Matrix.diagonal (fun j => HahnSeries.single (μ j) 1) * B.val.map i

open SmithAux

section ColumnLattices

private def monomialDiagonalGL (μ : Fin r → ℤ) : GL (Fin r) (LaurentSeries R) where
  val := monomialDiagonal μ
  inv := monomialDiagonal (-μ)
  val_inv := by rw [monomialDiagonal_mul, add_neg_cancel, monomialDiagonal_zero]
  inv_val := by rw [monomialDiagonal_mul, neg_add_cancel, monomialDiagonal_zero]

private theorem smithCoset_monomialDiagonal (μ : Fin r → ℤ) :
    smithCoset μ (monomialDiagonal (R := R) μ) := by
  refine ⟨1, 1, ?_⟩
  simp only [Units.val_one, Matrix.map_one, map_zero, map_one, one_mul, mul_one, monomialDiagonal]

end ColumnLattices

section RankAux

private def smith_coset_rank_equiv (μ : Fin r → ℤ) (N b : ℕ)
    (C : Mat (LaurentSeries R) r) (hc : smithCoset μ C) :
    latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
      ≃ₗ[R] ((i : Fin r) → Fin (((N : ℤ) - μ i - b).toNat) → R) := by
  classical
  let A := hc.choose
  let B := hc.choose_spec.choose
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  have hC : C = A.val.map ι * monomialDiagonal μ * B.val.map ι := hc.choose_spec.choose_spec
  let e := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars
    (PowerSeries R)
  have he : e.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries R) := rfl
  let a : Fin r → ℤ := fun i => b + μ i
  let n : Fin r → ℤ := fun _ => N
  have hU : shiftLattice b (seriesLattice C) =
      (seriesLattice (monomialDiagonal a)).map e.toLinearMap := by
    rw [hC, seriesLattice_mul_right, shiftLattice_seriesLattice, ← mul_assoc,
      monomialDiagonal_const_commute, mul_assoc, monomialDiagonal_mul, seriesLattice_mul_left, he]
    rfl
  have hV : shiftLattice N (seriesLattice 1) =
      (seriesLattice (monomialDiagonal n)).map e.toLinearMap := by
    rw [shiftLattice_seriesLattice, mul_one, he, ← seriesLattice_mul_left,
      ← monomialDiagonal_const_commute, ← one_mul ((monomialDiagonal n : Mat (LaurentSeries R) r)),
      one_mul]
    exact (seriesLattice_mul_right (monomialDiagonal n) A).symm
  have hn (i : Fin r) : n i - a i = (N : ℤ) - μ i - b := by dsimp [a, n]; omega
  rw [hU, hV]
  exact (latticeImage_equiv_map e _ _).symm.trans
    ((latticeImage_diagonal_equiv a n).trans (LinearEquiv.piCongrRight fun i =>
      LinearEquiv.funCongrLeft R R (finCongr (congrArg Int.toNat (hn i))).symm))

end RankAux

variable {E : Type u} [Field E]

section StratumAux

private theorem seriesLattice_diagonal_le_iff (a b : Fin r → ℤ) :
    seriesLattice (R := E) (monomialDiagonal a) ≤ seriesLattice (monomialDiagonal b) ↔
      ∀ i, b i ≤ a i := by
  constructor
  · intro h i
    by_contra! hi
    have hx : (fun j => (monomialDiagonal a : Mat (LaurentSeries E) r) j i) ∈
        seriesLattice (monomialDiagonal a) := Submodule.subset_span (Set.mem_range_self i)
    have hz := (seriesLattice_diagonal_coeff _ _).1 (h hx) i (a i) hi
    rw [monomialDiagonal, Matrix.diagonal_apply_eq, HahnSeries.coeff_single_same] at hz
    exact one_ne_zero hz
  · intro h x hx
    exact (seriesLattice_diagonal_coeff _ _).2 fun i k hk =>
      (seriesLattice_diagonal_coeff _ _).1 hx i k (lt_of_lt_of_le hk (h i))

private theorem smith_coset_interval (μ : Fin r → ℤ) (N : ℕ)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) :
    (shiftLattice N (seriesLattice 1) ≤ seriesLattice C ∧
      seriesLattice C ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) ↔
        ∀ i, (μ i).natAbs ≤ N := by
  obtain ⟨A, B, hC⟩ := hc
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let e := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars (PowerSeries E)
  have he : e.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries E) := rfl
  have hL (d : ℤ) : (seriesLattice (monomialDiagonal (fun _ => d))).map e.toLinearMap =
      (seriesLattice (R := E) (monomialDiagonal (fun _ => d))) := by
    rw [he, seriesLattice_diagonal_standard_map]
  change C = A.val.map ι * monomialDiagonal μ * B.val.map ι at hC
  rw [hC, seriesLattice_mul_right, seriesLattice_mul_left, shiftLattice_standard,
    shiftLattice_standard, ← he, ← hL (N : ℤ), ← hL (-(N : ℤ)),
    Submodule.map_le_map_iff_of_injective e.injective,
    Submodule.map_le_map_iff_of_injective e.injective, seriesLattice_diagonal_le_iff,
    seriesLattice_diagonal_le_iff]
  constructor
  · rintro ⟨hl, hh⟩ i
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact abs_le.2 ⟨hh i, hl i⟩
  · intro h
    have hh (i) := abs_le.1 (show |μ i| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h i)
    exact ⟨fun i => (hh i).2, fun i => (hh i).1⟩

private theorem smith_coset_rank_data (μ : Fin r → ℤ) (N b : ℕ) (C : Mat (LaurentSeries E) r)
    (hc : smithCoset μ C) :
    let I := latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
    Module.Finite E I ∧ Module.finrank E I = smithRank μ N b := by
  dsimp only
  let e := smith_coset_rank_equiv μ N b C hc
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smithRank]

private theorem latticeImage_finite_congr {U V U' V' : Lat E r}
    (hu : U = U') (hv : V = V') (h : Module.Finite E (latticeImage U' V')) :
    Module.Finite E (latticeImage U V) := by
  subst U' V'
  exact h

private theorem rankAtStalk_field_apply (M : Type u) [AddCommGroup M] [Module E M]
    (p : PrimeSpectrum E) : Module.rankAtStalk (R := E) M p = Module.finrank E M :=
  congrFun Module.rankAtStalk_eq_finrank_of_free p

private theorem smith_stratum_of_coset (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) :
    smithStratum μ N (seriesLattice 1) (seriesLattice C) := by
  obtain ⟨hl, hu⟩ := (smith_coset_interval μ N C hc).2 h
  let U := seriesLattice C
  let L := shiftLattice N (seriesLattice (R := E) (1 : Mat (LaurentSeries E) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := E) (1 : Mat (LaurentSeries E) r))
  let W := latticeImage H L
  have hf : Module.Finite E W := by
    refine latticeImage_finite_congr (shiftLattice_standard _) (shiftLattice_standard _) ?_
    let e := latticeImage_diagonal_equiv (R := E) (fun _ : Fin r => -(N : ℤ)) (fun _ => N)
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hfinite : Module.Finite E (latticeImage H U) := by
    let VL := Submodule.span E (L : Set (Fin r → LaurentSeries E))
    let VU := Submodule.span E (U : Set (Fin r → LaurentSeries E))
    let VH := Submodule.span E (H : Set (Fin r → LaurentSeries E))
    have hle : VL ≤ VU := Submodule.span_mono hl
    have he : (VH.map VL.mkQ).map (Submodule.factor hle) = VH.map VU.mkQ := by
      rw [← Submodule.map_comp]
      rfl
    let : Module.Finite E (VH.map VL.mkQ) := hf
    exact (congrArg (fun P : Submodule E _ => Module.Finite E P) he).mp (Module.Finite.map _ _)
  have hfinite' : Module.Finite E (latticeImage U L) := by
    apply latticeImage_finite_congr (V' := L) ?_ rfl (smith_coset_rank_data μ N 0 C hc).1
    rw [Nat.cast_zero, shiftLattice_seriesLattice, show monomialDiagonal (fun _ : Fin r => 0) =
      (1 : Mat (LaurentSeries E) r) from monomialDiagonal_zero, one_mul]
  refine ⟨⟨hl, hu, hfinite', inferInstance, hfinite, inferInstance⟩, ?_⟩
  intro b _
  let I := latticeImage (shiftLattice b U) L
  have hi : I ≤ W :=
    Submodule.map_mono (Submodule.span_mono ((shiftLattice_nat_le b U).trans hu))
  have hmap : (I.comap W.subtype).map W.subtype = I := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hi]
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl (I.comap W.subtype)
  refine ⟨⟨J.map W.subtype, ?_, ?_⟩, ?_⟩
  · change I ⊓ J.map W.subtype = ⊥
    rw [← hmap, ← Submodule.map_inf _ Subtype.coe_injective, hJ.inf_eq_bot, Submodule.map_bot]
  · change I ⊔ J.map W.subtype = W
    rw [← hmap, ← Submodule.map_sup, hJ.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · intro p
    exact (rankAtStalk_field_apply _ p).trans (smith_coset_rank_data μ N b C hc).2

end StratumAux

section ShtukaBasisAux

private def basisChangeGL {O : Type u} {V : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    (a b : Module.Basis (Fin r) O V) : GL (Fin r) O where
  val := a.toMatrix b
  inv := b.toMatrix a
  val_inv := a.toMatrix_mul_toMatrix_flip b
  inv_val := b.toMatrix_mul_toMatrix_flip a

end ShtukaBasisAux

section IntegralSmith

open Module Submodule

private theorem seriesColumns_basis (C : GL (Fin r) (LaurentSeries E)) :
    ∃ b : Basis (Fin r) (LaurentSeries E) (Fin r → LaurentSeries E),
      (fun j i => C.val i j) = b := by
  refine ⟨(Pi.basisFun (LaurentSeries E) (Fin r)).map C.toLin.toLinearEquiv, ?_⟩
  funext j
  simp only [Basis.map_apply, Pi.basisFun_apply]
  exact (Matrix.mulVec_single_one C.val j).symm

private theorem seriesLattice_basis (C : GL (Fin r) (LaurentSeries E)) :
    ∃ b : Basis (Fin r) (PowerSeries E) (seriesLattice C.val),
      ∀ j, (b j : Fin r → LaurentSeries E) = (fun j i => C.val i j) j := by
  obtain ⟨b, hb⟩ := seriesColumns_basis C
  rw [seriesLattice, hb]
  exact ⟨b.restrictScalars (PowerSeries E), b.restrictScalars_apply _⟩

private def latticeColumns {U : Lat E r} (b : Basis (Fin r) (PowerSeries E) U) :
    Mat (LaurentSeries E) r := fun i j => (b j : Fin r → LaurentSeries E) i

private theorem latticeColumns_mul {U : Lat E r} (a b : Basis (Fin r) (PowerSeries E) U) :
    latticeColumns a * (basisChangeGL a b).val.map
      (algebraMap (PowerSeries E) (LaurentSeries E)) = latticeColumns b := by
  refine Matrix.ext fun i j => ?_
  have h := congrArg (fun x : U => (x : Fin r → LaurentSeries E) i)
    (a.sum_toMatrix_smul_self b j)
  simpa only [Matrix.mul_apply, Matrix.map_apply, latticeColumns, basisChangeGL,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply, mul_comm] using h

-- Apply Smith normal form inside the upper lattice, absorbing units into its basis.
private theorem integralSmithBases {U T : Lat E r} (h : U ≤ T)
    (a : Basis (Fin r) (PowerSeries E) U) (b : Basis (Fin r) (PowerSeries E) T) :
    ∃ (m : Fin r → ℕ) (c : Basis (Fin r) (PowerSeries E) U)
      (d : Basis (Fin r) (PowerSeries E) T), Antitone m ∧
      ∀ i, (c i : Fin r → LaurentSeries E) = (PowerSeries.X : PowerSeries E) ^ m i •
        (d i : Fin r → LaurentSeries E) := by
  let e := comapSubtypeEquivOfLe h
  have hr : finrank (PowerSeries E) (U.comap T.subtype) = finrank (PowerSeries E) T := by
    rw [e.finrank_eq, finrank_eq_card_basis a, finrank_eq_card_basis b]
  obtain ⟨d, t, c, hc⟩ := exists_smith_normal_form_of_rank_eq b hr
  have ht (i : Fin r) : t i ≠ 0 := by
    intro hi
    apply c.ne_zero i
    have h0 : (c i : T) = 0 := by rw [hc, hi, zero_smul]
    exact Subtype.coe_injective h0
  choose n u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (ht i) PowerSeries.irreducible_X
  let σ := Tuple.sort n
  let τ := Fin.revPerm.trans σ
  refine ⟨n ∘ τ, (c.map e).reindex τ.symm, (d.unitsSMul u).reindex τ.symm,
    fun i j hij => Tuple.monotone_sort n (Fin.rev_le_rev.mpr hij), fun i => ?_⟩
  simp only [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply, Function.comp_apply]
  have he (x : U.comap T.subtype) :
      (e x : Fin r → LaurentSeries E) = ((x : T) : Fin r → LaurentSeries E) := rfl
  rw [he, hc, hu, Basis.unitsSMul_apply, Units.smul_def, mul_smul,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    smul_comm]

private theorem smith_coset_exists (C : GL (Fin r) (LaurentSeries E)) (N : ℕ)
    (h : seriesLattice C.val ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    ∃ μ : Fin r → ℤ, Antitone μ ∧ smithCoset μ C.val := by
  rw [shiftLattice_standard] at h
  let T := monomialDiagonalGL (R := E) (fun _ : Fin r => -(N : ℤ))
  obtain ⟨a, ha⟩ := seriesLattice_basis C
  obtain ⟨b, hb⟩ := seriesLattice_basis T
  obtain ⟨m, c, d, hm, hc⟩ := integralSmithBases (T := seriesLattice T.val) h a b
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let l : Fin r → ℤ := fun _ => -(N : ℤ)
  let k : Fin r → ℤ := fun i => m i
  have hC : C.val = latticeColumns a := Matrix.ext fun i j => (congrFun (ha j) i).symm
  have hT : latticeColumns b = monomialDiagonal l := Matrix.ext fun i j => congrFun (hb j) i
  have hd : latticeColumns c = latticeColumns d * monomialDiagonal k := by
    refine Matrix.ext fun i j => ?_
    simp only [latticeColumns, hc, Pi.smul_apply, Algebra.smul_def, map_pow,
      monomialDiagonal, Matrix.mul_diagonal, k, RatFunc.single_one_eq_pow]
    rw [LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries E → LaurentSeries E) =
      HahnSeries.ofPowerSeries ℤ E from rfl, PowerSeries.coe_X, mul_comm]
  refine ⟨l + k, fun i j hij => add_le_add le_rfl (Int.ofNat_le.mpr (hm hij)),
    basisChangeGL b d, basisChangeGL c a, ?_⟩
  change C.val = (basisChangeGL b d).val.map ι * monomialDiagonal (l + k) *
    (basisChangeGL c a).val.map ι
  refine hC.trans ?_
  rw [← latticeColumns_mul c a, hd, ← latticeColumns_mul b d, hT,
    monomialDiagonal_const_commute (-(N : ℤ)), mul_assoc _ (monomialDiagonal l), monomialDiagonal_mul]

end IntegralSmith

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. Elementary divisors and the
finite test for the double coset, in both directions. -/
theorem smith_iff (μ : Fin r → ℤ) (hμ : Antitone μ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : GL (Fin r) (LaurentSeries E)) :
    smithCoset μ C.val ↔ smithStratum μ N (seriesLattice 1) (seriesLattice C.val) := by
  refine ⟨smith_stratum_of_coset μ N h C.val, ?_⟩
  intro hs
  obtain ⟨ν, hν, hc⟩ := smith_coset_exists C N hs.1.2.1
  have hn := (smith_coset_interval ν N C.val hc).1 ⟨hs.1.1, hs.1.2.1⟩
  have htypes : μ = ν := smithRank_injective hμ hν N h hn fun b hb => by
    let p : PrimeSpectrum E := ⟨⊥, inferInstance⟩
    exact ((hs.2 b hb).2 p).symm.trans
      ((rankAtStalk_field_apply _ p).trans (smith_coset_rank_data ν N b _ hc).2)
  exact htypes.symm ▸ hc

section ShtukaComparison

open Module

variable {O K : Type u} {V W : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
  [AddCommGroup W] [Module O W] [Module K W] [IsScalarTower O K W]
  {U : Submodule O V} {T : Submodule O W} [U.IsFullLattice K] [T.IsFullLattice K]

private theorem extendedBasisChange (a b : Basis (Fin r) O U) :
    (a.extendOfIsFullLattice K).toMatrix (b.extendOfIsFullLattice K) =
      (basisChangeGL a b).val.map (algebraMap O K) := by
  refine Matrix.ext fun i j => ?_
  rw [Basis.toMatrix_apply, Basis.extendOfIsFullLattice_apply,
    Basis.extendOfIsFullLattice_repr_coe]
  rfl

private theorem diagonalInLatticeBases (a a' : Basis (Fin r) O U) (b b' : Basis (Fin r) O T)
    (g : V →ₗ[K] W) (z : Kˣ) (μ : Fin r → ℤ)
    (hg : ∀ i, g (a' i : V) = (z ^ μ i : Kˣ) • (b' i : W)) :
    LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) g =
      (basisChangeGL b b').val.map (algebraMap O K) *
        Matrix.diagonal (fun i => (z ^ μ i : Kˣ).val) *
        (basisChangeGL a' a).val.map (algebraMap O K) := by
  rw [← extendedBasisChange, ← extendedBasisChange,
    ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (a.extendOfIsFullLattice K) (a'.extendOfIsFullLattice K)
      (b.extendOfIsFullLattice K) (b'.extendOfIsFullLattice K) g]
  congr 2
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix_apply, Basis.extendOfIsFullLattice_apply, hg, Units.smul_def,
    ← Basis.extendOfIsFullLattice_apply K b' j, map_smul, Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases h : i = j
  · subst i
    rw [Finsupp.single_eq_same, Matrix.diagonal_apply_eq]
  · rw [Finsupp.single_eq_of_ne h, Matrix.diagonal_apply_ne _ h]

private theorem mapDiagonalCoset [IsFractionRing O K] (e : O ≃+* PowerSeries E)
    (z : Kˣ) (t : O) (hz : z.val = algebraMap O K t) (ht : e t = PowerSeries.X)
    (μ : Fin r → ℤ) (A B : GL (Fin r) O) :
    let f : K ≃+* LaurentSeries E := IsFractionRing.ringEquivOfRingEquiv e
    smithCoset μ (((A.val.map (algebraMap O K)) *
      Matrix.diagonal (fun i => (z ^ μ i : Kˣ).val) * B.val.map (algebraMap O K)).map f) := by
  let f : K ≃+* LaurentSeries E := IsFractionRing.ringEquivOfRingEquiv e
  let i := algebraMap (PowerSeries E) (LaurentSeries E)
  let G := Matrix.GeneralLinearGroup.map (n := Fin r) e.toRingHom
  have hf (x : O) : f (algebraMap O K x) = i (e x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e x
  have hG (P : GL (Fin r) O) :
      (P.val.map (algebraMap O K)).map f = (G P).val.map i :=
    Matrix.ext fun j k => hf _
  have hd : (Matrix.diagonal (fun j => (z ^ μ j : Kˣ).val)).map f =
      (monomialDiagonal μ : Mat (LaurentSeries E) r) := by
    rw [Matrix.diagonal_map (map_zero f)]
    apply congrArg Matrix.diagonal
    funext j
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hz, hf, ht, RatFunc.single_zpow]
    exact congrArg (fun x : LaurentSeries E => x ^ μ j) PowerSeries.coe_X
  have hmul (P Q : Mat K r) : (P * Q).map f = P.map f * Q.map f :=
    (RingHom.mapMatrix f.toRingHom).map_mul P Q
  refine ⟨G A, G B, ?_⟩
  dsimp only
  rw [hmul, hmul, hG, hG, hd]
  rfl

end ShtukaComparison

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. The comparison in the
two given bases, expanded in z, lies in the coset for the Hodge type of IV.2.3.1. -/
theorem smith_shtuka {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (a : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j+1)) (frobAmbientLattice X hw j))
    (b : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j+1)) (ambientLattice X v w (j+1))) :
    letI := divisionDisc_isDomain G hw (j+1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j+1)
    letI := puncturedDivisionDiscField G hw (j+1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j+1)
    letI := frobAmbientLattice_isFullLattice X hw j
    letI := ambientLattice_isFullLattice X hw (j+1)
    let O := DivisionDisc G v w (𝓞 F) (j+1)
    let K := PuncturedDivisionDisc G v w (𝓞 F) (j+1)
    let E := IsLocalRing.ResidueField O
    let M := LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
      (X.edge v w hw j).toLinearMap
    ∃ (e : O ≃+* PowerSeries E) (f : K ≃+* LaurentSeries E),
      e (divisionFactorDisc G v w (𝓞 F) (j+1)) = PowerSeries.X ∧
      (∀ x : O, f (algebraMap O K x) = (e x : LaurentSeries E)) ∧
      smithCoset (hodgeType X hw j) (M.map f) := by
  have := divisionDisc_isDomain G hw (j + 1)
  have := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  have := frobAmbientLattice_isFullLattice X hw j
  have := ambientLattice_isFullLattice X hw (j + 1)
  let O := DivisionDisc G v w (𝓞 F) (j+1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j+1)
  let t := divisionFactorDisc G v w (𝓞 F) (j+1)
  let z : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K) t).unit
  obtain ⟨e, he, _⟩ := divisionDisc_expansion G hw (j+1)
  let f : K ≃+* LaurentSeries (IsLocalRing.ResidueField O) :=
    IsFractionRing.ringEquivOfRingEquiv e
  refine ⟨e, f, he, IsFractionRing.ringEquivOfRingEquiv_algebraMap e, ?_⟩
  obtain ⟨_, a', b', hab⟩ := hodgeType_spec X hw j
  have h := diagonalInLatticeBases (U := frobAmbientLattice X hw j)
    (T := ambientLattice X v w (j+1)) (K := K) a a' b b' (X.edge v w hw j).toLinearMap z
    (hodgeType X hw j) hab
  exact (congrArg (fun P => smithCoset (hodgeType X hw j) (Matrix.map P f)) h).mpr
    (mapDiagonalCoset e z t (IsUnit.unit_spec _) he _ _ _)

/-- Paper: Complete (IV.2.4.1.1), p. 418. Ranks of the powers of z. -/
theorem smith_ranks (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) (b : ℕ) :
    let I := latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
    Module.Finite E I ∧ Module.finrank E I = smithRank μ N b := by
  -- The coefficient interval formula holds even outside the bounded window.
  have _ := h
  exact smith_coset_rank_data μ N b C hc

section StabilizerBounds

private theorem smith_difference_lt_jet {μ : Fin r → ℤ} {N m : ℕ}
    (h : ∀ i, (μ i).natAbs ≤ N) (hm : 2*N < m) (i j : Fin r) :
    (μ i - μ j).toNat < m := by
  have hi := (abs_le.mp (show |μ i| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h i)).2
  have hj := (abs_le.mp (show |μ j| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h j)).1
  omega

private theorem integralConjugate_det (A : GL (Fin r) (PowerSeries R))
    (P : Mat (PowerSeries R) r) (T D : Mat (LaurentSeries R) r) (hTD : T * D = 1)
    (hmap : P.map (algebraMap _ (LaurentSeries R)) =
      T * (A.val.map (algebraMap _ (LaurentSeries R)) * D)) : P.det = A.val.det := by
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R))
  calc
    ι P.det = (P.map ι).det := ι.map_det P
    _ = (T * (A.val.map ι * D)).det := congrArg Matrix.det hmap
    _ = (T * D).det * (A.val.map ι).det := by
      simp only [Matrix.det_mul]
      ring
    _ = ι A.val.det := by
      rw [hTD, Matrix.det_one, one_mul]
      exact (ι.map_det A.val).symm

private theorem family_stabilizer (μ : Fin r → ℤ) (N m : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (hm : 2*N < m) (A : GL (Fin r) (PowerSeries R)) :
    let D : Mat (LaurentSeries R) r := Matrix.diagonal (fun i => HahnSeries.single (μ i) 1)
    seriesLattice (A.val.map (algebraMap _ (LaurentSeries R)) * D) = seriesLattice D ↔
      ∀ i j, (PowerSeries.X ^ (μ i - μ j).toNat : PowerSeries R) ∣ A.val i j ∧
        (μ i - μ j).toNat < m := by
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  let D : Mat (LaurentSeries R) r := monomialDiagonal μ
  let T : Mat (LaurentSeries R) r := monomialDiagonal (-μ)
  let M := A.val.map ι * D
  have hTD : T * D = 1 := by rw [show T * D = _ from monomialDiagonal_mul _ _,
    neg_add_cancel, monomialDiagonal_zero]
  have hDT : D * T = 1 := by rw [show D * T = _ from monomialDiagonal_mul _ _,
    add_neg_cancel, monomialDiagonal_zero]
  have hTM (i j) : (T * M) i j =
      HahnSeries.single (-(μ i - μ j)) 1 * ι (A.val i j) := by
    simp only [T, M, D, monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.map_apply, Pi.neg_apply]
    rw [mul_comm (ι (A.val i j)), ← mul_assoc, monomial_add, neg_sub, sub_eq_add_neg, add_comm]
  change seriesLattice M = seriesLattice D ↔ _
  have hreduce : seriesLattice M = seriesLattice D ↔ seriesLattice (T * M) = seriesLattice 1 := by
    constructor
    · intro e
      rw [seriesLattice_mul_left, e, ← seriesLattice_mul_left, hTD]
    · intro e
      rw [← one_mul M, ← hDT, mul_assoc, seriesLattice_mul_left D, e,
        ← seriesLattice_mul_left, mul_one]
  rw [hreduce]
  constructor
  · intro e i j
    have hcol : (fun i => (T * M) i j) ∈ seriesLattice (T * M) :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [e, ← monomialDiagonal_zero] at hcol
    obtain ⟨p, hp⟩ := (seriesLattice_diagonal_mem _ _).1 hcol i
    rw [Pi.zero_apply, HahnSeries.single_zero_one, one_mul, hTM] at hp
    exact ⟨(shifted_powerSeries_iff_dvd _ _).1 ⟨p, hp⟩, smith_difference_lt_jet h hm i j⟩
  · intro hs
    choose p hp using fun i j => (shifted_powerSeries_iff_dvd _ _).2 (hs i j).1
    let P : Mat (PowerSeries R) r := p
    have hmap : P.map ι = T * M := Matrix.ext fun i j => (hp i j).trans (hTM i j).symm
    have hdet := integralConjugate_det A P T D hTD hmap
    let B : GL (Fin r) (PowerSeries R) :=
      Matrix.GeneralLinearGroup.mk'' P (by rw [hdet]; exact Matrix.isUnits_det_units A)
    rw [← hmap, ← one_mul (P.map ι)]
    exact seriesLattice_mul_right 1 B

end StabilizerBounds

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Stabilizer preimage in the
positive loop group. For m > 2N these linear conditions factor through m-jets. -/
theorem smith_stabilizer (μ : Fin r → ℤ) (N m : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (hm : 2*N < m) (A : GL (Fin r) (PowerSeries E)) :
    let D : Mat (LaurentSeries E) r := Matrix.diagonal (fun i => HahnSeries.single (μ i) 1)
    seriesLattice (A.val.map (algebraMap _ (LaurentSeries E)) * D) = seriesLattice D ↔
      ∀ i j, (PowerSeries.X ^ (μ i - μ j).toNat : PowerSeries E) ∣ A.val i j ∧
        (μ i - μ j).toNat < m := by
  exact family_stabilizer μ N m h hm A

section FrameJets

private theorem exists_frameJet_lift (A : ℕ → GL (Fin r) (PowerSeries R))
    (hcompat : ∀ {n m : ℕ}, n ≤ m → frameJet (n+1) (A m) = frameJet (n+1) (A n)) :
    ∃ B : GL (Fin r) (PowerSeries R), ∀ m, frameJet (m+1) B = frameJet (m+1) (A m) := by
  let P : Mat (PowerSeries R) r :=
    fun i j => PowerSeries.mk fun k => PowerSeries.coeff k ((A k).val i j)
  have hP (m i j k) (hk : k < m+1) :
      PowerSeries.coeff k (P i j) = PowerSeries.coeff k ((A m).val i j) :=
    (PowerSeries.coeff_mk _ _).trans
      ((frameJet_coeff_iff _ _ _).1 (hcompat (by omega : k ≤ m)) i j k (Nat.lt_succ_self k)).symm
  let B : GL (Fin r) (PowerSeries R) := Matrix.GeneralLinearGroup.mk'' P (by
    have hconst : P.map PowerSeries.constantCoeff = (A 0).val.map PowerSeries.constantCoeff :=
      Matrix.ext fun i j => by
        simpa only [Matrix.map_apply, PowerSeries.coeff_zero_eq_constantCoeff] using
          hP 0 i j 0 Nat.zero_lt_one
    apply PowerSeries.isUnit_iff_constantCoeff.2
    rw [PowerSeries.constantCoeff.map_det P]
    change (IsUnit (P.map PowerSeries.constantCoeff).det)
    rw [hconst]
    exact (PowerSeries.constantCoeff.map_det (A 0).val) ▸
      PowerSeries.isUnit_iff_constantCoeff.1 (Matrix.isUnits_det_units (A 0)))
  exact ⟨B, fun m => (frameJet_coeff_iff _ _ _).2 (hP m)⟩

end FrameJets

section BoundedLatticeBasis

private theorem seriesLattice_isFullLattice (C : GL (Fin r) (LaurentSeries E)) :
    (seriesLattice C.val).IsFullLattice (LaurentSeries E) := by
  obtain ⟨b, hb⟩ := seriesColumns_basis C
  rw [seriesLattice, hb]
  infer_instance

private theorem boundedLattice_has_columns (N : ℕ) (U : Lat E r)
    (hl : shiftLattice N (seriesLattice 1) ≤ U)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    ∃ C : GL (Fin r) (LaurentSeries E), seriesLattice C.val = U := by
  rw [shiftLattice_standard] at hl hu
  let A := monomialDiagonalGL (R := E) (fun _ : Fin r => -(N : ℤ))
  have hA := seriesLattice_isFullLattice A
  have := Submodule.IsLattice.finite (LaurentSeries E) (seriesLattice A.val)
  have hu' : U ≤ seriesLattice A.val := hu
  have hfin : Module.Finite (PowerSeries E) U :=
    Module.Finite.of_injective (Submodule.inclusion hu') (Submodule.inclusion_injective hu')
  let B := monomialDiagonalGL (R := E) (fun _ : Fin r => (N : ℤ))
  have hB := seriesLattice_isFullLattice B
  have hl' : seriesLattice B.val ≤ U := hl
  have := Submodule.IsFullLattice.of_le_of_fg (LaurentSeries E) hl' (Module.Finite.iff_fg.1 hfin)
  have := Submodule.IsLattice.free (LaurentSeries E) U
  have hr : Module.finrank (PowerSeries E) U = r :=
    (Submodule.IsFullLattice.finrank_eq (LaurentSeries E) U).trans
      ((Module.finrank_pi _).trans (Fintype.card_fin r))
  let b := Module.finBasisOfFinrankEq (PowerSeries E) U hr
  let b' := b.extendOfIsFullLattice (LaurentSeries E)
  let C := basisChangeGL (Pi.basisFun (LaurentSeries E) (Fin r)) b'
  refine ⟨C, ?_⟩
  have he : (fun j i => C.val i j) = U.subtype ∘ b := by
    funext j i
    simpa only [C, basisChangeGL, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
      Function.comp_apply, Submodule.subtype_apply] using
        congrFun (Module.Basis.extendOfIsFullLattice_apply (LaurentSeries E) b j) i
  rw [seriesLattice, he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

end BoundedLatticeBasis

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Transitivity, independent
of the lift of the jet. -/
theorem smith_jet_transitive (μ : Fin r → ℤ) (hμ : Antitone μ) (N m : ℕ)
    (h : ∀ i, (μ i).natAbs ≤ N) (hm : 2*N < m)
    (U : Lat E r) (hU : smithStratum μ N (seriesLattice 1) U) :
    ∃ A : GL (Fin r) (PowerSeries E), ∀ B : GL (Fin r) (PowerSeries E),
      (∀ i j, PowerSeries.X ^ m ∣ B.val i j - A.val i j) →
      seriesLattice (B.val.map (algebraMap _ (LaurentSeries E)) *
        Matrix.diagonal (fun i => HahnSeries.single (μ i) 1)) = U := by
  obtain ⟨C, hC⟩ := boundedLattice_has_columns N U hU.1.1 hU.1.2.1
  have hc : smithCoset μ C.val := (smith_iff μ hμ N h C).2 (hC.symm ▸ hU)
  obtain ⟨A, A', hA⟩ := hc
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let D : Mat (LaurentSeries E) r := monomialDiagonal μ
  have hU' : seriesLattice (A.val.map ι * D) = U := by
    change C.val = A.val.map ι * D * A'.val.map ι at hA
    rw [← hC, hA, seriesLattice_mul_right]
  refine ⟨A, fun B hB => ?_⟩
  let P := A⁻¹ * B
  have hj : frameJet m B = frameJet m A := (frameJet_eq_iff _ _ _).2 hB
  have hp : frameJet m P = frameJet m 1 := by
    rw [show P = A⁻¹ * B from rfl, map_mul, map_inv, hj, inv_mul_cancel, map_one]
  have hP : seriesLattice (P.val.map ι * D) = seriesLattice D := by
    apply (smith_stabilizer μ N m h hm P).2
    intro i j
    have hh := (frameJet_eq_iff _ _ _).1 hp i j
    have hb := smith_difference_lt_jet h hm i j
    refine ⟨?_, hb⟩
    have hpow := pow_dvd_pow (PowerSeries.X : PowerSeries E) hb.le
    have he : (PowerSeries.X ^ (μ i - μ j).toNat : PowerSeries E) ∣ (1 : Mat (PowerSeries E) r) i j := by
      by_cases he : i = j
      · subst j
        simp only [sub_self, Int.toNat_zero, pow_zero, one_dvd]
      · rw [Matrix.one_apply_ne he]
        exact dvd_zero _
    rw [← sub_add_cancel (P.val i j) ((1 : Mat (PowerSeries E) r) i j)]
    exact dvd_add (hpow.trans hh) he
  have hmapped : B.val.map ι = A.val.map ι * P.val.map ι := by
    have e : B = A * P := (mul_inv_cancel_left A B).symm
    exact congrArg (fun V : GL (Fin r) (PowerSeries E) => V.val.map ι) e |>.trans
      ((RingHom.mapMatrix ι).map_mul A.val P.val)
  change seriesLattice (B.val.map ι * D) = U
  rw [hmapped, mul_assoc, seriesLattice_mul_left, hP, ← seriesLattice_mul_left, hU']

/-- Paper: Complete IV.2.4.1, p. 418. The finite Grassmannian of summands,
allowing all ranks (a finite disjoint union). -/
structure SummandModel (B : Type u) [CommRing B] (ι : Type) [Fintype ι] extends
    FiniteModel B (fun R _ _ => {U : Submodule R (ι → R) // ∃ V, IsCompl U V}) where
  natural {R S : Type u} [CommRing R] [Algebra B R] [CommRing S] [Algebra B S]
    (f : R →ₐ[B] S) (x : {U : Submodule R (ι → R) // ∃ V, IsCompl U V})
    (y : {U : Submodule S (ι → S) // ∃ V, IsCompl U V}) :
    (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
      y.val = Submodule.span S ((fun z i => f (z i)) '' (x.val : Set (ι → R)))

section SmithGeometry

variable {k : Type u} [Field k]

/-- Paper: Complete IV.2.4.1, p. 418. The ambient finite disjoint union of Grassmannians
represents direct summands with locally varying rank, including disconnected affine tests. -/
private theorem summand_model_exists (k : Type u) [Field k] (ι : Type) [Fintype ι] :
    Nonempty (SummandModel k ι) := by
  obtain ⟨X,π,pt,hft,hqc,hn⟩ := Grass.represent k ι
  exact ⟨⟨⟨X,π,hft,hqc,pt⟩,fun f x y => hn _ _ f x y⟩⟩

/-- Paper: Complete (IV.2.4.1.1), p. 418. On the ambient Grassmannian impose stability
under the shift and the exact ranks of its powers. At rank d the minors of size d
must generate the unit ideal and those of size d+1 must vanish in the test ring,
including when that ring has nilpotents. -/
private theorem shift_rank_immersion (N : ℕ) (d : ℕ → ℕ)
    (G : SummandModel k (Fin (2*N) × Fin r)) :
    ∃ (X : Scheme.{u}) (i : X ⟶ G.X), IsImmersion i ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] y,
      (∃ a : Spec (.of R) ⟶ X, a ≫ i = (G.pt R y).val) ↔
        y.val ≤ y.val.comap (windowShift N 1) ∧
        ∀ b ≤ 2*N, let V := y.val.map (windowShift N b)
          (∃ J, IsCompl V J) ∧
          ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p = d b := by
  let W (R : CommRingCat.{u}) (a : Spec R ⟶ G.X) :=
    let _ : Algebra k R := (Spec.preimage (a ≫ G.π)).hom.toAlgebra
    (G.pt R).symm ⟨a,by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hw (R : CommRingCat.{u}) [h : Algebra k R] (a : Spec R ⟶ G.X)
      (ha : a ≫ G.π = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
      (G.pt R (W R a)).val = a := by
    have e : (Spec.preimage (a ≫ G.π)).hom.toAlgebra = h := by
      rw [ha, Spec.preimage_map, CommRingCat.hom_ofHom, toAlgebra_algebraMap]
    subst h
    let _ : Algebra k R := (Spec.preimage (a ≫ G.π)).hom.toAlgebra
    exact congrArg Subtype.val ((G.pt R).apply_symm_apply ⟨a,ha⟩)
  have hn (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ G.X) :
      (W S (Spec.map f ≫ a)).val =
      Submodule.span S ((fun x i => f.hom (x i)) '' ((W R a).val : Set (Fin (2*N) × Fin r → R))) := by
    obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ G.π)
    let _ : Algebra k R := g.hom.toAlgebra
    let _ : Algebra k S := (f.hom.comp g.hom).toAlgebra
    let u : R →ₐ[k] S := { f.hom with commutes' := fun _ => rfl }
    apply (G.natural u (W R a) (W S (Spec.map f ≫ a))).mp
    rw [hw S, hw R, show CommRingCat.ofHom u.toRingHom = f from CommRingCat.ofHom_hom f]
    · rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hg]
    · rw [Category.assoc, ← hg, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom]
  obtain ⟨Z,i,hi,he⟩ := shift_locus N r d (fun R a => (W R a).val)
    (fun R a => (W R a).property) hn
  refine ⟨Z,i,hi,fun R _ _ y => ?_⟩
  have e : W (.of R) (G.pt R y).val = y := (G.pt R).injective
    (Subtype.ext (hw (.of R) _ (G.pt R y).property))
  rw [he,e]

private theorem window_model (μ : Fin r → ℤ) (N : ℕ)
    (G : SummandModel k (Fin (2*N) × Fin r)) :
    ∃ (Y : FiniteModel k (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
      (i : Y.X ⟶ G.X), i ≫ G.π = Y.π ∧ IsImmersion i ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] x,
        ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = smithWindow N x.val := by
  obtain ⟨X,i,hi,ht⟩ := shift_rank_immersion N (smithRank μ N) G
  let π := i ≫ G.π
  let P (R : Type u) [CommRing R] := {U : Lat R r // smithStratum μ N (seriesLattice 1) U}
  have lift (R : Type u) [CommRing R] [Algebra k R] (x : P R) :
      ∃ a : strataPoints π R, ∃ y, (G.pt R y).val = a.val ≫ i ∧
        y.val = smithWindow N x.val := by
    let w := window_points_equiv μ N x
    have hc := (w.property.2 0 (Nat.zero_le _)).1
    rw [windowShift_zero, Submodule.map_id] at hc
    obtain ⟨a,ha⟩ := (ht R ⟨_,hc⟩).mpr w.property
    refine ⟨⟨a, ?_⟩, ⟨_,hc⟩, ha.symm, window_points_val μ N x⟩
    rw [show π = i ≫ G.π from rfl, ← Category.assoc, ha]
    exact (G.pt R _).property
  let a (R : Type u) [CommRing R] [Algebra k R] (x : P R) := (lift R x).choose
  have bij (R : Type u) [CommRing R] [Algebra k R] : Function.Bijective (a R) := by
    constructor
    · intro x z he
      obtain ⟨y,hy,hy'⟩ := (lift R x).choose_spec
      obtain ⟨t,ht,ht'⟩ := (lift R z).choose_spec
      have e : y = t := (G.pt R).injective (Subtype.ext
        (hy.trans ((congrArg (fun p : strataPoints π R => p.val ≫ i) he).trans ht.symm)))
      apply (window_points_equiv μ N).injective
      exact Subtype.ext (by rw [window_points_val, window_points_val, ← hy', ← ht', e])
    · intro b
      let c : strataPoints G.π R := ⟨b.val ≫ i, (Category.assoc ..).trans b.property⟩
      let y := (G.pt R).symm c
      have hy : (G.pt R y).val = b.val ≫ i := congrArg Subtype.val ((G.pt R).apply_symm_apply c)
      have hw := (ht R y).mp ⟨b.val, hy.symm⟩
      obtain ⟨x,hx⟩ := (window_points_equiv μ N).surjective ⟨y.val,hw⟩
      obtain ⟨z,hz,hz'⟩ := (lift R x).choose_spec
      have he : z = y := Subtype.ext (hz'.trans
        ((window_points_val μ N x).symm.trans (congrArg Subtype.val hx)))
      refine ⟨x, Subtype.ext ((cancel_mono i).mp ?_)⟩
      rw [he] at hz
      exact hz.symm.trans hy
  have := G.ft
  have := G.qc
  have : AlgebraicGeometry.IsNoetherian G.X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian G.π,
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace G.π }
  have : TopologicalSpace.NoetherianSpace X := i.isEmbedding.isInducing.noetherianSpace
  let Y : FiniteModel k (fun R _ _ => P R) :=
    ⟨X,π,inferInstanceAs (LocallyOfFiniteType (i ≫ G.π)),inferInstanceAs (QuasiCompact (i ≫ G.π)),
      fun R _ _ => Equiv.ofBijective (a R) (bij R)⟩
  exact ⟨Y,i,rfl,hi,fun R _ _ x => (lift R x).choose_spec⟩

private theorem window_natural (μ : Fin r → ℤ) (N : ℕ)
    (G : SummandModel k (Fin (2*N) × Fin r))
    (Y : FiniteModel k (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
    (i : Y.X ⟶ G.X) [IsImmersion i]
    (hw : ∀ (R : Type u) [CommRing R] [Algebra k R] x,
      ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = smithWindow N x.val)
    (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y :
    (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
      y.val = extendLattice f.toRingHom x.val := by
  obtain ⟨a,ha,ea⟩ := hw R x
  obtain ⟨b,hb,eb⟩ := hw S y
  rw [← cancel_mono i, Category.assoc, ← ha, ← hb, G.natural, ea, eb]
  exact window_extend_iff N f.toRingHom _ _ x.property.1.1 x.property.1.2.1
    y.property.1.1 y.property.1.2.1

end SmithGeometry

section OrbitDimension

variable {k : Type u} [Field k]

/-- Paper: Complete Proposition IV.2.4.1.1, pp. 418–419. Dimension step for a
surjection from the principal open of invertible constant coefficients. Suppose
translation by any point is an automorphism taking its fibre to the intersection
with a coordinate subspace. This intersection is nonempty and has codimension
the number of coordinates cut out. The dimension formula gives the same number
for the dimension of the target. -/
private theorem coordinate_fibre_dimension {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (ft : LocallyOfFiniteType π) (qc : QuasiCompact π) (m : ℕ)
    (s : Finset (Fin r × Fin r × Fin (m+1)))
    (q : ∀ (R : Type u) [CommRing R] [Algebra k R], jetOpen R r m → strataPoints π R)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x, (q S (jetMap f.toRingHom x)).val =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (q R x).val)
    (hs : ∀ (K : Type u) [Field K] [Algebra k K], Function.Surjective (q K))
    (t : ∀ (R : Type u) [CommRing R], jetOpen R r m → jetOpen R r m → jetOpen R r m)
    (hb : ∀ (R : Type u) [CommRing R] x, Function.Bijective (t R x))
    (ht : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) x y,
      jetMap f (t R x y) = t S (jetMap f x) (jetMap f y))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] x y,
      q R x = q R y ↔ ∀ a ∈ s, (t R x y).val a = 0) :
    topologicalKrullDim X = (s.card : WithBot ℕ∞) := by
  refine dimension_of_jet_fibres π qc s (fun R _ _ x => (q R x).val)
    (fun R _ _ x => (q R x).property) hn ?_ t hb ht ?_
  · intro K _ _ a ha
    obtain ⟨x,hx⟩ := hs K ⟨a,ha⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · intro R _ _ x y
    exact Subtype.ext_iff.symm.trans (hf R x y)

-- Descend the loop parametrization to the finite principal open. The fibre
-- condition alone implies independence of the choice of lifts.
private theorem jet_image_dimension {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (ft : LocallyOfFiniteType π) (qc : QuasiCompact π)
    (m : ℕ) (d : Fin r → Fin r → ℕ) (hd : ∀ i j, d i j < m+1)
    (p : ∀ (R : Type u) [CommRing R] [Algebra k R],
      GL (Fin r) (PowerSeries R) → strataPoints π R)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) A, (p S (Matrix.GeneralLinearGroup.map (PowerSeries.map f.toRingHom) A)).val =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (p R A).val)
    (hs : ∀ (K : Type u) [Field K] [Algebra k K], Function.Surjective (p K))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] (A B : GL (Fin r) (PowerSeries R)),
      p R A = p R B ↔ ∀ i j, PowerSeries.X ^ d i j ∣ (A⁻¹ * B).val i j) :
    topologicalKrullDim X = ((∑ i, ∑ j, d i j : ℕ) : WithBot ℕ∞) := by
  let q (R : Type u) [CommRing R] [Algebra k R] (x : jetOpen R r m) := p R (jetLift x)
  have test (R : Type u) [CommRing R] [Algebra k R] (A B : GL (Fin r) (PowerSeries R)) :
      p R A = p R B ↔ ∀ a ∈ jetCut m d, (jetDiff (jetPoint m A) (jetPoint m B)).val a = 0 := by
    rw [hf, jetDiff_point, jetCut_iff m d hd]
  have desc (R : Type u) [CommRing R] [Algebra k R] (A : GL (Fin r) (PowerSeries R)) :
      q R (jetPoint m A) = p R A := by
    dsimp only [q]
    rw [test, jetLift_eq]
    exact (test R A A).mp rfl
  rw [← jetCut_card m d hd]
  refine coordinate_fibre_dimension π ft qc m _ q ?_ ?_ (fun _ _ => jetDiff)
    (fun _ _ => jetDiff_bijective) (fun _ _ _ _ => jetDiff_map) ?_
  · intro R S _ _ _ _ f x
    obtain ⟨A,rfl⟩ := jetPoint_surjective m x
    rw [jetPoint_map, desc, desc, hn]
  · intro K _ _ x
    obtain ⟨A,rfl⟩ := hs K x
    exact ⟨jetPoint m A, desc K A⟩
  · intro R _ _ x y
    dsimp only [q]
    rw [test, jetLift_eq, jetLift_eq]

private theorem sum_pairings (μ : Fin r → ℤ) (hμ : Antitone μ) :
    (∑ i, ∑ j, (μ i - μ j).toNat) = smithDimension μ := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · exact Int.toNat_eq_zero.mpr (sub_nonpos.mpr (hμ (le_of_not_gt h)))

private theorem equal_translates (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (A B : GL (Fin r) (PowerSeries R)) :
    seriesLattice (A.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ) =
    seriesLattice (B.val.map (algebraMap _ (LaurentSeries R)) * monomialDiagonal μ) ↔
      ∀ i j, PowerSeries.X ^ (μ i - μ j).toNat ∣ (A⁻¹ * B).val i j := by
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  let D := monomialDiagonal (R := R) μ
  let M := (A⁻¹ * B).val.map ι * D
  have e : B.val.map ι * D = A.val.map ι * M := by
    have hc : A.val.map ι * (A⁻¹ * B).val.map ι = B.val.map ι := by
      rw [← show (A * (A⁻¹ * B)).val.map ι = A.val.map ι * (A⁻¹ * B).val.map ι from
        (RingHom.mapMatrix ι).map_mul _ _, mul_inv_cancel_left]
    dsimp only [M]
    rw [← mul_assoc, hc]
  let g := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars (PowerSeries R)
  have hg : g.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries R) := rfl
  change seriesLattice (A.val.map ι * D) = seriesLattice (B.val.map ι * D) ↔ _
  rw [e, seriesLattice_mul_left, seriesLattice_mul_left, ← hg,
    (Submodule.map_injective_of_injective g.injective).eq_iff, eq_comm]
  have hs := family_stabilizer μ N (2*N+1) h (Nat.lt_succ_self _) (A⁻¹ * B)
  exact hs.trans ⟨fun h i j => (h i j).1, fun hh i j =>
    ⟨hh i j, smith_difference_lt_jet h (Nat.lt_succ_self _) i j⟩⟩

private theorem orbit_geometry (μ : Fin r → ℤ) (hμ : Antitone μ) (N : ℕ)
    (h : ∀ i, (μ i).natAbs ≤ N)
    (Y : FiniteModel k (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
    (hy : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
        y.val = extendLattice f.toRingHom x.val) :
    AlgebraicGeometry.IsReduced Y.X ∧ topologicalKrullDim Y.X = smithDimension μ := by
  have diag (R : Type u) [CommRing R] [Algebra k R] :
      smithStratum μ N (seriesLattice 1) (seriesLattice (R := R) (monomialDiagonal μ)) := by
    have he := extend_translate (algebraMap k R) μ 1
    simp only [map_one, Units.val_one, Matrix.map_one, map_zero, one_mul] at he
    rw [← he]
    exact stratum_extend μ N _ (smith_stratum_of_coset μ N h _ (smithCoset_monomialDiagonal μ))
  let p (R : Type u) [CommRing R] [Algebra k R] (A : GL (Fin r) (PowerSeries R)) :=
    Y.pt R ⟨_,translate_stratum μ N A (diag R)⟩
  have hn (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) (A : GL (Fin r) (PowerSeries R)) :
      (p S (Matrix.GeneralLinearGroup.map (PowerSeries.map f.toRingHom) A)).val =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (p R A).val :=
    (hy R S f _ _).mpr (extend_translate f.toRingHom μ A).symm
  have hs (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R] :
      Function.Surjective (p R) := by
    intro b
    obtain ⟨x,rfl⟩ := (Y.pt R).surjective b
    have hf {K : Type u} [Field K] (V : Lat K r)
        (hV : smithStratum μ N (seriesLattice 1) V) :
        ∃ A : GL (Fin r) (PowerSeries K),
          seriesLattice (A.val.map (algebraMap _ (LaurentSeries K)) * monomialDiagonal μ) = V := by
      obtain ⟨A,hA⟩ := smith_jet_transitive μ hμ N (2*N+1) h (Nat.lt_succ_self _) V hV
      exact ⟨A, hA A (fun _ _ => by rw [sub_self]; exact dvd_zero _)⟩
    obtain ⟨A,hA⟩ := local_smith_orbit μ N hf h x.val x.property
    exact ⟨A, congrArg (Y.pt R) (Subtype.ext hA)⟩
  constructor
  · apply reduced_of_loops Y.π (fun R _ _ A => (p R A).val) hn
    intro R _ _ _ a ha
    obtain ⟨A,hA⟩ := hs R ⟨a,ha⟩
    exact ⟨A,congrArg Subtype.val hA⟩
  · rw [← sum_pairings μ hμ]
    refine jet_image_dimension Y.π Y.ft Y.qc (2*N) _
      (smith_difference_lt_jet h (Nat.lt_succ_self _)) p hn (fun K _ _ => hs K) ?_
    intro R _ _ A B
    exact (Y.pt R).injective.eq_iff.trans (Subtype.ext_iff.trans (equal_translates μ N h A B))

end OrbitDimension

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. Reduced locally closed
stratum in the finite Grassmannian, with its dimension and functor of points. -/
theorem smith_geometry (E : Type u) [Field E] (μ : Fin r → ℤ) (hμ : Antitone μ)
    (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N) :
    ∃ (G : SummandModel E (Fin (2*N) × Fin r))
      (Y : FiniteModel E (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
      (i : Y.X ⟶ G.X), i ≫ G.π = Y.π ∧ IsImmersion i ∧ AlgebraicGeometry.IsReduced Y.X ∧
      topologicalKrullDim Y.X = smithDimension μ ∧
      (∀ (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
        (f : R →ₐ[E] S) x y,
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.val = extendLattice f.toRingHom x.val) ∧
      ∀ (R : Type u) [CommRing R] [Algebra E R] x,
        ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = smithWindow N x.val := by
  obtain ⟨G⟩ := summand_model_exists E (Fin (2*N) × Fin r)
  obtain ⟨Y,i,hπ,hi,hw⟩ := window_model μ N G
  have hn := window_natural μ N G Y i hw
  obtain ⟨hr,hd⟩ := orbit_geometry μ hμ N h Y hn
  exact ⟨G,Y,i,hπ,hi,hr,hd,hn,hw⟩

section DiagonalExamples

private theorem antitone_two_opposite {d : ℤ} (hd : 0 ≤ d) :
    Antitone (![d, -d] : Fin 2 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact le_rfl
    | exact neg_le_self hd
    | exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim

end DiagonalExamples

/-- Paper: Complete IV.2.4.1, p. 419. Joint witness for the rank conditions
and the finite Grassmannian window. The types (1,−1) give positive dimension. -/
theorem smith_window_witness (E : Type u) [Field E] :
    ∃ (μ : Fin 2 → ℤ) (C : GL (Fin 2) (LaurentSeries E)),
      Antitone μ ∧ (∀ i, (μ i).natAbs ≤ 1) ∧ smithDimension μ = 2 ∧
      smithRank μ 1 0 = 2 ∧ smithRank μ 1 1 = 1 ∧ smithCoset μ C.val ∧
      let U := seriesLattice C.val
      smithStratum μ 1 (seriesLattice 1) U ∧ extendLattice (RingHom.id E) U = U ∧
      smithWindow 1 U ≠ ⊥ ∧ smithWindow 1 U ≠ ⊤ := by
  let μ : Fin 2 → ℤ := ![1, -1]
  let C : GL (Fin 2) (LaurentSeries E) := monomialDiagonalGL μ
  let U := seriesLattice C.val
  have hμ : Antitone μ := antitone_two_opposite zero_le_one
  have hb (i : Fin 2) : (μ i).natAbs ≤ 1 := by fin_cases i <;> decide
  have hc : smithCoset μ C.val := smithCoset_monomialDiagonal μ
  have hd : smithDimension μ = 2 := by
    rw [smithDimension, Fin.sum_univ_two]
    rw [show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide,
      show Finset.univ.filter ((1 : Fin 2) < ·) = ∅ by decide]
    decide
  have hid : extendLattice (RingHom.id E) U = U := by
    have he : (fun x : Fin 2 → LaurentSeries E => fun i => (x i).map (RingHom.id E)) = id :=
      funext fun x => funext fun i => HahnSeries.ext rfl
    rw [extendLattice, he, Set.image_id, Submodule.span_eq]
  refine ⟨μ, C, hμ, hb, hd, by decide, by decide, hc,
    smith_stratum_of_coset μ 1 hb C.val hc, hid, ?_, ?_⟩
  · intro hz
    change smithWindow 1 U = ⊥ at hz
    let x : Fin 2 → LaurentSeries E := fun i => C.val i 1
    have hx : x ∈ U := Submodule.subset_span (Set.mem_range_self 1)
    let y : Fin (2*1) × Fin 2 → E := fun p => (x p.2).coeff ((p.1.val : ℤ) - 1)
    have hy : y ∈ smithWindow 1 U := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hz] at hy
    have h := congrFun ((Submodule.mem_bot E).1 hy) (0, 1)
    have he : y (0, 1) = 1 := by
      change (Matrix.diagonal (fun i => (HahnSeries.single (μ i) 1 : LaurentSeries E)) 1 1).coeff
        (-1) = 1
      rw [Matrix.diagonal_apply_eq]
      exact HahnSeries.coeff_single_same (-1) 1
    exact one_ne_zero (he.symm.trans h)
  · intro hz
    change smithWindow 1 U = ⊤ at hz
    let q : (Fin (2*1) × Fin 2 → E) →ₗ[E] E := LinearMap.proj (0, 0)
    have hker : smithWindow 1 U ≤ LinearMap.ker q := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      change (x 0).coeff ((↑((0 : Fin (2*1)).val) : ℤ) - 1) = 0
      exact (seriesLattice_diagonal_coeff μ x).1 hx 0 _ (by decide)
    have hone : (fun _ => (1 : E)) ∈ smithWindow 1 U := hz.symm ▸ Submodule.mem_top
    exact one_ne_zero (LinearMap.mem_ker.1 (hker hone))

section FrameModel

variable {k : Type u} [Field k]

attribute [local instance] strataLaurentScalarTower

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Relative determinant open at one
positive order over an already represented family of lattices. The quotient modules
have fixed rank and commute with scalar extension. Glue the given principal open
charts in the r-fold sum of the quotient bundle and compute the dimension using
nonemptiness in each field fibre. -/
private theorem relative_determinant_open
    (P : ∀ R : Type u, [CommRing R] → Lat R r → Prop)
    (Y : FiniteModel k (fun R _ _ => {U : Lat R r // P R U}))
    (d m : ℕ) (hd : topologicalKrullDim Y.X = d)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
        y.val = extendLattice f.toRingHom x.val)
    (hrank : ∀ (R : Type u) [CommRing R] [Algebra k R] (U : Lat R r), P R U →
      Module.Finite R (columns (m+1) U) ∧ Module.Projective R (columns (m+1) U) ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (columns (m+1) U) p = (m+1)*r)
    (hbc : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      [Algebra R S] [IsScalarTower k R S] (U : Lat R r) (V : Lat S r)
      (h : V = extendLattice (algebraMap R S) U), P R U → P S V →
        ∃ e : (S ⊗[R] columns (m+1) U) ≃ₗ[S] columns (m+1) V,
          ∀ x, e (1 ⊗ₜ[R] x) = mapColumns (m+1) (algebraMap R S) h x)
    (hcharts : HasFrameCharts r (m+1) P)
    (hne : ∀ (K : Type u) [Field K] [Algebra k K] (U : Lat K r), P K U →
      Nonempty (frameTuples (m+1) U)) :
    ∃ F : FiniteModel k (fun R _ _ =>
        Σ x : {U : Lat R r // P R U}, frameTuples (m+1) x.val),
      topologicalKrullDim F.X = ((d + (m+1)*r^2 : ℕ) : WithBot ℕ∞) ∧
      ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
        (f : R →ₐ[k] S) x y,
        (F.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (F.pt R x).val ↔
          ∃ h : y.1.val = extendLattice f.toRingHom x.1.val,
            ∀ j, mapColumns (m+1) f.toRingHom h (x.2.val j) = y.2.val j := by
  have := Y.ft
  have := Y.qc
  obtain ⟨Z,π,pt,hft,hqc,hz,hm⟩ := FrameSpace.represent Y.π P Y.pt d (m+1) hd hn
    hrank hbc hcharts hne
  exact ⟨⟨Z,π,hft,hqc,pt⟩,hz,hm⟩

private theorem frame_model (μ : Fin r → ℤ) (N m : ℕ)
    (Y : FiniteModel k (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
    (hd : topologicalKrullDim Y.X = smithDimension μ)
    (hn : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
        y.val = extendLattice f.toRingHom x.val) :
    ∃ F : FiniteModel k (fun R _ _ =>
        {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s}),
      topologicalKrullDim F.X = ((smithDimension μ + (m+1)*r^2 : ℕ) : WithBot ℕ∞) ∧
      ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
        (f : R →ₐ[k] S) x y,
        (F.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (F.pt R x).val ↔
          ∀ C ∈ x.val, C.map (fun a => a.map f) ∈ y.val := by
  have hne (K : Type u) [Field K] [Algebra k K] (U : Lat K r)
      (hU : smithStratum μ N (seriesLattice 1) U) : Nonempty (frameTuples (m+1) U) := by
    obtain ⟨C,hC⟩ := boundedLattice_has_columns N U hU.1.1 hU.1.2.1
    exact ⟨(tuple_of_basis N m U hU.1 C.val hC).choose⟩
  obtain ⟨F,hF,hmap⟩ := relative_determinant_open (fun _ _ => smithStratum μ N (seriesLattice 1))
    Y (smithDimension μ) m hd hn (fun _ _ _ U hU => columns_rank N (m+1) U hU.1)
    (fun _ _ _ _ _ _ _ _ U V h hU hV => columns_baseChange N (m+1) U V h hU.1 hV.1)
    (smith_frame_charts μ N (m+1)) hne
  refine ⟨⟨F.X,F.π,F.ft,F.qc,fun R _ _ => (tupleEquiv μ N m).symm.trans (F.pt R)⟩,hF,?_⟩
  intro R S _ _ _ _ f x y
  obtain ⟨a,rfl⟩ := (tupleEquiv μ N m).surjective x
  obtain ⟨b,rfl⟩ := (tupleEquiv μ N m).surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, tupleEquiv_val, hmap]
  exact (representatives_natural μ N m f.toRingHom a.1.property b.1.property a.2 b.2).symm

end FrameModel

section Truncation

variable {k : Type u} [Field k]

private theorem frame_truncation (μ : Fin r → ℤ) (N m : ℕ)
    (Y : ∀ n : ℕ, FiniteModel k (fun R _ _ =>
      {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (n+1) s}))
    (hn : ∀ n (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) x y,
      ((Y n).pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ((Y n).pt R x).val ↔
        ∀ C ∈ x.val, C.map (fun a => a.map f) ∈ y.val) :
    ∃ p : (Y (m+1)).X ⟶ (Y m).X, p ≫ (Y m).π = (Y (m+1)).π ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] x y,
        ((Y (m+1)).pt R y).val ≫ p = ((Y m).pt R x).val ↔ y.val ⊆ x.val := by
  let T (R : Type u) [CommRing R] [Algebra k R] (a : strataPoints (Y (m+1)).π R) :=
    ((Y (m+1)).pt R).symm a
  let parent (R : Type u) [CommRing R] [Algebra k R] (a : strataPoints (Y (m+1)).π R) :=
    (frame_parent μ N (m+1) (T R a)).exists.choose
  have hp (R : Type u) [CommRing R] [Algebra k R] (a : strataPoints (Y (m+1)).π R) :
      (T R a).val ⊆ (parent R a).val :=
    (frame_parent μ N (m+1) (T R a)).exists.choose_spec
  let F (R : Type u) [CommRing R] [Algebra k R] (a : strataPoints (Y (m+1)).π R) :=
    (Y m).pt R (parent R a)
  have natural (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) (a : strataPoints (Y (m+1)).π R) (b : strataPoints (Y (m+1)).π S)
      (e : b.val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a.val) :
      (F S b).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (F R a).val := by
    let g := Spec.map (CommRingCat.ofHom f.toRingHom)
    have hb : (g ≫ (F R a).val) ≫ (Y m).π = Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
      rw [Category.assoc, (F R a).property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun q : k →+* S => Spec.map (CommRingCat.ofHom q)) f.comp_algebraMap
    let z := ((Y m).pt S).symm ⟨_,hb⟩
    have hz : ((Y m).pt S z).val = g ≫ (F R a).val :=
      congrArg Subtype.val (((Y m).pt S).apply_symm_apply ⟨_,hb⟩)
    obtain ⟨C,_,hc⟩ := (T R a).property
    have hC : C.val ∈ (T R a).val := hc.symm ▸ mem_frameLifts_self _ _
    have e' : ((Y (m+1)).pt S (T S b)).val = g ≫ ((Y (m+1)).pt R (T R a)).val := by
      simp only [T, Equiv.apply_symm_apply]
      exact e
    have h₁ := hp S b ((hn (m+1) R S f _ _).mp e' C.val hC)
    have h₂ := (hn m R S f (parent R a) z).mp hz C.val (hp R a hC)
    have he : parent S b = z := Subtype.ext ((frame_eq_of_mem μ N _ _ h₁).trans
      (frame_eq_of_mem μ N _ _ h₂).symm)
    exact (congrArg (fun x => ((Y m).pt S x).val) he).trans hz
  obtain ⟨p,hπ,he⟩ := relative_glue (Y (m+1)).π (Y m).π F natural
  refine ⟨p,hπ,?_⟩
  intro R _ _ x y
  let a := (Y (m+1)).pt R y
  have ha : T R a = y := ((Y (m+1)).pt R).symm_apply_apply y
  have hs : y.val ⊆ (parent R a).val := ha ▸ hp R a
  have hcomp : ((Y (m+1)).pt R y).val ≫ p = ((Y m).pt R (parent R a)).val := he R a
  rw [hcomp]
  constructor
  · intro hx
    have e : parent R a = x := ((Y m).pt R).injective (Subtype.ext hx)
    exact e ▸ hs
  · intro hx
    have e := (frame_parent μ N (m+1) y).unique hs hx
    exact congrArg (fun z => ((Y m).pt R z).val) e

end Truncation

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Finite type frame bundles
with their truncations. Each step has r² free coefficients over each affine point. -/
theorem smith_frame_tower (E : Type u) [Field E] (μ : Fin r → ℤ) (hμ : Antitone μ)
    (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N) :
    ∃ Y : ∀ m : ℕ, FiniteModel E (fun R _ _ =>
        {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s}),
      ∀ m, topologicalKrullDim (Y m).X = ((smithDimension μ + (m+1)*r^2 : ℕ) : WithBot ℕ∞) ∧
      (∀ (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
        (f : R →ₐ[E] S) x y,
        ((Y m).pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ((Y m).pt R x).val ↔
          ∀ C ∈ x.val, C.map (fun a => a.map f) ∈ y.val) ∧
      ∃ p : (Y (m+1)).X ⟶ (Y m).X, p ≫ (Y m).π = (Y (m+1)).π ∧
        ∀ (R : Type u) [CommRing R] [Algebra E R] x,
          (∀ y, ((Y (m+1)).pt R y).val ≫ p = ((Y m).pt R x).val ↔ y.val ⊆ x.val) ∧
          Nonempty ({y : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+2) s} //
            y.val ⊆ x.val} ≃ Mat R r) := by
  obtain ⟨_,X,_,_,_,_,hd,hn,_⟩ := smith_geometry E μ hμ N h
  choose Y hdim hmap using fun m => frame_model μ N m X hd hn
  refine ⟨Y,fun m => ⟨hdim m,hmap m,?_⟩⟩
  obtain ⟨p,hπ,hp⟩ := frame_truncation μ N m Y hmap
  exact ⟨p,hπ,fun R _ _ x => ⟨hp R x,frame_fibre μ N (m+1) (Nat.succ_pos m) x⟩⟩

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. A compatible sequence
of frames gives exactly one comparison. -/
theorem smith_frame_limit (μ : Fin r → ℤ) (N : ℕ)
    (s : ℕ → Set (Mat (LaurentSeries R) r)) (hs : ∀ m, smithFrame μ N (m+1) (s m))
    (ht : ∀ m, s (m+1) ⊆ s m) :
    ∃! C : GL (Fin r) (LaurentSeries R), smithStratum μ N (seriesLattice 1)
      (seriesLattice C.val) ∧ ∀ m, s m = frameLifts (m+1) C.val := by
  classical
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  choose C hC hframes using hs
  have hsub {n m : ℕ} (h : n ≤ m) : s m ⊆ s n := (antitone_nat_of_succ_le ht) h
  have hmem (m : ℕ) : (C m).val ∈ s m :=
    (hframes m).symm ▸ mem_frameLifts_self (m+1) (C m).val
  have hrep (m : ℕ) : ∃ A : GL (Fin r) (PowerSeries R),
      (C m).val = (C 0).val * A.val.map ι := by
    have h := hsub (Nat.zero_le m) (hmem m)
    rw [hframes] at h
    obtain ⟨A, _, hA⟩ := h
    exact ⟨A, hA⟩
  choose A hA using hrep
  have hs' (m : ℕ) : s m = frameLifts (m+1) ((C 0).val * (A m).val.map ι) :=
    (hframes m).trans (congrArg (frameLifts (m+1)) (hA m))
  have hrelative {m : ℕ} {B : GL (Fin r) (PowerSeries R)} :
      (C 0).val * B.val.map ι ∈ s m ↔ frameJet (m+1) B = frameJet (m+1) (A m) := by
    rw [hs', frameLifts_rebase]
    constructor
    · rintro ⟨P, hP, he⟩
      exact (frame_rebase_injective (C 0) he) ▸ hP
    · exact fun h => ⟨B, h, rfl⟩
  have hcompat {n m : ℕ} (hn : n ≤ m) :
      frameJet (n+1) (A m) = frameJet (n+1) (A n) :=
    hrelative.1 (hsub hn ((hA m) ▸ hmem m))
  obtain ⟨B, hB⟩ := exists_frameJet_lift A hcompat
  let D := C 0 * Matrix.GeneralLinearGroup.map ι B
  have hD : D.val = (C 0).val * B.val.map ι := rfl
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · rw [hD, seriesLattice_mul_right]
    exact hC 0
  · intro m
    rw [hD, hs', frameLifts_rebase, frameLifts_rebase, hB]
  · intro D' hD'
    have hdmem (m : ℕ) : D'.val ∈ s m :=
      (hD'.2 m).symm ▸ mem_frameLifts_self (m+1) D'.val
    have h := hdmem 0
    rw [hframes] at h
    obtain ⟨Q, _, hQ⟩ := h
    have hQB : Q = B := by
      apply Units.ext
      refine Matrix.ext fun i j => PowerSeries.ext fun k => ?_
      exact (frameJet_coeff_iff _ _ _).1
        ((hrelative.1 ((hQ) ▸ hdmem k)).trans (hB k).symm) i j k (Nat.lt_succ_self k)
    exact Units.ext (hQ.trans (hQB ▸ hD.symm))

/-- Paper: Complete IV.2.4.1, p. 419. Rank one, order zero. Even for analytic
coefficient functions on a test space (take R to be their ring), all coefficients
after the constant are arbitrary. There is no analytic convergence test in z. -/
theorem smith_rank_one (a : ℕ → R) :
    IsUnit (PowerSeries.mk a) ↔ IsUnit (a 0) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk]

/-- Paper: Complete IV.2.4.1, p. 419. The diagonal examples have unit determinant
and escape every bound while satisfying the ranks and admitting frames. -/
theorem smith_unbounded (E : Type u) [Field E] (N : ℕ) :
    ∃ (μ : Fin 2 → ℤ) (C : GL (Fin 2) (LaurentSeries E)),
      μ 0 = (N : ℤ) + 1 ∧ μ 1 = -μ 0 ∧ Antitone μ ∧ C.val.det = 1 ∧
      smithCoset μ C.val ∧ smithStratum μ (N+1) (seriesLattice 1) (seriesLattice C.val) ∧
      ¬ latticeBound N (seriesLattice 1) (seriesLattice C.val) ∧
      ∀ m, smithFrame μ (N+1) (m+1) (frameLifts (m+1) C.val) := by
  let d : ℤ := (N : ℤ) + 1
  let μ : Fin 2 → ℤ := ![d, -d]
  let C : GL (Fin 2) (LaurentSeries E) := monomialDiagonalGL μ
  have hμ : Antitone μ := antitone_two_opposite (by dsimp [d]; omega)
  have hb (i : Fin 2) : (μ i).natAbs ≤ N+1 := by
    fin_cases i
    · change d.natAbs ≤ N+1
      dsimp [d]
      omega
    · change (-d).natAbs ≤ N+1
      rw [Int.natAbs_neg]
      dsimp [d]
      omega
  have hc : smithCoset μ C.val := smithCoset_monomialDiagonal μ
  have hs := smith_stratum_of_coset μ (N+1) hb C.val hc
  refine ⟨μ, C, rfl, rfl, hμ, ?_, hc, hs, ?_, fun m => ⟨C, hs, rfl⟩⟩
  · change (monomialDiagonal μ : Mat (LaurentSeries E) 2).det = 1
    rw [monomialDiagonal, Matrix.det_diagonal, Fin.prod_univ_two, monomial_add]
    change HahnSeries.single (d + -d) (1 : E) = 1
    rw [add_neg_cancel, HahnSeries.single_zero_one]
  · intro hf
    have hh := (smith_coset_interval μ N C.val hc).1 ⟨hf.1, hf.2.1⟩ 0
    change d.natAbs ≤ N at hh
    dsimp [d] at hh
    omega

/-- Paper: Complete IV.2.4.1, p. 419. The formal unit with coefficients
c^(n²) over a complete normed extension witnesses the absence of a convergence
condition on a positive-radius annulus. -/
theorem smith_formal_unit (K : Type u) [NormedField K] [CompleteSpace K]
    (c : K) (hc : 1 < ‖c‖) :
    let a := fun n : ℕ => c^(n^2)
    IsUnit (PowerSeries.mk a) ∧ ∀ z : K, z ≠ 0 → ¬ Summable (fun n => a n * z^n) := by
  dsimp only
  refine ⟨(smith_rank_one _).2 (by simp only [pow_zero, zero_pow (by decide : 2 ≠ 0),
    isUnit_one]), ?_⟩
  intro z hz hs
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ ‖c‖ ^ n * ‖z‖ :=
    Filter.Tendsto.eventually_ge_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (norm_pos_iff.mpr hz)) 1
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, ‖c ^ (n ^ 2) * z ^ n‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs.tendsto_atTop_zero).eventually_lt_const
      (show (0 : ℝ) < 1 by exact zero_lt_one) |>.mono fun n hn => by
        simpa only [sub_zero] using hn
  obtain ⟨n, hn, hn'⟩ := (hlarge.and hsmall).exists
  rw [norm_mul, norm_pow, norm_pow, pow_two n, pow_mul, ← mul_pow] at hn'
  exact (not_lt_of_ge (one_le_pow₀ hn)) hn'

section NormalizeSmithType

-- The last shift already lands in the denominator of the window.
private theorem smith_last_rank {μ : Fin r → ℤ} {N : ℕ} {U : Lat R r}
    (hc : smithStratum μ N (seriesLattice 1) U) (p : PrimeSpectrum R) :
    smithRank μ N (2*N) = 0 := by
  let L := seriesLattice (1 : Mat (LaurentSeries R) r)
  have hu : U ≤ shiftLattice (-(N : ℤ)) L := hc.1.2.1
  have hle : shiftLattice ((2*N : ℕ) : ℤ) U ≤ shiftLattice N L := by
    rw [shiftLattice_standard] at hu ⊢
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    refine (seriesLattice_diagonal_coeff _ _).mpr fun i k hk => ?_
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
    exact (seriesLattice_diagonal_coeff _ _).mp (hu hx) i _ (by omega)
  have hbot : latticeImage (shiftLattice ((2*N : ℕ) : ℤ) U) (shiftLattice N L) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact Submodule.span_mono (SetLike.coe_subset_coe.mpr hle) hx
  have e := (hc.2 (2*N) le_rfl).2 p
  rw [hbot, Module.rankAtStalk_eq_zero_of_subsingleton, Pi.zero_apply] at e
  exact e.symm

-- The finite rank test only sees exponents up to N, in arbitrary order.
private theorem smith_normalize (μ : Fin r → ℤ) (N : ℕ) :
    ∃ ν : Fin r → ℤ, Antitone ν ∧ (∀ i, (ν i).natAbs ≤ N) ∧
      (smithRank μ N (2*N) = 0 → ∀ b, smithRank μ N b = smithRank ν N b) := by
  let t (i : Fin r) := max (-(N : ℤ)) (min (N : ℤ) (μ i))
  let σ := Fin.revPerm.trans (Tuple.sort t)
  refine ⟨t ∘ σ, fun i j hij => Tuple.monotone_sort t (Fin.rev_le_rev.mpr hij), ?_, ?_⟩
  · intro i
    dsimp only [Function.comp_apply, t]
    omega
  · intro hz b
    have he := σ.sum_comp (fun i => ((N : ℤ) - t i - b).toNat)
    refine Eq.trans ?_ he.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((N : ℤ) - μ i - ((2*N : ℕ) : ℤ)).toNat ≤ smithRank μ N (2*N) :=
      Finset.single_le_sum (f := fun j => ((N : ℤ) - μ j - ((2*N : ℕ) : ℤ)).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [t]
    omega

private theorem smithStratum_congr_rank {μ ν : Fin r → ℤ} {N : ℕ}
    (he : ∀ _ : PrimeSpectrum R, ∀ b, smithRank μ N b = smithRank ν N b) (U : Lat R r) :
    smithStratum μ N (seriesLattice 1) U ↔ smithStratum ν N (seriesLattice 1) U := by
  constructor
  · exact fun h => ⟨h.1, fun b hb => ⟨(h.2 b hb).1,
      fun p => ((h.2 b hb).2 p).trans (he p b)⟩⟩
  · exact fun h => ⟨h.1, fun b hb => ⟨(h.2 b hb).1,
      fun p => ((h.2 b hb).2 p).trans (he p b).symm⟩⟩

end NormalizeSmithType

section RestrictFrames

variable {K : Type u} [Field K] [Algebra K R] [Algebra K S]

private theorem frameLifts_succ_subset (C : Mat (LaurentSeries R) r) (m : ℕ) :
    frameLifts (m+1) C ⊆ frameLifts m C := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, fun i j => (pow_dvd_pow _ (Nat.le_succ m)).trans (hA i j), rfl⟩

private theorem frame_restriction_limit (f : R →ₐ[K] S)
    (C : GL (Fin r) (LaurentSeries R)) (μ : Fin r → ℤ) (N : ℕ)
    (hμ : Antitone μ) (hN : ∀ i, (μ i).natAbs ≤ N)
    (hc : smithStratum μ N (seriesLattice 1) (seriesLattice C.val)) :
    ∃! D : GL (Fin r) (LaurentSeries S), smithStratum μ N (seriesLattice 1)
      (seriesLattice D.val) ∧ ∀ m : ℕ, ∀ A ∈ frameLifts (m+1) C.val,
        A.map (fun a => a.map f) ∈ frameLifts (m+1) D.val := by
  obtain ⟨Y, hY⟩ := smith_frame_tower K μ hμ N hN
  let x (m : ℕ) : {s // smithFrame μ N (m+1) (R := R) s} :=
    ⟨frameLifts (m+1) C.val, C, hc, rfl⟩
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hy (m : ℕ) : ∃ y, ((Y m).pt S y).val = g ≫ ((Y m).pt R (x m)).val := by
    have hp : (g ≫ ((Y m).pt R (x m)).val) ≫ (Y m).π =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
      rw [Category.assoc, ((Y m).pt R (x m)).property, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun q : K →+* S => Spec.map (CommRingCat.ofHom q)) f.comp_algebraMap
    exact ⟨_, congrArg Subtype.val (((Y m).pt S).apply_symm_apply ⟨_, hp⟩)⟩
  choose y hy using hy
  have ht (m : ℕ) : (y (m+1)).val ⊆ (y m).val := by
    obtain ⟨p, _, hp⟩ := (hY m).2.2
    apply ((hp S (y m)).1 (y (m+1))).mp
    rw [hy, hy, Category.assoc, ((hp R (x m)).1 (x (m+1))).mpr
      (frameLifts_succ_subset C.val (m+1))]
  obtain ⟨D, ⟨hD, hd⟩, hu⟩ :=
    smith_frame_limit μ N (fun m => (y m).val) (fun m => (y m).property) ht
  refine ⟨D, ⟨hD, ?_⟩, ?_⟩
  · intro m
    rw [← hd]
    exact ((hY m).2.1 R S f (x m) (y m)).mp (hy m)
  · rintro D' ⟨hD', hm⟩
    refine hu D' ⟨hD', fun m => ?_⟩
    let y' : {s // smithFrame μ N (m+1) (R := S) s} :=
      ⟨frameLifts (m+1) D'.val, D', hD', rfl⟩
    have he := ((hY m).2.1 R S f (x m) y').mpr (hm m)
    exact congrArg Subtype.val (((Y m).pt S).injective (Subtype.ext ((hy m).trans he.symm)))

end RestrictFrames

/-- Paper: Complete IV.2.4.1, p. 419. Characterization of the framed limit
in analytic coefficient rings, natural under restriction of coefficients. -/
theorem smith_analytic_coefficients (K : Type u) [NormedField K] [CompleteSpace K]
    (R S : Type u) [NormedCommRing R] [NormedCommRing S] [NormedAlgebra K R]
    [NormedAlgebra K S] [CompleteSpace R] [CompleteSpace S] (f : R →ₐ[K] S)
    (hf : Continuous f) (C : GL (Fin r) (LaurentSeries R))
    (μ : Fin r → ℤ) (N : ℕ) (hc : smithStratum μ N (seriesLattice 1) (seriesLattice C.val)) :
    ∃! D : GL (Fin r) (LaurentSeries S), smithStratum μ N (seriesLattice 1)
      (seriesLattice D.val) ∧ ∀ m : ℕ, ∀ A ∈ frameLifts (m+1) C.val,
        A.map (fun a => a.map f) ∈ frameLifts (m+1) D.val := by
  -- Restriction is algebraic at every finite order, so continuity is unnecessary.
  have _ := hf
  obtain ⟨ν, hν, hn, he⟩ := smith_normalize μ N
  have eqR := smithStratum_congr_rank (fun p => he (smith_last_rank hc p)) (seriesLattice C.val)
  have eqS := smithStratum_congr_rank (fun p => he (smith_last_rank hc
    (PrimeSpectrum.comap f.toRingHom p)))
  simp_rw [eqS]
  exact frame_restriction_limit f C ν N hν hn (eqR.mp hc)

end Lattices

end Masullo.PartIV.Shtukas
