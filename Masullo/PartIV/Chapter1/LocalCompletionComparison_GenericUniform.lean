module

public import Masullo.PartIV.Chapter1.LocalCompletionComparison_Orbits
import Masullo.PartIV.Chapter1.LocalCompletionComparison_GenericUniform_Imports

/-! Uniformity of an algebraic function on the generic puncture.
Take the equation on one field test. A common domain chart and its finite
étale algebra propagate the equation to every other test. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory Filter LocalChart
open scoped TensorProduct

universe u

section Fibres

-- The rank argument for integral bands in LocalCompletionRestriction applies
-- to any domain chart and any nonzero base change.
private theorem band_subsingleton {R S L : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [AddCommGroup L] [Module R L] [Module.Finite R L]
    [Module.Flat R L] [Subsingleton (S ⊗[R] L)] : Subsingleton L := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum S))
  have h := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := S) (M := S ⊗[R] L)) q
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at h
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := L)).mp
  funext p
  let o : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have ho (r : PrimeSpectrum R) : o ≤ r := (bot_le : (⊥ : Ideal R) ≤ r.asIdeal)
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho p)).symm.trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho _)).trans h)

-- An idempotent is detected by any nonempty fibre.
private theorem band_idempotent {R S A : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Module.Finite R A] {e : A} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : S ⊗[R] A) = 0) : e = 0 := by
  let I : Ideal A := Ideal.span {1 - e}
  let L := A ⧸ I
  have : IsLocalization.Away e L :=
    IsLocalization.away_of_isIdempotentElem he Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale A L := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R L := Algebra.Etale.comp R A L
  let q : A →ₐ[R] L := Ideal.Quotient.mkₐ R I
  have : Module.Finite R L := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have hq : q e = 1 := by
    have h : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R S) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h
  have : Subsingleton (S ⊗[R] L) := subsingleton_of_zero_eq_one h.symm
  have : Subsingleton L := band_subsingleton (R := R) (S := S)
  have hI : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hI
  have hy := congrArg (e * ·) hx
  rwa [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hy

variable {R S T K₀ : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [CommRing T] [Algebra R T] [Algebra.Etale R T]
    [Module.Finite R T] [Field K₀]

private theorem reduced (R T : Type u) [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] [Algebra.Etale R T] : IsReduced T := by
  let J := FractionRing R
  have : IsReduced (J ⊗[R] T) := Algebra.FormallyUnramified.isReduced_of_field J _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := R) (A := J) (B := T))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R J))

-- An element of a reduced Artinian ring generates an idempotent ideal.
private theorem regular {B : Type u} [CommRing B] [IsArtinianRing B] [IsReduced B] (x : B) :
    ∃ y, x * y * x = x := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  have he : x ^ n * (x * y - 1) = 0 := by
    rw [smul_eq_mul, smul_eq_mul, pow_succ, mul_assoc] at hy
    rw [mul_sub, sub_eq_zero, hy]
  have hn : IsNilpotent (x * (x * y - 1)) := by
    refine ⟨n + 1, ?_⟩
    rw [mul_pow, pow_succ' x, pow_succ (x * y - 1), mul_assoc,
      mul_comm ((x * y - 1) ^ n), ← mul_assoc (x ^ n), he, zero_mul, mul_zero]
  have h := IsReduced.eq_zero _ hn
  rw [mul_sub, mul_one, sub_eq_zero, mul_comm x (x * y)] at h
  exact ⟨y, h⟩

private theorem detect_equation (i : K₀ →+* T) {x : T} (hx : i.IsIntegralElem x)
    (P : Polynomial K₀) (h : (1 : S) ⊗ₜ[R] (P.eval₂ i x) = 0) :
    P.eval₂ i x = 0 := by
  let _ := i.toAlgebra
  have : IsReduced T := reduced R T
  let B := Algebra.adjoin K₀ ({x} : Set T)
  have : Module.Finite K₀ B := ⟨B.toSubmodule.fg_top.mpr
    (IsIntegral.fg_adjoin_singleton (show IsIntegral K₀ x from hx))⟩
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have : IsArtinianRing B := isArtinian_of_tower K₀ inferInstance
  let z : B := ⟨P.eval₂ i x, Polynomial.aeval_mem_adjoin_singleton K₀ x⟩
  obtain ⟨y, hy⟩ := regular z
  have he : IsIdempotentElem (z * y) := by
    show z * y * (z * y) = z * y
    rw [← mul_assoc, hy]
  have hz : (z : T) * (y : T) = 0 := by
    apply band_idempotent (R := R) (S := S) (he.map B.val)
    change (1 : S) ⊗ₜ[R] ((z : T) * (y : T)) = 0
    rw [← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul,
      show (1 : S) ⊗ₜ[R] (z : T) = 0 from h, zero_mul]
  have hh : (z : T) * (y : T) * (z : T) = z := congrArg B.val hy
  rw [hz, zero_mul] at hh
  exact hh.symm

private theorem equation (i : K₀ →+* T) [PerfectField K₀] [IsReduced T] {x : T}
    (hx : i.IsIntegralElem x) :
    ∃ P : Polynomial K₀, P.Monic ∧ P.Separable ∧ P.eval₂ i x = 0 := by
  let _ := i.toAlgebra
  have h : IsIntegral K₀ x := hx
  exact ⟨minpoly K₀ x, minpoly.monic h, PerfectField.separable_iff_squarefree.mpr
    ((minpoly.isRadical K₀ x).squarefree (minpoly.ne_zero h)), minpoly.aeval K₀ x⟩

end Fibres

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H

section Charts

-- Use the same cofinal annuli as LocalCompletionComparison_Connected,
-- keeping the eventual bound so that two tests fit on the same chart.
private theorem mixed_ratio {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a b : S.carrier) (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ S.plus, a ^ n = b * c := by
  obtain ⟨u, hu⟩ := hb.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ha
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private theorem eventual_factors (T : TowerParameter D.w M) (U : X M (generic D)) :
    ∀ᶠ n : ℕ in atTop, ∀ ha : 0 < (n : ℚ)⁻¹, ∀ hab : (n : ℚ)⁻¹ < n,
      Factors T U.toIntegralLocalTest (.mixed (n : ℚ)⁻¹ n ha hab) := by
  have hp := (generic_iff (D := D) U.toIntegralLocalTest).mp ⟨U, rfl⟩
  have hπ : IsTopologicallyNilpotent (U.toV D.w.π) := by
    rw [← RingHom.congr_fun U.comm D.w.π]
    have hn : IsTopologicallyNilpotent (D.w.π : K) :=
      Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
    let j : K →+* U.test.carrier := U.coeff
    exact hn.map (show Continuous j from U.cont)
  have ht := T.punctured U.toIntegralLocalTest
  filter_upwards [eventually_gt_atTop 0, mixed_ratio U.test _ _ hπ ht.isUnit,
    mixed_ratio U.test _ _ ht.isTopologicallyNilpotent hp] with n hn h₁ h₂
  intro ha hab
  simp only [Factors, Rat.inv_natCast_num_of_pos hn, Rat.inv_natCast_den_of_pos hn,
    Int.toNat_one, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, h₂⟩

private theorem generic_arrow (W U : X M (generic D))
    (f : IntegralLocalTest.Hom W.toIntegralLocalTest U.toIntegralLocalTest) :
    Nonempty (Arrow (Zη D) W U) := by
  obtain ⟨a, -, hφ⟩ := (arrow_laws (Q := Zη D) U).1
  refine ⟨⟨a.a, a.allowed, f.hom, ?_, ?_⟩⟩
  · let w : K →+* W.test.carrier := W.coeff
    let u : K →+* U.test.carrier := U.coeff
    show f.hom.toRingHom.comp w = u
    apply IsLocalization.ringHom_ext (nonZeroDivisors V)
    have hW : w.comp (algebraMap V K) = W.toV := W.comm
    have hU : u.comp (algebraMap V K) = U.toV := U.comm
    rw [RingHom.comp_assoc, hW, hU]
    exact f.comm_toV
  · have h := a.point
    rw [hφ, PuncturedTowerPoint.map_id] at h
    exact f.map_pt.trans h

private theorem common_chart (U W : X M (Zη D).base) :
    ∃ T : X M (Zη D).base, IsDomain T.test.carrier ∧ Nonempty (Arrow (Zη D) T U) ∧
      Nonempty (Arrow (Zη D) T W) := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨n, hn, hu, hw⟩ := ((eventually_gt_atTop 1).and
    ((eventual_factors T U).and (eventual_factors T W))).exists
  have h : (1 : ℚ) < n := by exact_mod_cast hn
  have ha := inv_pos.mpr (zero_lt_one.trans h)
  have hab := (inv_lt_one_of_one_lt₀ h).trans h
  obtain ⟨A⟩ := laurentChart_nonempty (baseField D.w) (.mixed (n : ℚ)⁻¹ n ha hab)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  obtain ⟨P, hP, -⟩ := x.mixed
  let Z : X M (generic D) := ⟨P.integral, P.toK, P.continuous_toK, P.toK_map_plus, rfl⟩
  have hdom : IsDomain P.integral.test.carrier := by
    rw [hP]
    exact A.domain
  have hf (Y : X M (generic D))
      (hy : Factors T Y.toIntegralLocalTest (.mixed (n : ℚ)⁻¹ n ha hab)) :
      Nonempty (Arrow (Zη D) Z Y) := by
    have hh : Nonempty (IntegralLocalTest.Hom P.integral Y.toIntegralLocalTest) := by
      rw [hP]
      exact (x.factor_iff _).mp hy
    exact generic_arrow Z Y hh.some
  exact ⟨Z, hdom, hf U (hu ha hab), hf W (hw ha hab)⟩

end Charts

section Propagation

variable (Y : Cover M (Zη D)) {U W : X M (Zη D).base}

private def base (U : X M (Zη D).base) : K →+* (Y.alg U).obj :=
  (algebraMap U.test.carrier _).comp U.coeff

private theorem pull_base (a : Arrow (Zη D) U W) :
    (Y.pull a).comp (base Y U) = base Y W := by
  let _ := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian a
  apply RingHom.ext
  intro r
  rw [RingHom.comp_apply, ← he]
  calc
    _ = e (((U.coeff r) • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one (U.coeff r))).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact (e.commutes _).trans (congrArg (algebraMap W.test.carrier _)
        (RingHom.congr_fun a.coeff r))

private theorem descend_zero [IsDomain U.test.carrier] [Nontrivial W.test.carrier]
    (a : Arrow (Zη D) U W) (x : (Y.alg U).obj) (hx : (base Y U).IsIntegralElem x)
    (P : Polynomial K) (hp : P.eval₂ (base Y W) (Y.pull a x) = 0) :
    P.eval₂ (base Y U) x = 0 := by
  let _ := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian a
  apply detect_equation (R := U.test.carrier) (S := W.test.carrier) _ hx
  apply e.injective
  rw [he, Polynomial.hom_eval₂, pull_base, hp, map_zero]

/-- Paper: Complete IV.1.6.3, p. 392. For an arithmetic function that is
integral on each test, one separable equation at a field point suffices
on the whole generic quotient. -/
theorem uniform_section (q : Point M (Zη D)) (s : ∀ U, (Y.alg U).obj)
    (hs : ∀ {U W} (a : Arrow (Zη D) U W), Y.pull a (s U) = s W)
    (hi : ∀ U, ((algebraMap U.test.carrier _).comp U.coeff).IsIntegralElem (s U)) :
    ∃ t : Cover.AlgebraicSection (RingHom.id K) Y, ∀ U, t.val U = s U := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  have : IsDomain q.x.test.carrier := q.rank.1.isDomain
  have : IsReduced (Y.alg q.x).obj := reduced q.x.test.carrier _
  obtain ⟨P, hm, hsep, hp⟩ := equation (base Y q.x) (x := s q.x) (hi q.x)
  refine ⟨⟨P, hm, hsep, s, hs, ?_⟩, fun _ ↦ rfl⟩
  intro U
  obtain ⟨T, ht, ⟨a⟩, ⟨b⟩⟩ := common_chart q.x U
  have hz := descend_zero Y a (s T) (hi T) P (by rw [hs]; exact hp)
  have h := congrArg (Y.pull b) hz
  rw [Polynomial.hom_eval₂, pull_base, hs, map_zero] at h
  exact h

end Propagation

end Masullo.PartIV.Chapter1.LocalCompletion.GenericDescent
