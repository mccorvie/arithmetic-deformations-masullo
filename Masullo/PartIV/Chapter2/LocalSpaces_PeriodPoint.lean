module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.Integers
import Masullo.PartIV.Chapter2.LocalSpaces_PeriodPoint_Imports

/-! Construction of the complex period point used by the local space witnesses. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Opposite

section ResidueConstants

private theorem iterate_frobenius_fixed_mul {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [CharP R p] {x : R} {n : ℕ}
    (hx : iterateFrobenius R p n x = x) (m : ℕ) :
    iterateFrobenius R p (n * m) x = x := by
  rw [iterateFrobenius_mul_apply, Function.iterate_fixed hx]

private theorem algebraic_closure_frobenius_period (p : ℕ) [Fact p.Prime]
    (x : AlgebraicClosure (ZMod p)) :
    ∃ n : ℕ, 0 < n ∧ iterateFrobenius _ p n x = x := by
  let L := IntermediateField.adjoin (ZMod p) ({x} : Set (AlgebraicClosure (ZMod p)))
  let y : L := ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  let : FiniteDimensional (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let n := Module.finrank (ZMod p) L
  have h := @Module.card_eq_pow_finrank (ZMod p) L _ _ _ _ _
  rw [ZMod.card] at h
  have hy : y ^ p ^ n = y := h ▸ FiniteField.pow_card y
  have hy' : L.subtype y ^ p ^ n = L.subtype y := by
    rw [← map_pow, hy]
  exact ⟨n, Module.finrank_pos, hy'⟩

-- For a nil reduction kernel each residue element over the prime field has
-- a unique Frobenius-periodic lift. Periodicity is preserved by ring operations.
private theorem lift_algebraic_residue {p : ℕ} [Fact p.Prime]
    {R k : Type*} [CommRing R] [CharP R p] [Field k] [CharP k p] [IsAlgClosed k]
    (red : R →+* k) (sur : Function.Surjective red)
    (nil : ∀ x, red x = 0 → IsNilpotent x) :
    Nonempty (AlgebraicClosure (ZMod p) →+* R) := by
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  let e : AlgebraicClosure (ZMod p) →ₐ[ZMod p] k := IsAlgClosed.lift
  let Periodic (y : R) := ∃ n : ℕ, 0 < n ∧ iterateFrobenius R p n y = y
  have unique {x y : R} (hx : Periodic x) (hy : Periodic y) (h : red x = red y) : x = y := by
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    have hxy : iterateFrobenius R p (n * m) (x - y) = x - y := by
      rw [map_sub, iterate_frobenius_fixed_mul hx, Nat.mul_comm n m,
        iterate_frobenius_fixed_mul hy]
    obtain ⟨l, hl⟩ := nil (x - y) (by rw [map_sub, h, sub_self])
    have hen : l ≤ p ^ (n * m * l) := calc
      l ≤ n * m * l := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hm)
      _ ≤ p ^ (n * m * l) := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have he : iterateFrobenius R p (n * m * l) (x - y) = 0 :=
      pow_eq_zero_of_le hen hl
    exact sub_eq_zero.mp ((iterate_frobenius_fixed_mul hxy l).symm.trans he)
  have ex (x : AlgebraicClosure (ZMod p)) : ∃ y : R, red y = e x ∧ Periodic y := by
    obtain ⟨n, hn, hx⟩ := algebraic_closure_frobenius_period p x
    obtain ⟨z, hz⟩ := sur (e x)
    have hc : red (iterateFrobenius R p n z - z) = 0 := by
      rw [map_sub, red.map_iterateFrobenius, hz]
      exact sub_eq_zero.mpr ((e.toRingHom.map_iterateFrobenius p x n).symm.trans
        (congrArg e hx))
    obtain ⟨l, hl⟩ := nil _ hc
    let y := iterateFrobenius R p (n * l) z
    refine ⟨y, ?_, n, hn, ?_⟩
    · dsimp only [y]
      rw [red.map_iterateFrobenius, hz]
      exact (e.toRingHom.map_iterateFrobenius p x (n * l)).symm.trans
        (congrArg e (iterate_frobenius_fixed_mul hx l))
    · have hle : l ≤ p ^ (n * l) :=
        (Nat.le_mul_of_pos_left _ hn).trans ((Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
      have he : iterateFrobenius R p (n * l) (iterateFrobenius R p n z - z) = 0 :=
        pow_eq_zero_of_le hle hl
      rw [map_sub, ← iterateFrobenius_add_apply, add_comm (n * l) n, iterateFrobenius_add_apply] at he
      exact sub_eq_zero.mp he
  choose lift hl hper using ex
  refine ⟨{ toFun := lift
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ }⟩
  · exact unique (hper 1) ⟨1, Nat.one_pos, map_one _⟩ (by rw [hl, map_one, map_one])
  · intro x y
    apply unique (hper _)
    · obtain ⟨n, hn, hx⟩ := hper x
      obtain ⟨m, hm, hy⟩ := hper y
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      rw [map_mul, iterate_frobenius_fixed_mul hx, Nat.mul_comm n m,
        iterate_frobenius_fixed_mul hy]
    · rw [hl, map_mul e, map_mul red, hl, hl]
  · exact unique (hper 0) ⟨1, Nat.one_pos, map_zero _⟩ (by rw [hl, map_zero, map_zero])
  · intro x y
    apply unique (hper _)
    · obtain ⟨n, hn, hx⟩ := hper x
      obtain ⟨m, hm, hy⟩ := hper y
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      rw [map_add, iterate_frobenius_fixed_mul hx, Nat.mul_comm n m,
        iterate_frobenius_fixed_mul hy]
    · rw [hl, map_add e, map_add red, hl, hl]

end ResidueConstants

section PeriodPointConstruction

open scoped nonZeroDivisors

variable {p : ℕ} [Fact p.Prime]

/-- The integral ring of the completed algebraic closure is the ring of
integers of its norm valuation. -/
theorem complexNormIntegers (p : ℕ) [Fact p.Prime] :
    (NormedField.valuation (K := ℂ_[p])).Integers 𝓞_ℂ_[p] := by
  have hn (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
      Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
      ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
    exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm
  have h (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ NormedField.valuation x ≤ 1 := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hn x
  exact ⟨Subtype.val_injective, fun x ↦ (h x).mp x.property,
    fun {x} hx ↦ ⟨⟨x, (h x).mpr hx⟩, rfl⟩⟩

private theorem complexResidueEmbedding (p : ℕ) [Fact p.Prime] :
    letI := Fact.mk (period_prime_nonunit p)
    Nonempty (AlgebraicClosure (ZMod p) →+* PreTilt 𝓞_ℂ_[p] p) := by
  let O := 𝓞_ℂ_[p]
  let : Fact (¬ IsUnit (p : O)) := ⟨period_prime_nonunit p⟩
  let k := IsLocalRing.ResidueField O
  have hspan : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O :=
    (Ideal.span_singleton_le_iff_mem _).mpr (show (p : O) ∈ IsLocalRing.maximalIdeal O from
      period_prime_nonunit p)
  let red : ModP O p →+* k := Ideal.Quotient.factor hspan
  let : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by
      have hz : (p : ModP O p) = 0 := CharP.cast_eq_zero _ _
      rw [← map_natCast red, hz, map_zero])
  let : IsIntegrallyClosed O := (PadicComplexInt.integers p).isIntegrallyClosed
  let : TauCeti.IsAbsolutelyIntegrallyClosed O :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  have hnil (x : ModP O p) (hx : red x = 0) : IsNilpotent x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show red (Ideal.Quotient.mk _ a) = IsLocalRing.residue O a from rfl,
      IsLocalRing.residue_eq_zero_iff] at hx
    have ha := (complexNormIntegers p).norm_algebraMap_lt_one_iff.mpr
      ((IsLocalRing.mem_maximalIdeal a).mp hx)
    obtain ⟨n, hn⟩ := (complexNormIntegers p).mem_radical_span_singleton_of_norm_lt_one ha
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : O) ≠ 0)
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  have hsur : Function.Surjective red := fun z => by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := O) z
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  obtain ⟨f⟩ := lift_algebraic_residue red hsur hnil
  exact ⟨Perfection.lift p _ _ f⟩

private theorem complexIntegralPerfectoid (P : DeRhamPeriods p) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p 𝓞_ℂ_[p] := by
  let O := 𝓞_ℂ_[p]
  let : IsIntegrallyClosed O := (PadicComplexInt.integers p).isIntegrallyClosed
  let : TauCeti.IsAbsolutelyIntegrallyClosed O :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  have roots (a : O) : ∃ b : O, b ^ p = a :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  let : Fact (¬ IsUnit (p : O)) := ⟨period_prime_nonunit p⟩
  let := P.complete
  have hθ : RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {P.witt P.ξ} := by
    ext x
    obtain ⟨y, rfl⟩ := P.witt.surjective x
    rw [RingHom.mem_ker, ← P.theta_spec, ← RingHom.mem_ker, P.ker_theta,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, map_dvd_iff P.witt]
  refine { exists_adic_element := ?_
           frobenius_surjective := ?_
           theta_kernel_principal := fun _ _ => ⟨⟨P.witt P.ξ, hθ⟩⟩ }
  · obtain ⟨b, hb⟩ := roots (p : O)
    refine ⟨b, by rw [hb], (complexNormIntegers p).isAdicComplete_span_singleton ?_⟩
    apply (complexNormIntegers p).norm_algebraMap_lt_one_iff.mpr
    intro h
    apply period_prime_nonunit p
    rw [← hb]
    exact h.pow _
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := roots a
    exact ⟨Ideal.Quotient.mk _ b, (map_pow _ _ _).symm.trans (congrArg (Ideal.Quotient.mk _) hb)⟩

private theorem periodCompleteRegular (P : DeRhamPeriods p) :
    IsAdicComplete (Ideal.span {P.inc P.ξ}) P.B ∧ IsRegular (P.inc P.ξ) := by
  let L := Localization.Away (p : P.A)
  let u := algebraMap P.A L
  let J : Ideal L := Ideal.span {u P.ξ}
  have hj : (Ideal.span {P.ξ}).map u = J := by
    rw [Ideal.map_span, Set.image_singleton]
  let t := u P.ξ
  let : IsDomain P.A := P.witt_reduction.1
  have hξ : P.ξ ≠ 0 := fun h => P.witt_reduction.2.2 (h ▸ Ideal.zero_mem _)
  have ht : IsRegular t := isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : P.A)) L
      (mem_nonZeroDivisors_iff_ne_zero.mpr hξ))
  have h := P.completion
  change ∃ e : AdicCompletion ((Ideal.span {P.ξ}).map u) L ≃+* P.B,
    ∀ a : P.A, e (AdicCompletion.of ((Ideal.span {P.ξ}).map u) L (u a)) = P.inc a at h
  rw [hj] at h
  obtain ⟨e, he⟩ := h
  have hp : e (algebraMap L (AdicCompletion J L) t) = P.inc P.ξ := he P.ξ
  have hc := AdicCompletion.isAdicComplete_self J (Submodule.fg_span_singleton t)
  have hd := (IsAdicComplete.congr_ringEquiv _ e).mpr hc
  have hJ : J = Ideal.span {t} := rfl
  have hjB : J.map (algebraMap L (AdicCompletion J L)) =
      Ideal.span {algebraMap L (AdicCompletion J L) t} := by
    exact (congrArg (Ideal.map (algebraMap L (AdicCompletion J L))) hJ).trans
      (by rw [Ideal.map_span, Set.image_singleton])
  rw [hjB, Ideal.map_span, Set.image_singleton] at hd
  refine ⟨?_, ?_⟩
  · exact hp ▸ hd
  rw [← hp]
  have hr : IsRegular (algebraMap L (AdicCompletion J L) t) := ht.adicCompletion
  refine (Commute.isRegular_iff (fun b => Commute.all _ b)).mpr ?_
  intro a b h
  apply e.symm.injective
  apply hr.left
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h

/-- Paper: Complete IV.2.8.2, p. 435. The given ordinary periods define
a geometric test with compatible Witt, de Rham and coefficient maps. -/
theorem complexPeriodPoint (P : DeRhamPeriods p) : Nonempty (PeriodPoint P) := by
  let O := 𝓞_ℂ_[p]
  let : Fact (¬ IsUnit (p : O)) := ⟨period_prime_nonunit p⟩
  let : IsAdicComplete (Ideal.span {(p : O)}) O := P.complete
  let : TauCeti.Perfectoid.IsIntegralPerfectoid p O := complexIntegralPerfectoid P
  let : ValuationRing O := inferInstanceAs (ValuationRing 𝓞_ℂ_[p])
  let : IsFractionRing O ℂ_[p] := (PadicComplexInt.integers p).isFractionRing
  have hp : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let : IsIntegrallyClosed O := (PadicComplexInt.integers p).isIntegrallyClosed
  let : IsLocalization.Away (p : O) ℂ_[p] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
  let : IsFractionRing O (Localization.Away (p : O)) :=
    IsLocalization.isLocalization_of_algEquiv _ (IsLocalization.algEquiv (Submonoid.powers (p : O))
      ℂ_[p] (Localization.Away (p : O)))
  let ξ := P.witt P.ξ
  have hk : RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {ξ} := by
    ext x
    obtain ⟨a, rfl⟩ := P.witt.surjective x
    rw [RingHom.mem_ker, ← P.theta_spec, ← RingHom.mem_ker, P.ker_theta,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, map_dvd_iff P.witt]
  let inc := P.inc.comp P.witt.symm.toRingHom
  have hinc : inc ξ = P.inc P.ξ := congrArg P.inc (P.witt.symm_apply_apply P.ξ)
  have hcomp : IsPeriodCompletion p (Ideal.span {ξ}) inc := by
    obtain ⟨e, he⟩ := P.completion
    let A := WittVector p (PreTilt O p)
    let L₁ := Localization.Away (p : A)
    let L₂ := Localization.Away (p : P.A)
    have hs : (Submonoid.powers (p : A)).map P.witt.symm.toMonoidHom =
        Submonoid.powers (p : P.A) := by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (map_natCast P.witt.symm p)
    let w := IsLocalization.ringEquivOfRingEquiv L₁ L₂ P.witt.symm hs
    have hi (a : A) : w (algebraMap A L₁ a) = algebraMap P.A L₂ (P.witt.symm a) :=
      IsLocalization.ringEquivOfRingEquiv_eq hs a
    let : Algebra A L₂ := ((algebraMap P.A L₂).comp P.witt.symm.toRingHom).toAlgebra
    let w' : L₁ ≃ₐ[A] L₂ := AlgEquiv.ofCommutes w hi
    have hw : (Ideal.map (algebraMap A L₁) (Ideal.span {ξ})).map w' =
        (Ideal.span {P.ξ}).map (algebraMap P.A L₂) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
        Ideal.map_span, Set.image_singleton]
      apply congrArg (fun a => Ideal.span {a})
      exact (hi ξ).trans (congrArg (algebraMap P.A L₂) (P.witt.symm_apply_apply P.ξ))
    refine ⟨(AdicCompletion.congrₐ w' hw).toRingEquiv.trans e, fun a => ?_⟩
    exact (congrArg e (AdicCompletion.congrₐ_of w' hw (algebraMap A L₁ a))).trans
      ((congrArg (e ∘ AdicCompletion.of _ L₂) (hi a)).trans (he _))
  obtain ⟨e⟩ := complexResidueEmbedding p
  let W := WittVector p (AlgebraicClosure (ZMod p))
  let Q := FractionRing W
  have : IsLocalization.Away (p : W) Q :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
      (WittVector.irreducible (k := AlgebraicClosure (ZMod p)) p).ne_zero _
  let g := inc.comp (WittVector.map e)
  have hg : IsUnit (g (p : W)) := by
    simp only [g, inc, map_natCast]
    have hh := IsUnit.map (algebraMap ℚ_[p] P.B) (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0))
    rw [map_natCast] at hh
    exact hh
  let unram : Q →+* P.B := IsLocalization.Away.lift (p : W) hg
  let zp := P.inc.comp (algebraMap ℤ_[p] P.A)
  let wZ := (WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt O p))).comp
    (WittVector.fromPadicInt p)
  have : IsHausdorff (Ideal.span {(p : WittVector p (PreTilt O p))}) (WittVector p (PreTilt O p)) :=
    inferInstance
  have hφ := PadicInt.ringHom_eq_of_isHausdorff (WittVector.frobenius.comp wZ) wZ
  have hzp : inc.comp wZ = zp := by
    have h := PadicInt.ringHom_eq_of_isHausdorff wZ (P.witt.toRingHom.comp (algebraMap ℤ_[p] P.A))
    rw [h]
    exact RingHom.ext fun x => congrArg P.inc (P.witt.symm_apply_apply _)
  let Z : LegTest p :=
    { O := O
      closed := (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp ‹IsIntegrallyClosed O›
      regular := isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
      residue := e
      ξ := ξ
      kernel := hk
      R := P.B
      inc := inc
      completion := hcomp
      separated := hinc.symm ▸ (periodCompleteRegular P).1
      parameter := hinc.symm ▸ (periodCompleteRegular P).2
      K := P.K
      away := hinc.symm ▸ P.away
      unram := unram
      unram_witt := fun a => IsLocalization.Away.lift_eq _ hg a
      zp := zp
      integral := fun a => by
        refine ⟨wZ a, RingHom.congr_fun hzp a, RingHom.congr_fun hφ a, fun n => ?_⟩
        let m := (PadicInt.toZModPow n a).val
        have hm : (p : ℤ_[p]) ^ n ∣ a - m := by
          rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
            ZMod.natCast_zmod_val, sub_self]
        exact ⟨m, hm, by simpa only [map_pow, map_natCast, map_sub] using map_dvd wZ hm⟩ }
  have geom : Z.Geometric := by
    let eO := IsLocalization.algEquiv (nonZeroDivisors O) (FractionRing O) ℂ_[p]
    refine ⟨inferInstanceAs (IsDomain O), ‹ValuationRing O›, IsAlgClosed.of_ringEquiv _ _ eO.symm.toRingEquiv, ?_⟩
    have : IsLocalization.Away (p : O) (FractionRing O) :=
      TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
    intro x
    obtain ⟨m, a, h⟩ := IsLocalization.Away.surj (p : O) x
    refine ⟨m, a, ?_⟩
    rw [mul_comm]
    simpa only [map_natCast] using h
  refine ⟨{ test := Z
            geometric := geom
            integers := RingEquiv.refl _
            plus := RingEquiv.refl _
            field := RingEquiv.refl _
            witt := ?_
            square := RingHom.id_comp _ |>.trans (RingHom.comp_id _).symm
            zp := RingHom.id_comp _
            embedding := P.res.toRingHom.comp unram
            residue := by rfl }⟩
  intro x
  have hmap : PreTilt.map p (RingEquiv.refl O).toRingHom = RingHom.id _ :=
    PreTilt.map_id p
  change P.inc x = inc (WittVector.map (PreTilt.map p (RingEquiv.refl O).toRingHom) (P.witt x))
  rw [hmap, WittVector.map_id, RingHom.id_apply]
  exact congrArg P.inc (P.witt.symm_apply_apply x).symm

end PeriodPointConstruction

end Masullo.PartIV.Shtukas
