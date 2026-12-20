module

public import Masullo.AppendixA.AffineDiagram.PullbackSpans
import Masullo.AppendixA.AffineDiagram.PullbackSpansExact_Imports

public section
noncomputable section

namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped BigOperators

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Ord[" A "," m "]" =>
  System.limit (pdSystem (DividedPowerRing.dividedPowers
    (Crystalline.DividedPowerEnvelope.object (ordEnvMod A m))))
local notation "OrdLoc[" A "," m "]" => Localization.Away ((Nat.factorial m : ℕ) : Ord[A,m])

section UnitHelpers

/-- In a ring where `h` is nilpotent, the `q`-integer `[j]_q` is a unit as soon as `j` is. -/
private theorem pse336_isUnit_qInt {A : Type*} [CommRing A] (f : S →+* A) (j n : ℕ)
    (hh : f h ^ n = 0) (hj : IsUnit (j : A)) : IsUnit (f (qInt j)) := by
  have hq : (f Polynomial.X - 1) ^ n = 0 := by
    simpa only [h, map_sub, map_one] using hh
  have hd : f Polynomial.X - 1 ∣ f (qInt j) - j := by
    have hd₁ : f Polynomial.X - 1 ∣ ∑ i ∈ Finset.range j, (f Polynomial.X ^ i - 1) :=
      Finset.dvd_sum fun i _ ↦ by
        simpa only [one_pow] using sub_dvd_pow_sub_pow (f Polynomial.X) 1 i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hd₁
    simpa only [Masullo.ADII.qInt_eq_sum, map_sum, map_pow] using hd₁
  obtain ⟨b, hb⟩ := hd
  have hn : IsNilpotent (f (qInt j) - j) := ⟨n, by rw [hb, mul_pow, hq, zero_mul]⟩
  simpa only [add_sub_cancel] using hn.isUnit_add_left_of_commute hj (Commute.all _ _)

/-- `hᵐ` vanishes in the factorial completion of the ordinary envelope modulo `hᵐ`. -/
private theorem pse336_ordEnvModOf_h_pow {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : ADI.Presentation A R) (m : ℕ) :
    ordEnvModOf U m (algebraMap S A h) ^ m = 0 := by
  have h0 : rmMk A m (algebraMap S A h ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
  rw [← map_pow]
  exact (congrArg (fun x ↦ (pdSystem (ordEnvMod U m).object.dividedPowers).of
    ((ordEnvMod U m).algebraMap.toRingHom x)) h0).trans (by rw [map_zero, map_zero])

/-- The divisors of `m!` are invertible after inverting `m!`. -/
private theorem pse336_isUnit_of_dvd {A : Type*} [CommRing A] {m j : ℕ}
    (hj : j ∣ m.factorial) :
    IsUnit (j : Localization.Away ((m.factorial : ℕ) : A)) := by
  have hu : IsUnit ((m.factorial : ℕ) : Localization.Away ((m.factorial : ℕ) : A)) := by
    have hu' : IsUnit (algebraMap A (Localization.Away ((m.factorial : ℕ) : A))
        ((m.factorial : ℕ) : A)) := IsLocalization.Away.algebraMap_isUnit _
    rwa [map_natCast] at hu'
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hj) hu

end UnitHelpers

section Expansion

variable {Y : AffineChart} (m : ℕ) (U : FramedPresentation Y.chart)

/-- Paper: Complete Lemma A.4.2.20, p. 522. For each index in the logarithm in (A.4.2.36),
`j[j]q` is invertible after inverting `m!` at precision `hᵐ`. -/
theorem markedCorrectionLogDenom_isUnit (j : ℕ) (hj : j ∈ Finset.Icc 2 m) :
    IsUnit ((j : OrdLoc[U.data,m]) *
      algebraMap Ord[U.data,m] OrdLoc[U.data,m]
        (ordEnvModOf U.data m (algebraMap S P[U.vars] (qInt j)))) := by
  have hj' : IsUnit (j : OrdLoc[U.data,m]) := pse336_isUnit_of_dvd
    (Nat.dvd_factorial (by have := (Finset.mem_Icc.mp hj).1; lia) (Finset.mem_Icc.mp hj).2)
  refine hj'.mul (pse336_isUnit_qInt (((algebraMap Ord[U.data,m] OrdLoc[U.data,m]).comp
    (ordEnvModOf U.data m)).comp (algebraMap S P[U.vars])) j m ?_ hj')
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow, pse336_ordEnvModOf_h_pow, map_zero]

/-- Paper: Complete Lemma A.4.2.20, p. 522. The factorials in the truncated exponential in
(A.4.2.36) are invertible after inverting `m!`. -/
theorem markedCorrectionExpDenom_isUnit (k : Fin m) :
    IsUnit ((k.val.factorial : ℕ) : OrdLoc[U.data,m]) :=
  pse336_isUnit_of_dvd (Nat.factorial_dvd_factorial k.isLt.le)

/-- Paper: Complete Lemma A.4.2.20, p. 522. The ordinary divided power of a chosen equation, mapped
into the factorial completion of the ordinary envelope at precision `hᵐ`. -/
@[expose] def markedOrdinaryPower (i : Fin U.data.arity) (r : ℕ) : Ord[U.data,m] :=
  let E := ordEnvMod U.data m
  (pdSystem E.object.dividedPowers).of
    (E.object.dividedPowers.dpow r (E.algebraMap.toRingHom (rmMk P[U.vars] m (U.data.equation i))))

/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.36). The exponential correction for the
chosen equation `vᵢ`, written as the finite exponential of its degree-`2` through degree-`m`
Adams terms. The logarithm has coefficients divisible by `h`, so its `m`-th power vanishes. -/
@[expose] def markedCorrectionExp (i : Fin U.data.arity) : Polynomial OrdLoc[U.data,m] :=
  let ρ := (algebraMap Ord[U.data,m] OrdLoc[U.data,m]).comp (ordEnvModOf U.data m)
  let logTerm : Polynomial OrdLoc[U.data,m] :=
    ∑ j ∈ (Finset.Icc 2 m).attach,
      Polynomial.monomial j.val
        ((-1) ^ (j.val - 1) *
          ρ (algebraMap S P[U.vars] h ^ (j.val - 1) *
            U.data.lambda.adams j.val (U.data.equation i)) *
          Units.val ((markedCorrectionLogDenom_isUnit m U j.val j.property).unit⁻¹))
  ∑ k : Fin m,
    Polynomial.C (Units.val ((markedCorrectionExpDenom_isUnit m U k).unit⁻¹)) * logTerm ^ k.val

/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.36). The image of a mixed generator
under the ordinary coefficient substitution. For each chosen equation the finite convolution
extracts the required coefficient of the product of the ordinary divided-power series with the
exponential correction. -/
@[expose] def markedOrdinarySymbol (ν : Fin U.data.arity → ℕ) : OrdLoc[U.data,m] :=
  ∏ i, ∑ k ∈ Finset.range (ν i + 1),
    (algebraMap Ord[U.data,m] OrdLoc[U.data,m] (markedOrdinaryPower m U i (ν i - k))) *
      (markedCorrectionExp m U i).coeff k

/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.36). The cleared comparison sends every
mixed generator to its specified ordinary divided-power expansion times the clearing power. -/
@[expose] def IsMarkedCoeffExpansion (C : MarkedCoeffComparison m U) : Prop :=
  ∀ ν : Fin U.data.arity → ℕ,
    algebraMap Ord[U.data,m] OrdLoc[U.data,m]
        (BoundedComparison.f C (Submodule.Quotient.mk (U.data.toCompleted (U.data.generator ν)))) =
      ((m.factorial ^ BoundedComparison.a C : ℕ) : OrdLoc[U.data,m]) * markedOrdinarySymbol m U ν

end Expansion

open scoped Pointwise in
/-- Paper: Complete Lemma A.3.3.7, p. 472. The source of the coefficient comparison for
Lemma A.4.2.20 is the factorial limit at fixed `h`-precision. A completed algebraic
coefficient in the quotient maps to its residues in the fixed-precision tower. -/
theorem markedCoeffSourceEquiv {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ+) :
    let L := (algebraMap S P[U.vars] h ^ (m : ℕ)) •
      (⊤ : Submodule P[U.vars] U.data.completedModule)
    let F := fun n ↦ U.data.level (m : ℕ) (n + 1)
    let anti : Antitone F := fun _ _ hle ↦ U.data.level_anti le_rfl (Nat.succ_le_succ hle)
    ∃ e : (U.data.completedModule ⧸ L) ≃ₗ[P[U.vars]] System.sections F anti,
      ∀ v n, (e (L.mkQ (U.data.toCompleted v))).val n = (F n).mkQ v := by
  intro L F anti
  obtain ⟨_, π, hsurj, hker, hπ⟩ := U.data.exact_diagonal_sections U.regular m
  refine ⟨(Submodule.quotEquivOfEq L (LinearMap.ker π) hker.symm).trans
    (π.quotKerEquivOfSurjective hsurj), ?_⟩
  intro v n
  simpa only [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk] using hπ v n

/-! ### Identification of the comparison on mixed symbols

The bounded comparison already includes the clearing powers and the two continuity
conditions. To identify its values, we first prove that the ordinary factorial completion
is torsion-free over ℤ. We can then use the generating series (A.4.2.36) after rationalizing
and descend the resulting equalities to the localization at `m!`. -/

section EnvelopeFlatHelpers

open Crystalline

private theorem w356_21_dp_bot_morphism {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal B} (d : DividedPowers I) (f : A →+* B) :
    (botDPRing A).dividedPowers.IsDPMorphism d f := by
  refine ⟨(Ideal.map_bot (f := f)).le.trans bot_le, ?_⟩
  intro n x hx
  have hx' : x = 0 := Ideal.mem_bot.mp hx
  subst x
  change d.dpow n (f 0) = f ((dividedPowersBot A).dpow n 0)
  rw [map_zero]
  cases n with
  | zero => rw [d.dpow_zero I.zero_mem, (dividedPowersBot A).dpow_zero (Submodule.zero_mem _), map_one]
  | succ n => rw [d.dpow_eval_zero (Nat.succ_ne_zero n), (dividedPowersBot A).dpow_eval_zero (Nat.succ_ne_zero n), map_zero]

private theorem w356_21_envelope_lift {A B : Type} [CommRing A] [CommRing B] {i : A →+* B}
    {J : Ideal B} {hJ : (botDPRing A).ideal.map i ≤ J}
    (D : DividedPowerEnvelope (botDPRing A) i J hJ) (T : DividedPowerRing.{0})
    (f : B →+* T) (hf : J.map f ≤ T.ideal) :
    ∃ g : DividedPowers.DPMorphism D.object.dividedPowers T.dividedPowers,
      g.toRingHom.comp D.algebraMap.toRingHom = f := by
  let a := DividedPowers.DPMorphism.mk' (w356_21_dp_bot_morphism T.dividedPowers (f.comp i))
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom f hf, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (D.homEquiv T a).symm t
  refine ⟨g.val, ?_⟩
  have he := congrArg Subtype.val ((D.homEquiv T a).apply_symm_apply t)
  rw [D.homEquiv_apply] at he
  exact congrArg IdealPair.Hom.toRingHom he

private theorem envelope_ext_coeff {A : DividedPowerRing.{0}} {B : Type} [CommRing B]
    {i : A →+* B} {J : Ideal B} {hJ : A.ideal.map i ≤ J} (D : DividedPowerEnvelope A i J hJ)
    (T : DividedPowerRing.{0}) (f g : DividedPowers.DPMorphism D.object.dividedPowers T.dividedPowers)
    (he : f.toRingHom.comp D.algebraMap.toRingHom = g.toRingHom.comp D.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext D T f g _ he
  apply DividedPowers.DPMorphism.ext
  funext a
  change f.toRingHom (D.structureMap.toRingHom a) = g.toRingHom (D.structureMap.toRingHom a)
  rw [← D.algebraMap_comp]
  exact DFunLike.congr_fun he (i a)

private theorem int_flat_of_factorials {L : Type} [CommRing L] (f : ℤ →+* L)
    (hn : ∀ n : ℕ, IsUnit (n.factorial : L)) : f.Flat := by
  rw [Subsingleton.elim f (algebraMap ℤ L)]
  have : HasUniqueDiv L := ⟨fun {n} hn' a c he ↦ by
    have hunit : IsUnit (n : L) := isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero hn') le_rfl)) (hn n)
    apply hunit.mul_left_cancel
    simpa only [nsmul_eq_mul] using he⟩
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- Inverting an element of the PD ideal makes every factorial a unit, so the
localization has no integer torsion. -/
private theorem flat_away_pd_element {B : DividedPowerRing.{0}} {b : B} (hb : b ∈ B.ideal) :
    (algebraMap ℤ (Localization.Away b)).Flat := by
  let L := Localization.Away b
  have hu : IsUnit (algebraMap B L b) := IsLocalization.Away.algebraMap_isUnit b
  refine int_flat_of_factorials _ ?_
  intro n
  have he := congrArg (algebraMap B L) (B.dividedPowers.factorial_mul_dpow_eq_pow (n := n) hb)
  rw [map_mul, map_natCast, map_pow] at he
  exact isUnit_of_mul_isUnit_left (he ▸ hu.pow n)

/-- For zero base PD ideals the universal properties give inverse maps. We need
only the embedding from the envelope based on the presenting ring. -/
private theorem envelope_embedding_of_bot_base {K B : Type} [CommRing K] [CommRing B]
    {i : K →+* B} {J : Ideal B} {hJ : (botDPRing K).ideal.map i ≤ J}
    {hJ' : (botDPRing B).ideal.map (RingHom.id B) ≤ J}
    (D : DividedPowerEnvelope (botDPRing K) i J hJ)
    (E : DividedPowerEnvelope (botDPRing B) (RingHom.id B) J hJ') :
    ∃ g : E.object →+* D.object, Function.Injective g ∧
      g.comp E.algebraMap.toRingHom = D.algebraMap.toRingHom := by
  obtain ⟨g, hg⟩ := w356_21_envelope_lift E D.object D.algebraMap.toRingHom D.algebraMap.ideal_comp
  obtain ⟨f, hf⟩ := w356_21_envelope_lift D E.object E.algebraMap.toRingHom E.algebraMap.ideal_comp
  have he := envelope_ext_coeff E E.object (f.comp g) (DividedPowers.DPMorphism.id _) (by
    change f.toRingHom.comp (g.toRingHom.comp E.algebraMap.toRingHom) = E.algebraMap.toRingHom
    rw [hg, hf])
  exact ⟨g.toRingHom, (show Function.LeftInverse f g from DFunLike.congr_fun
    (congrArg DividedPowers.DPMorphism.toRingHom he)).injective, hg⟩

/-- Use flat coordinates near the vanishing locus of the ideal. The complementary
opens are handled by inverting elements of the PD ideal. -/
private theorem flat_envelope_of_local_coordinates {K B : Type} [CommRing K] [CommRing B]
    [Algebra (botDPRing K) B] (hK : (algebraMap ℤ (botDPRing K)).Flat) {J : Ideal B}
    {hJ : (botDPRing K).ideal.map (algebraMap (botDPRing K) B) ≤ J}
    (D : DividedPowerEnvelope (botDPRing K) (algebraMap (botDPRing K) B) J hJ)
    (hc : HasLocalFlatCoordinates (A := botDPRing K) J) :
    Module.Flat ℤ D.object := by
  let A := botDPRing K
  apply RingHom.flat_algebraMap_iff.mp
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso (algebraMap ℤ D.object)
    (D.algebraMap.toRingHom '' (flatCoordinateElements (A := A) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top]) ?_
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, x, hx, hgen⟩ | hmem
  · let D' := dividedPowerEnvelope A (algebraMap A (Localization.Away b))
      (J.map (algebraMap B _)) (map_algebraMap_localization_le hJ b)
    let : Algebra D.object D'.object := (envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
    refine ⟨D'.object, inferInstance, inferInstance, isLocalization_away_envelopeMapOfAlgebra b rfl D D', ?_⟩
    obtain ⟨hx', hr⟩ := exists_ulift_coordinates x hx
    have hflat := flat_structureMap_of_coordinates (x ∘ ULift.down) hx' (by rwa [hr]) D'
    have he : (algebraMap D.object D'.object).comp (algebraMap ℤ D.object) =
        D'.structureMap.toRingHom.comp (algebraMap ℤ A) := Subsingleton.elim _ _
    rw [he]
    exact hK.comp hflat
  · have hmem' := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hmem)
    refine ⟨Localization.Away (D.algebraMap.toRingHom b), inferInstance, inferInstance, inferInstance, ?_⟩
    have he : (algebraMap D.object (Localization.Away (D.algebraMap.toRingHom b))).comp
        (algebraMap ℤ D.object) = algebraMap ℤ _ := Subsingleton.elim _ _
    rw [he]
    exact flat_away_pd_element hmem'

end EnvelopeFlatHelpers

section Regularity

open Crystalline

/-- Reduction modulo `hᵐ` is base change along `S → Sₘ`, hence preserves smoothness. -/
private theorem rm_smooth (A : Type) [CommRing A] [Algebra S A]
    [Algebra.Smooth S A] (m : ℕ) : Algebra.Smooth (Sm m) (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  have hI : I.map (algebraMap S A) = hIdeal A ^ m := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
  let e := Ideal.quotEquivOfEq hI
  have hs : Algebra.Smooth (S ⧸ I) (A ⧸ I.map (algebraMap S A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have he : algebraMap (Sm m) (Rm A m) =
      e.toRingHom.comp (algebraMap (S ⧸ I) (A ⧸ I.map (algebraMap S A))) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective m x
    rfl
  rw [← RingHom.smooth_algebraMap, he]
  exact (RingHom.smooth_algebraMap.mpr hs).comp (RingHom.Smooth.of_bijective e.bijective)

/-- The reduced equations generate the kernel of the reduced surjection. -/
private theorem rmMap_ker {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : Presentation A R) (m : ℕ) :
    (RingHom.ker U.ε.toRingHom).map (rmMk A m) = RingHom.ker (rmMap U.ε m).toRingHom := by
  let q := rmMk A m
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro x hx
    have hx₀ : U.ε x = 0 := RingHom.mem_ker.mp hx
    change rmMap U.ε m (rmMk A m x) = 0
    rw [rmMap_mk, hx₀, map_zero]
  · intro z hz
    obtain ⟨x, rfl⟩ := hq z
    have hx := RingHom.mem_ker.mp hz
    change rmMap U.ε m (rmMk A m x) = 0 at hx
    rw [rmMap_mk] at hx
    change Ideal.Quotient.mk (hIdeal R ^ m) (U.ε x) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hIdeal, Ideal.span_singleton_pow] at hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨y, hy⟩ := U.onto r
    refine (Ideal.mem_map_iff_of_surjective q hq).mpr ⟨x - algebraMap S A h ^ m * y, ?_, ?_⟩
    · apply RingHom.mem_ker.mpr
      change U.ε (x - algebraMap S A h ^ m * y) = 0
      rw [map_sub, map_mul, map_pow, AlgHom.commutes, hy, ← hr, sub_self]
    · have hh : q (algebraMap S A h ^ m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
      simp only [map_sub, map_mul, hh, zero_mul, sub_zero]

/-- A smooth presentation over a ℤ-flat base has ℤ-flat ordinary PD envelope.
Use the zero PD ideal on the base to apply the local coordinate criterion. -/
private theorem smooth_envelope_flat {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra.Smooth K B] [Algebra.Smooth K C] [Module.Flat ℤ K]
    (π : B →ₐ[K] C) (hπ : Function.Surjective π)
    {I : Ideal B} (hI : RingHom.ker π.toRingHom = I)
    {hJ : (botDPRing B).ideal.map (RingHom.id B) ≤ I}
    (E : DividedPowerEnvelope (botDPRing B) (RingHom.id B) I hJ) :
    Module.Flat ℤ E.object := by
  let A := botDPRing K
  let : Algebra A B := ‹Algebra K B›
  let : Algebra A C := ‹Algebra K C›
  have : Algebra.Smooth A B := ‹Algebra.Smooth K B›
  have : Algebra.Smooth A C := ‹Algebra.Smooth K C›
  let z : A ⧸ A.ideal ≃+* A := RingEquiv.quotientBot A
  let : Algebra (A ⧸ A.ideal) C := ((algebraMap A C).comp z.toRingHom).toAlgebra
  have : IsScalarTower A (A ⧸ A.ideal) C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Smooth (A ⧸ A.ideal) C :=
    (RingHom.Smooth.of_bijective (f := z.toRingHom) z.bijective).comp
      (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth A C))
  have hc : HasLocalFlatCoordinates (A := A) I := by
    rw [← hI]
    exact hasLocalFlatCoordinates_ker_of_smooth (A := A) π hπ
  have hK : (algebraMap ℤ A).Flat := RingHom.flat_algebraMap_iff.mpr ‹Module.Flat ℤ K›
  let D := dividedPowerEnvelope A (algebraMap A B) I
    ((Ideal.map_bot (f := algebraMap A B)).le.trans bot_le)
  have := flat_envelope_of_local_coordinates hK D hc
  obtain ⟨g, hg, _⟩ := envelope_embedding_of_bot_base D E
  have : Module.IsTorsionFree ℤ E.object :=
    Function.Injective.moduleIsTorsionFree g hg (fun r x ↦ map_zsmul g r x)
  infer_instance

/-- At precision `hᵐ` the base is free over ℤ since `hᵐ` is monic. -/
private theorem ordEnvMod_flat {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ) :
    Module.Flat ℤ (ordEnvMod U.data m).object := by
  have : Algebra.Smooth S Y.ring := U.data.smooth
  have := rm_smooth P[U.vars] m
  have := rm_smooth Y.ring m
  let π : Rm P[U.vars] m →ₐ[Sm m] Rm Y.ring m := { (rmMap U.data.ε m).toRingHom with
    commutes' := fun x ↦ by
      obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective m x
      exact (rmMap U.data.ε m).commutes s }
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨y, rfl⟩ := (show Function.Surjective (rmMk Y.ring m) from Ideal.Quotient.mk_surjective) x
    obtain ⟨z, rfl⟩ := U.data.onto y
    exact ⟨rmMk P[U.vars] m z, rmMap_mk U.data.ε m z⟩
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  exact smooth_envelope_flat π hπ (rmMap_ker U.data m).symm (ordEnvMod U.data m)

/-- The factorial weights ensure that every positive integer regular in the ring
stays regular in the limit. -/
private theorem regular_factorial_limit {A : Type} [CommRing A]
    (F : System A) (n : ℕ) (hn : 0 < n)
    (hreg : Function.Injective (fun x : A ↦ (n : A) * x)) :
    Function.Injective (fun x : F.factorial.limit ↦ (n : F.factorial.limit) * x) := by
  have h := F.factorial.regular_of_colonShrinks (n : A)
    (F.factorial.colonShrinks_of_shrinks _ hreg (F.factorial_shrinks n hn))
  simpa only [map_natCast] using h

/-- The completed ordinary envelope at finite precision has no integer torsion. -/
private theorem ord_limit_flat {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ) :
    Module.Flat ℤ Ord[U.data,m] := by
  let E := ordEnvMod U.data m
  have : Module.Flat ℤ E.object := ordEnvMod_flat U m
  have hreg (n : ℕ) (hn : 0 < n) :
      Function.Injective (fun x : Ord[U.data,m] ↦ (n : Ord[U.data,m]) * x) := by
    apply regular_factorial_limit _ n hn
    intro a b h
    apply smul_right_injective E.object (Int.natCast_ne_zero.mpr hn.ne')
    simpa only [natCast_zsmul, nsmul_eq_mul] using h
  have : HasUniqueDiv Ord[U.data,m] := ⟨fun {n} hn ↦ by
    simpa only [nsmul_eq_mul] using hreg n (Nat.pos_of_ne_zero hn)⟩
  infer_instance

end Regularity

section AdamsHelpers

open Masullo.ADI.Presentation
open TauCeti

/-- Newton's identity with the parameter rescaled by `H`, indexed by the Adams degree. -/
private theorem scaled_newton {T : Type} [CommRing T] (Λ : PreLambdaStructure T)
    (H b : T) (k : ℕ) :
    (k : T) * (H ^ k * Λ.lambda k b) =
      ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j - 1) * (H ^ j * Λ.adams j b) *
        (H ^ (k - j) * Λ.lambda (k - j) b) := by
  have hN := Λ.sum_antidiagonal_lambda_mul_adams k b
  have hsum : ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j - 1) * (H ^ j * Λ.adams j b) *
      (H ^ (k - j) * Λ.lambda (k - j) b) =
      (-1) ^ (k + 1) * H ^ k * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (-1) ^ p.1 * Λ.lambda p.1 b * Λ.adams p.2 b := by
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp only [Prod.fst_swap, Prod.snd_swap, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      have e : (-1 : T) ^ (l + 1 + i + 1) * (-1) ^ i = (-1) ^ l := by
        rw [← pow_add, show l + 1 + i + 1 + i = l + 2 * (i + 1) by omega, pow_add, pow_mul]
        norm_num
      rw [← e, pow_add H]
      ring
    · intro j hj hj'
      have hj0 : j = 0 := by
        by_contra h0
        exact hj' (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩)
      subst hj0
      simp only [Prod.snd_swap, Λ.adams_zero, AddMonoidHom.zero_apply, mul_zero]
  rw [hsum, hN]
  have e : (-1 : T) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(k : T) * H ^ k * Λ.lambda k b) * e

/-- Newton's recursion for the corrected powers in terms of the Adams operations. -/
private theorem corrected_power_newton {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : ADI.Presentation A R) (x : A) (k : ℕ)
    (c : ℕ → Localization (scalarDenoms A))
    (hc : ∀ j ∈ Finset.Icc 1 k, algebraMap A _ (algebraMap S A (qInt j)) * c j =
      (-1) ^ (j - 1) * algebraMap A _ (algebraMap S A h ^ (j - 1) * U.lambda.adams j x)) :
    (k : Localization (scalarDenoms A)) * U.power k (algebraMap A _ x) =
      ∑ j ∈ Finset.Icc 1 k, c j * U.power (k - j) (algebraMap A _ x) := by
  apply U.localization_injective
  let L' := Localization (powerDenoms A)
  let Λ := U.powerLambda
  let H : L' := algebraMap A L' (algebraMap S A h)
  let x' : L' := algebraMap A L' x
  let b : L' := x' * IsLocalization.mk' L' (1 : A) ⟨algebraMap S A h, h_mem_powerDenoms A⟩
  have hHb : H * b = x' := by
    have hinv := IsLocalization.mk'_spec' L' (1 : A)
      (⟨algebraMap S A h, h_mem_powerDenoms A⟩ : powerDenoms A)
    change H * IsLocalization.mk' L' 1 ⟨algebraMap S A h, h_mem_powerDenoms A⟩ =
      algebraMap A L' 1 at hinv
    rw [show b = x' * IsLocalization.mk' L' 1 ⟨algebraMap S A h, h_mem_powerDenoms A⟩ from rfl,
      mul_left_comm, hinv, map_one, mul_one]
  have hP (n : ℕ) : toPowerLocalization A (U.power n (algebraMap A _ x)) =
      H ^ n * Λ.lambda n b := by
    rw [U.power_spec, powerInL', toPowerLocalization_numerator]
  let g : PreLambdaHom U.lambda Λ :=
    { toRingHom := algebraMap A L', map_lambda' := fun n y ↦ (U.powerLambda_spec.2 n y).symm }
  have hgad (n : ℕ) (y : A) : Λ.adams n (algebraMap A L' y) = algebraMap A L' (U.lambda.adams n y) :=
    (g.map_adams n y).symm
  have hψH (j : ℕ) (hj : j ≠ 0) :
      Λ.adams j H = algebraMap A L' (algebraMap S A (qInt j)) * H := by
    have e1 : U.lambda.adams j (algebraMap S A h) = algebraMap S A (qInt j) * algebraMap S A h := by
      rw [← U.special.coe_adamsRingHom hj]
      rw [Masullo.ADII.h, map_sub, map_sub, map_one, map_one, U.special.coe_adamsRingHom hj,
        U.adams_q j hj, Masullo.ADII.qInt_eq_sum, map_sum]
      simp only [map_pow]
      exact (geom_sum_mul _ _).symm
    rw [show H = algebraMap A L' (algebraMap S A h) from rfl, hgad, e1, map_mul]
  have hunit (j : ℕ) (hj : j ≠ 0) : IsUnit (algebraMap A L' (algebraMap S A (qInt j))) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact scalarDenoms_units A ⟨_, Submonoid.subset_closure ⟨i, rfl⟩⟩
  have hcj (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      toPowerLocalization A (c j) = (-1) ^ (j - 1) * (H ^ j * Λ.adams j b) := by
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj0 : j ≠ 0 := by omega
    apply (hunit j hj0).mul_left_cancel
    have h1 := congrArg (toPowerLocalization A) (hc j hj)
    simp only [map_mul, map_pow, map_neg, map_one, toPowerLocalization_numerator] at h1
    rw [h1, ← hgad, show algebraMap A L' x = H * b from hHb.symm,
      ← U.powerLambda_spec.1.coe_adamsRingHom hj0, map_mul, U.powerLambda_spec.1.coe_adamsRingHom hj0]
    rw [show U.powerLambda.adams j H = _ from hψH j hj0]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [Nat.succ_sub_one, pow_succ H]
    ring
  rw [map_mul, map_natCast, hP, map_sum, scaled_newton]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_mul (toPowerLocalization A), hcj j hj, hP]

/-- The derivative of the finite exponential has no boundary term. Differentiating
`L ^ m = 0` gives the extra vanishing needed at the top summand. -/
private theorem derivative_finite_exp {T : Type} [CommRing T] (m : ℕ) (hm : 1 ≤ m)
    (hT : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) (u : ℕ → T)
    (husucc : ∀ n, u (n + 1) * ((n + 1 : ℕ) : T) = u n)
    (L : Polynomial T) (hLm : L ^ m = 0) :
    let Cp := ∑ k ∈ Finset.range m, Polynomial.C (u k) * L ^ k
    Polynomial.derivative Cp = Polynomial.derivative L * Cp := by
  intro Cp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlast : Polynomial.derivative L * L ^ m = 0 := by
    have h1 := congrArg Polynomial.derivative hLm
    rw [Polynomial.derivative_pow, Polynomial.derivative_zero, Nat.add_sub_cancel] at h1
    have h2 := (hT (m + 1) (Nat.succ_ne_zero m)).map (Polynomial.C : T →+* Polynomial T)
    apply h2.mul_left_cancel
    rw [mul_zero, ← h1]
    ring
  have e1 : Cp = ∑ k ∈ Finset.range m, Polynomial.C (u (k + 1)) * L ^ (k + 1) +
      Polynomial.C (u 0) * L ^ 0 := Finset.sum_range_succ' _ _
  have e2 : Cp = ∑ k ∈ Finset.range m, Polynomial.C (u k) * L ^ k +
      Polynomial.C (u m) * L ^ m := Finset.sum_range_succ _ _
  conv_lhs => rw [e1]
  rw [e2, mul_add, mul_left_comm, hlast, mul_zero, add_zero, map_add, pow_zero, mul_one,
    Polynomial.derivative_C, add_zero, Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel, ← husucc k,
    map_mul]
  ring

/-- A power series satisfying `G' = D * G` has the coefficients prescribed by the
corresponding Newton recurrence and its constant coefficient. -/
private theorem coeff_of_derivative_eq_mul {T : Type} [CommRing T]
    (hT : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) (D G : PowerSeries T)
    (hdG : PowerSeries.derivative G = D * G) (c p : ℕ → T)
    (hcoef : ∀ i, PowerSeries.coeff i D = c (i + 1))
    (hp0 : p 0 = PowerSeries.coeff 0 G)
    (hp : ∀ k : ℕ, 0 < k → (k : T) * p k = ∑ j ∈ Finset.Icc 1 k, c j * p (k - j)) :
    ∀ n, p n = PowerSeries.coeff n G := by
  have hGrec (n : ℕ) : ((n + 1 : ℕ) : T) * PowerSeries.coeff (n + 1) G =
      ∑ j ∈ Finset.Icc 1 (n + 1), c j * PowerSeries.coeff (n + 1 - j) G := by
    have h1 := congrArg (PowerSeries.coeff n) hdG
    rw [PowerSeries.coeff_derivative,
      PowerSeries.coeff_mul n D G,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    rw [mul_comm]
    push_cast
    rw [h1, show Finset.Icc 1 (n + 1) = (Finset.Icc 0 n).map (addRightEmbedding 1) from
      (Finset.map_add_right_Icc 0 n 1).symm, Finset.sum_map]
    refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
    rw [addRightEmbedding_apply, hcoef, Nat.add_sub_add_right]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact hp0
    · apply (hT (n + 1) (Nat.succ_ne_zero n)).mul_left_cancel
      rw [hp _ (Nat.succ_pos n), hGrec]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := (Finset.mem_Icc.mp hj).1
      rw [ih _ (by omega)]

/-- The product of the exponential of `xz` with the truncated exponential of a nilpotent
polynomial is determined by its logarithmic derivative. -/
private theorem exp_recursion {T : Type} [CommRing T] (m : ℕ) (hm : 1 ≤ m)
    (hT : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) (u : ℕ → T) (hu : ∀ n, u n * (n.factorial : T) = 1)
    (L : Polynomial T) (hL0 : L.coeff 0 = 0) (hL1 : L.coeff 1 = 0) (hLm : L ^ m = 0)
    (x : T) (c p : ℕ → T) (hc1 : c 1 = x) (hc : ∀ j, 2 ≤ j → c j = (j : T) * L.coeff j)
    (hp0 : p 0 = 1) (hp : ∀ k : ℕ, 0 < k → (k : T) * p k = ∑ j ∈ Finset.Icc 1 k, c j * p (k - j))
    (a : ℕ) :
    p a = ∑ k ∈ Finset.range (a + 1), (u (a - k) * x ^ (a - k)) *
      (∑ k ∈ Finset.range m, Polynomial.C (u k) * L ^ k).coeff k := by
  have hu0 : u 0 = 1 := by simpa only [Nat.factorial_zero, Nat.cast_one, mul_one] using hu 0
  have husucc (n : ℕ) : u (n + 1) * ((n + 1 : ℕ) : T) = u n := by
    have h1 := hu (n + 1)
    have h2 := hu n
    rw [Nat.factorial_succ, Nat.cast_mul] at h1
    linear_combination (u n) * h1 - (u (n + 1) * ((n + 1 : ℕ) : T)) * h2
  let E : PowerSeries T := PowerSeries.mk fun n ↦ u n * x ^ n
  let Cp : Polynomial T := ∑ k ∈ Finset.range m, Polynomial.C (u k) * L ^ k
  have hdE : PowerSeries.derivative E = PowerSeries.C x * E := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ]
    have := husucc n
    push_cast at this
    linear_combination (x ^ n * x) * this
  have hdC := derivative_finite_exp m hm hT u husucc L hLm
  let G : PowerSeries T := E * (Cp : PowerSeries T)
  have hG (n : ℕ) : PowerSeries.coeff n G = ∑ k ∈ Finset.range (n + 1),
      (u (n - k) * x ^ (n - k)) * Cp.coeff k := by
    rw [show G = E * (Cp : PowerSeries T) from rfl, PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, E, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have hdG : PowerSeries.derivative G =
      (PowerSeries.C x + (Polynomial.derivative L : PowerSeries T)) * G := by
    rw [show G = E * (Cp : PowerSeries T) from rfl, Derivation.leibniz, hdE,
      PowerSeries.derivative_coe, hdC, Polynomial.coe_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hCp0 : Cp.coeff 0 = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Cp]
    rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun k _ ↦ ?_, zero_add, pow_zero, mul_one, Polynomial.coeff_C_zero, hu0]
    rw [Polynomial.coeff_C_mul, pow_succ, Polynomial.mul_coeff_zero, hL0, mul_zero, mul_zero]
  have hcoef (i : ℕ) : PowerSeries.coeff i
      (PowerSeries.C x + (Polynomial.derivative L : PowerSeries T)) = c (i + 1) := by
    rw [map_add, PowerSeries.coeff_C, Polynomial.coeff_coe, Polynomial.coeff_derivative]
    rcases i with _ | i
    · rw [ite_eq_left rfl, hL1, zero_mul, add_zero, hc1]
    · rw [ite_eq_right (Nat.succ_ne_zero i), zero_add, hc _ (by omega), mul_comm]
      push_cast
      ring
  have hzero : p 0 = PowerSeries.coeff 0 G := by
    rw [hp0, hG, Finset.sum_range_one, Nat.sub_self, hu0, pow_zero, one_mul, one_mul, hCp0]
  exact (coeff_of_derivative_eq_mul hT _ G hdG c p hcoef hzero hp a).trans (hG a)

end AdamsHelpers

section MappedPowers

/-- At finite precision all scalar denominators are units in a rational algebra. -/
private theorem scalarDenoms_isUnit {A T : Type} [CommRing A] [Algebra S A] [CommRing T]
    (f : A →+* T) (m : ℕ) (hh : f (algebraMap S A h) ^ m = 0)
    (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) (s : scalarDenoms A) : IsUnit (f s) := by
  obtain ⟨s, hs⟩ := s
  change IsUnit (f s)
  rw [scalarDenoms] at hs
  induction hs using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨j, rfl⟩ := hs
    exact pse336_isUnit_qInt (f.comp (algebraMap S A)) (j+1) m hh (hu _ (Nat.succ_ne_zero j))
  | one => rw [map_one]; exact isUnit_one
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- Transport Newton's identity using the invertibility of the positive
q-integers in the scalar localization. -/
private theorem map_corrected_power_newton {A R T : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] [CommRing T] (U : Presentation A R)
    (g : Localization (scalarDenoms A) →+* T) (x : A) (k : ℕ)
    (c : ℕ → T) (hc : ∀ j ∈ Finset.Icc 1 k,
      g (algebraMap A _ (algebraMap S A (qInt j))) * c j =
        (-1) ^ (j - 1) * g (algebraMap A _ (algebraMap S A h ^ (j - 1) * U.lambda.adams j x))) :
    (k : T) * g (U.power k (algebraMap A _ x)) =
      ∑ j ∈ Finset.Icc 1 k, c j * g (U.power (k - j) (algebraMap A _ x)) := by
  let L := Localization (scalarDenoms A)
  have hu (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : IsUnit (algebraMap A L (algebraMap S A (qInt j))) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    exact IsLocalization.map_units (M := scalarDenoms A) L ⟨_, Submonoid.subset_closure ⟨i, rfl⟩⟩
  classical
  let b (j : ℕ) : L := if hj : j ∈ Finset.Icc 1 k then
    ↑(hu j hj).unit⁻¹ * ((-1) ^ (j - 1) * algebraMap A L
      (algebraMap S A h ^ (j - 1) * U.lambda.adams j x)) else 0
  have hb (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : algebraMap A L (algebraMap S A (qInt j)) * b j =
      (-1) ^ (j - 1) * algebraMap A L (algebraMap S A h ^ (j - 1) * U.lambda.adams j x) := by
    dsimp only [b]
    have hi : algebraMap A L (algebraMap S A (qInt j)) * ↑(hu j hj).unit⁻¹ = 1 :=
      Units.mul_inv (hu j hj).unit
    rw [dite_eq_left hj, ← mul_assoc, hi, one_mul]
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : g (b j) = c j := by
    apply ((hu j hj).map g).mul_left_cancel
    rw [← map_mul, hb j hj, map_mul, map_pow, map_neg, map_one, hc j hj]
  have h := congrArg g (corrected_power_newton U x k b hb)
  rw [map_mul, map_natCast, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [map_mul, he j hj]

end MappedPowers

section Logarithm

/-- The logarithm of the correction is divisible by `h`. Its coefficient formula
continues above degree `m` since the corresponding powers of `h` vanish. -/
private theorem correction_log_coeff {A T : Type} [CommRing A] [Algebra S A] [CommRing T]
    (ρ : A →+* T) (m : ℕ) (hh : ρ (algebraMap S A h) ^ m = 0)
    (ψ : ℕ → A) (d : {j // j ∈ Finset.Icc 2 m} → T)
    (hd : ∀ j, ((j.val : T) * ρ (algebraMap S A (qInt j.val))) * d j = 1) :
    let L := ∑ j ∈ (Finset.Icc 2 m).attach, Polynomial.monomial j.val
      ((-1) ^ (j.val - 1) * ρ (algebraMap S A h ^ (j.val - 1) * ψ j.val) * d j)
    L.coeff 0 = 0 ∧ L.coeff 1 = 0 ∧ L ^ m = 0 ∧
      ∀ j, 2 ≤ j → ρ (algebraMap S A (qInt j)) * ((j : T) * L.coeff j) =
        (-1) ^ (j - 1) * ρ (algebraMap S A h ^ (j - 1) * ψ j) := by
  intro L
  classical
  have hcoeff (r : ℕ) : L.coeff r = if hr : r ∈ Finset.Icc 2 m then
      (-1) ^ (r - 1) * ρ (algebraMap S A h ^ (r - 1) * ψ r) * d ⟨r, hr⟩ else 0 := by
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hr
    · rw [Finset.sum_eq_single ⟨r, hr⟩]
      · rw [ite_eq_left rfl]
      · intro b hb hne
        exact ite_eq_right (fun he ↦ hne (Subtype.ext he))
      · exact fun he ↦ False.elim (he (Finset.mem_attach _ _))
    · apply Finset.sum_eq_zero
      intro b hb
      exact ite_eq_right (fun (he : b.val = r) ↦ hr (he ▸ b.property))
  refine ⟨by rw [hcoeff, dite_eq_right (by simp)], by rw [hcoeff, dite_eq_right (by simp)], ?_, ?_⟩
  · have hdiv : Polynomial.C (ρ (algebraMap S A h)) ∣ L := by
      apply Finset.dvd_sum
      intro j hj
      have hpos : 1 ≤ j.val - 1 := by have := (Finset.mem_Icc.mp j.property).1; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
      refine ⟨Polynomial.monomial j.val ((-1) ^ (j.val - 1) *
        (ρ (algebraMap S A h ^ k) * ρ (ψ j.val)) * d j), ?_⟩
      rw [Polynomial.C_mul_monomial]
      congr 1
      simp only [hk, pow_add, pow_one, map_mul]
      ring
    obtain ⟨b, hb⟩ := hdiv
    rw [hb, mul_pow, ← map_pow, hh, map_zero, zero_mul]
  · intro j hj
    rw [hcoeff]
    split_ifs with hjm
    · linear_combination ((-1) ^ (j - 1) * ρ (algebraMap S A h ^ (j - 1) * ψ j)) * hd ⟨j, hjm⟩
    · have hle : m ≤ j - 1 := by simp only [Finset.mem_Icc, hj, true_and] at hjm; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      simp only [hk, pow_add, map_mul, map_pow, hh, zero_mul, mul_zero]

end Logarithm

section RationalExpansion

/-- The positive integers become units after rationalization. -/
private theorem nat_unit_rat {T : Type} [CommRing T] [Algebra ℚ T] (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : T) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl))
    (IsUnit.natCast_factorial_of_algebra ℚ n)

/-- Map the corrected powers to a rational algebra. The linear term is separate from the
nilpotent correction, whose higher coefficients satisfy the Adams formula. -/
private theorem power_series_expansion {A R T : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] [CommRing T] [Algebra ℚ T] (U : Presentation A R) (m : ℕ) (hm : 1 ≤ m)
    (g : Localization (scalarDenoms A) →+* T) (f : A →+* T) (hg : g.comp (algebraMap A _) = f)
    (x : A) (L : Polynomial T) (hL0 : L.coeff 0 = 0) (hL1 : L.coeff 1 = 0) (hLm : L ^ m = 0)
    (hL : ∀ j, 2 ≤ j → f (algebraMap S A (qInt j)) * ((j : T) * L.coeff j) =
      (-1) ^ (j - 1) * f (algebraMap S A h ^ (j - 1) * U.lambda.adams j x))
    (u : ℕ → T) (hu : ∀ n, u n * (n.factorial : T) = 1) (n : ℕ) :
    g (U.power n (algebraMap A _ x)) = ∑ k ∈ Finset.range (n + 1),
      (u (n - k) * f x ^ (n - k)) *
        (∑ k ∈ Finset.range m, Polynomial.C (u k) * L ^ k).coeff k := by
  let c (k : ℕ) := if k = 1 then f x else (k : T) * L.coeff k
  let p (k : ℕ) := g (U.power k (algebraMap A _ x))
  have hp0 : p 0 = 1 := by simp only [p, U.power_zero, map_one]
  have hp (k : ℕ) (_hk : 0 < k) : (k : T) * p k = ∑ j ∈ Finset.Icc 1 k, c j * p (k - j) := by
    apply map_corrected_power_newton
    intro r hr
    have hg' (a : A) : g (algebraMap A _ a) = f a := DFunLike.congr_fun hg a
    rw [hg', hg']
    by_cases h1 : r = 1
    · subst r
      have q1 : qInt 1 = 1 := by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
      simp only [c, ite_true, q1, map_one, Nat.sub_self, pow_zero, one_mul, U.lambda.adams_one,
        AddMonoidHom.id_apply]
    · simpa only [c, ite_eq_right h1] using hL r (by have := (Finset.mem_Icc.mp hr).1; omega)
  exact exp_recursion m hm nat_unit_rat u hu L hL0 hL1 hLm (f x) c p
    (by simp only [c, ite_true]) (fun k hk ↦ ite_eq_right (by omega)) hp0 hp n

/-- Compute the convolution after mapping to a rational algebra. Only the finite exponential
and its logarithm need inverses in the source. -/
private theorem convolution_map {A R B T : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] [CommRing B] [CommRing T] [Algebra ℚ T] (U : Presentation A R)
    (m : ℕ) (hm : 1 ≤ m) (ρ : A →+* B) (hh : ρ (algebraMap S A h) ^ m = 0)
    (j : B →+* T) (g : Localization (scalarDenoms A) →+* T)
    (hg : g.comp (algebraMap A _) = j.comp ρ) (x : A)
    (dp : ℕ → B) (hp : ∀ k, (k.factorial : B) * dp k = ρ x ^ k)
    (d : {k // k ∈ Finset.Icc 2 m} → B)
    (hd : ∀ k, ((k.val : B) * ρ (algebraMap S A (qInt k.val))) * d k = 1)
    (v : Fin m → B) (hv : ∀ k, v k * (k.val.factorial : B) = 1) (n : ℕ) :
    let L := ∑ k ∈ (Finset.Icc 2 m).attach, Polynomial.monomial k.val
      ((-1) ^ (k.val - 1) * ρ (algebraMap S A h ^ (k.val - 1) * U.lambda.adams k.val x) * d k)
    g (U.power n (algebraMap A _ x)) = j (∑ k ∈ Finset.range (n + 1),
      dp (n - k) * (∑ r : Fin m, Polynomial.C (v r) * L ^ r.val).coeff k) := by
  intro L
  obtain ⟨hL0, hL1, hLm, hL⟩ := correction_log_coeff ρ m hh (fun k ↦ U.lambda.adams k x) d hd
  let u (k : ℕ) : T := ↑((IsUnit.natCast_factorial_of_algebra ℚ k (A := T)).unit⁻¹)
  have hu (k : ℕ) : u k * (k.factorial : T) = 1 :=
    Units.inv_mul (IsUnit.natCast_factorial_of_algebra ℚ k (A := T)).unit
  have he := power_series_expansion U m hm g (j.comp ρ) hg x (L.map j)
    (by rw [Polynomial.coeff_map, hL0, map_zero])
    (by rw [Polynomial.coeff_map, hL1, map_zero])
    (by rw [← Polynomial.map_pow, hLm, Polynomial.map_zero])
    (fun k hk ↦ by
      rw [Polynomial.coeff_map]
      simpa only [RingHom.comp_apply, map_mul j, map_pow j, map_neg, map_one, map_natCast]
        using congrArg j (hL k hk)) u hu n
  have hd' (k : ℕ) : u k * (j.comp ρ) x ^ k = j (dp k) := by
    rw [RingHom.comp_apply, ← map_pow, ← hp, map_mul, map_natCast, ← mul_assoc, hu, one_mul]
  have hv' (k : Fin m) : u k.val = j (v k) := by
    apply (IsUnit.natCast_factorial_of_algebra ℚ k.val (A := T)).mul_right_cancel
    rw [hu, ← map_natCast j, ← map_mul, hv, map_one]
  rw [he, map_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (u k) * L.map j ^ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, hd', ← Polynomial.coeff_map]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hv']

end RationalExpansion

section Comparison

open scoped TensorProduct

private theorem w356_21_compare_cleared_symbol {Y : AffineChart} {m : ℕ}
    (U : FramedPresentation Y.chart) (C : MarkedCoeffComparison m U)
    (ν : Fin U.data.arity → ℕ) (a b : P[U.vars])
    (hν : algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars])) a *
      U.data.mixed ν = algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars])) b) :
    ordEnvModOf U.data m a *
      BoundedComparison.f C (Submodule.Quotient.mk (U.data.toCompleted (U.data.generator ν))) =
      ordEnvModOf U.data m b * ((m.factorial ^ BoundedComparison.a C : ℕ) : Ord[U.data,m]) := by
  have hgen : a • U.data.generator ν = b • U.data.generator 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Presentation.generator, Algebra.smul_def]
    have hzero : U.data.mixed 0 = 1 := U.data.mixed_zero
    rwa [hzero, mul_one]
  have he := congrArg
    (fun v ↦ BoundedComparison.f C (Submodule.Quotient.mk (U.data.toCompleted v))) hgen
  simpa only [LinearMap.map_smul, Submodule.Quotient.mk_smul, LinearMap.map_smulₛₗ,
    smul_eq_mul, RingHom.id_apply, BoundedComparison.f_one C] using he

/-- Check an equality in a flat ℤ-algebra after rationalizing. -/
private theorem eq_of_rat_map {B : Type} [CommRing B] [Module.Flat ℤ B] {x y : B}
    (h : ∀ {T : Type} [CommRing T] [Algebra ℚ T] (j : B →+* T), j x = j y) : x = y := by
  let j : B →+* ℚ ⊗[ℤ] B := (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom
  have hj : Function.Injective j := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  exact hj (h j)

local notation "ρ[" A "," m "]" =>
  RingHom.comp (algebraMap Ord[A,m] OrdLoc[A,m]) (ordEnvModOf A m)

private theorem ordLoc_h_pow {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ) :
    ρ[U.data,m] (algebraMap S P[U.vars] h) ^ m = 0 := by
  rw [RingHom.comp_apply, ← map_pow, pse336_ordEnvModOf_h_pow, map_zero]

/-- The chosen equations belong to the PD ideal, so their divided powers satisfy
the factorial identity in the localized completion. -/
private theorem ordLoc_dpow {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ)
    (i : Fin U.data.arity) (n : ℕ) :
    (n.factorial : OrdLoc[U.data,m]) * algebraMap Ord[U.data,m] OrdLoc[U.data,m]
      (markedOrdinaryPower m U i n) = ρ[U.data,m] (U.data.equation i) ^ n := by
  let E := ordEnvMod U.data m
  let a := E.algebraMap.toRingHom (rmMk P[U.vars] m (U.data.equation i))
  have hx : U.data.equation i ∈ RingHom.ker U.data.ε.toRingHom :=
    U.data.generates ▸ Ideal.subset_span (Set.mem_range_self i)
  have ha : a ∈ E.object.ideal := E.algebraMap.ideal_comp
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  have he := congrArg ((algebraMap Ord[U.data,m] OrdLoc[U.data,m]).comp
    (pdSystem E.object.dividedPowers).of)
    (E.object.dividedPowers.factorial_mul_dpow_eq_pow (n := n) ha)
  rw [map_mul, map_natCast, map_pow] at he
  exact he

/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.36). Apply the finite
convolution to each factor of a mixed symbol after rationalization. -/
private theorem mixed_expansion {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ)
    (hm : 1 ≤ m) {T : Type} [CommRing T] [Algebra ℚ T]
    (j : OrdLoc[U.data,m] →+* T) (g : Localization (scalarDenoms P[U.vars]) →+* T)
    (hg : g.comp (algebraMap P[U.vars] _) = j.comp ρ[U.data,m]) (ν : Fin U.data.arity → ℕ) :
    g (U.data.mixed ν) = j (markedOrdinarySymbol m U ν) := by
  let term (i : Fin U.data.arity) := ∑ k ∈ Finset.range (ν i + 1),
    algebraMap Ord[U.data,m] OrdLoc[U.data,m] (markedOrdinaryPower m U i (ν i - k)) *
      (markedCorrectionExp m U i).coeff k
  refine (map_prod g (fun i ↦ U.data.power (ν i)
    (algebraMap P[U.vars] _ (U.data.equation i))) Finset.univ).trans ?_
  refine Eq.trans ?_ (map_prod j term Finset.univ).symm
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact convolution_map U.data m hm ρ[U.data,m] (ordLoc_h_pow U m) j g hg (U.data.equation i)
    (fun n ↦ algebraMap Ord[U.data,m] OrdLoc[U.data,m] (markedOrdinaryPower m U i n))
    (ordLoc_dpow U m i)
    (fun k ↦ ↑(markedCorrectionLogDenom_isUnit m U k.val k.property).unit⁻¹)
    (fun k ↦ Units.mul_inv (markedCorrectionLogDenom_isUnit m U k.val k.property).unit)
    (fun k ↦ ↑(markedCorrectionExpDenom_isUnit m U k).unit⁻¹)
    (fun k ↦ Units.inv_mul (markedCorrectionExpDenom_isUnit m U k).unit) (ν i)

/-- Semilinearity and normalization determine the comparison on each generator.
A scalar denominator clears the generator to a multiple of the unit symbol and becomes
invertible after rationalization. -/
private theorem compare_expansion {Y : AffineChart} (U : FramedPresentation Y.chart) (m : ℕ)
    (hm : 1 ≤ m) (C : MarkedCoeffComparison m U) :
    IsMarkedCoeffExpansion m U C := by
  have : Module.Flat ℤ Ord[U.data,m] := ord_limit_flat U m
  have : Module.Flat Ord[U.data,m] OrdLoc[U.data,m] :=
    IsLocalization.flat _ (Submonoid.powers (m.factorial : Ord[U.data,m]))
  have : Module.Flat ℤ OrdLoc[U.data,m] := Module.Flat.trans ℤ Ord[U.data,m] _
  intro ν
  apply eq_of_rat_map
  intro T _ _ j
  let f := j.comp ρ[U.data,m]
  have hh : f (algebraMap S P[U.vars] h) ^ m = 0 := by
    rw [RingHom.comp_apply, ← map_pow, ordLoc_h_pow, map_zero]
  have hs := scalarDenoms_isUnit f m hh nat_unit_rat
  let g : Localization (scalarDenoms P[U.vars]) →+* T := IsLocalization.lift hs
  have hg : g.comp (algebraMap P[U.vars] _) = f := IsLocalization.lift_comp hs
  obtain ⟨⟨b, a⟩, hab⟩ := IsLocalization.surj (scalarDenoms P[U.vars]) (U.data.mixed ν)
  have hrel : algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars])) a * U.data.mixed ν =
      algebraMap P[U.vars] _ b := (mul_comm _ _).trans hab
  have hc := congrArg (j.comp (algebraMap Ord[U.data,m] OrdLoc[U.data,m]))
    (w356_21_compare_cleared_symbol U C ν a b hrel)
  rw [map_mul, map_mul, map_natCast] at hc
  have he := congrArg g hrel
  have hf (a : P[U.vars]) : g (algebraMap P[U.vars] _ a) = f a := DFunLike.congr_fun hg a
  rw [map_mul, hf, hf, mixed_expansion U m hm j g hg] at he
  apply (hs a).mul_left_cancel
  rw [map_mul, map_natCast, mul_left_comm, he, mul_comm _ (f b)]
  exact hc

end Comparison

/-- Paper: Complete Lemma A.4.2.20, p. 522, clause c4. The coefficient substitution specified by
(A.4.2.36) and its inverse have bounded denominators on the entire factorially completed modules.
The same substitution is used in the graph evaluation (A.4.2.34), with the endpoint formulas
(A.4.2.35). -/
theorem exists_markedEvaluation_boundedCoefficients (m : ℕ) (hm : 1 ≤ m)
    {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    ∃ C : MarkedCoeffComparison m U, ∃ e,
      IsMarkedCoeffExpansion m U C ∧ isEvaluation m U C e ∧
      (locCC m).map ((toSmC m).map (jM1 T U l)) ≫ e =
        taylorEvalLoc m X.chart ≫ (locCC m).map (dMap m φ) ∧
      (locCC m).map ((toSmC m).map U.j) ≫ e = taylorEvalLoc m Y.chart := by
  obtain ⟨C⟩ := exists_markedCoeffComparison m U
  obtain ⟨e, he, h₁, h₂⟩ := marked m hm φ T U l C
  exact ⟨C, e, compare_expansion U m hm C, he, h₁, h₂⟩

section Witness

open Crystalline
open scoped Pointwise TensorProduct ChangeOfRings

private def w356_21_point : AffineChart :=
  ⟨CommAlgCat.of S P[0], 0, (Graph.exists_identityChart 0).choose⟩

private theorem w356_21_frame :
    ∃ (U : FramedPresentation w356_21_point.chart) (i : Fin U.data.arity) (j : Fin U.vars),
      U.data.arity = 1 ∧ U.data.equation i = MvPolynomial.X j := by
  let a : Fin 1 → P[0] := fun _ ↦ 0
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (0+1))
  let j : Fin (0+1) := Fin.natAdd 0 0
  have heq (i : Fin 1) : Graph.equation a i = MvPolynomial.X j := by
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [Graph.equation, a, map_zero, sub_zero, hi, j]
  let V : Presentation P[0+1] P[0] :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := inferInstance
      ε := Graph.augment a
      onto := fun x ↦ ⟨Graph.left 0 1 x, AlgHom.congr_fun (Graph.augment_factors a).1 x⟩
      arity := 1
      equation := Graph.equation a
      generates := (Graph.ker_augment a).symm }
  let v : Fin 0 ↪ Fin (0+1) := ⟨Fin.castAdd 1, Fin.castAdd_injective _ _⟩
  let w : Fin 1 ≃ {k : Fin (0+1) // k ∉ Set.range v} :=
    Equiv.ofBijective (fun i ↦ ⟨Fin.natAdd 0 i, fun ⟨z, _⟩ ↦ Fin.elim0 z⟩)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun z ↦ ⟨0, Subtype.ext (Fin.ext (by omega))⟩⟩
  let U : FramedPresentation w356_21_point.chart :=
    { toPolynomialPresentation := ⟨0+1, V, hline⟩
      coord := v
      auxiliary := w
      extendsChart := (Graph.augment_factors a).1.trans (Graph.exists_identityChart 0).choose_spec.symm
      regular := Graph.regular_equations a
      jacobian := by
        rw [Matrix.det_fin_one]
        change IsUnit (Graph.augment a (MvPolynomial.pderiv j (Graph.equation a 0)))
        rw [heq, MvPolynomial.pderiv_X_self, map_one]
        exact isUnit_one }
  exact ⟨U, 0, j, rfl, heq 0⟩

private def w356_21_point_eval (m : ℕ) (hm : 0 < m) : Rm P[0] m →+* ℚ := by
  let ev : P[0] →+* ℚ := (Int.castRingHom ℚ).comp
    ((Polynomial.evalRingHom (1 : ℤ)).comp (MvPolynomial.eval fun _ ↦ 0))
  have hh : ev (algebraMap S P[0] h) = 0 := by
    simp only [ev, RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, h,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, map_zero]
  refine Ideal.Quotient.lift _ ev fun a ha ↦ ?_
  have hker : hIdeal P[0] ^ m ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_pow, hh, zero_pow hm.ne']
  exact RingHom.mem_ker.mp (hker ha)

private theorem w356_21_pd_detector {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ B]
    {K : Ideal A} {hK : (botDPRing A).ideal.map (RingHom.id A) ≤ K}
    (E : DividedPowerEnvelope (botDPRing A) (RingHom.id A) K hK) (f : A →+* B) (J : Ideal B)
    (hJ : K.map f ≤ J) (hn : J ^ 3 = ⊥) :
    let F := pdSystem E.object.dividedPowers
    ∃ g : Localization.Away (2 : F.limit) →+* B,
      ∀ p, g (algebraMap F.limit (Localization.Away (2 : F.limit))
        (F.of (E.algebraMap.toRingHom p))) = f p := by
  intro F
  classical
  let D : DividedPowerRing := .of B J (DividedPowers.RatAlgebra.dividedPowers J)
  obtain ⟨v, hv⟩ := w356_21_envelope_lift E D f hJ
  have hp : F.level 3 ≤ RingHom.ker v.toRingHom := by
    have hpd := pd_le v.isDPMorphism 3
    have hb : (pdSystem D.dividedPowers).level 3 = ⊥ := by
      change ((3 : ℕ).factorial : D) • D.dividedPowers.pdFiltration 3 = ⊥
      rw [D.dividedPowers.pdFiltration_eq_pow, show D.ideal ^ 3 = ⊥ from hn]
      exact Submodule.smul_bot' ((3 : ℕ).factorial : D)
    rw [hb] at hpd
    exact hpd
  let π : F.limit →+* (E.object ⧸ F.level 3) := {
    toFun x := x.val 3
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }
  let w := (Ideal.Quotient.lift (F.level 3) v.toRingHom (fun _ hx ↦ hp hx)).comp π
  have hu : IsUnit (w (2 : F.limit)) := by
    rw [map_ofNat]
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (algebraMap ℚ B))
  let g : Localization.Away (2 : F.limit) →+* B := IsLocalization.Away.lift _ hu
  refine ⟨g, fun p ↦ (IsLocalization.Away.lift_eq _ hu _).trans ?_⟩
  exact DFunLike.congr_fun hv p

private theorem w356_21_ord_detect {Y : AffineChart} (U : FramedPresentation Y.chart)
    {B : Type} [CommRing B] [Algebra ℚ B] (f : P[U.vars] →+* B) (J : Ideal B)
    (hh : f (algebraMap S P[U.vars] h) ^ 2 = 0)
    (hJ : ∀ k, f (U.data.equation k) ∈ J) (hn : J ^ 3 = ⊥) :
    ∃ g : OrdLoc[U.data,2] →+* B,
      ∀ p, g (algebraMap Ord[U.data,2] OrdLoc[U.data,2] (ordEnvModOf U.data 2 p)) = f p := by
  let K := (RingHom.ker U.data.ε.toRingHom).map (rmMk P[U.vars] 2)
  let E := ordEnvMod U.data 2
  let F := pdSystem E.object.dividedPowers
  have hkill : hIdeal P[U.vars] ^ 2 ≤ RingHom.ker f := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    exact hh
  let r : Rm P[U.vars] 2 →+* B := Ideal.Quotient.lift _ f fun _ hp ↦ hkill hp
  have hr (p : P[U.vars]) : r (rmMk P[U.vars] 2 p) = f p := by rfl
  have hK : K.map r ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    dsimp only [K]
    apply Ideal.map_le_iff_le_comap.mpr
    rw [← U.data.generates, Ideal.span_le]
    rintro b ⟨k, rfl⟩
    have hk : r (rmMk P[U.vars] 2 (U.data.equation k)) ∈ J := by rw [hr]; exact hJ k
    exact hk
  obtain ⟨g, hg⟩ := w356_21_pd_detector E r J hK hn
  exact ⟨g, fun p ↦ (hg (rmMk P[U.vars] 2 p)).trans (hr p)⟩

private theorem w356_21_nilpotent_test :
    ∃ (H x : DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)^3})),
      H ^ 2 = 0 ∧ x ^ 3 = 0 ∧ H * x ^ 2 ≠ 0 := by
  let J : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ)^3}
  let R := Polynomial ℚ ⧸ J
  let t : R := Ideal.Quotient.mk J Polynomial.X
  have ht3 : t ^ 3 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have ht2 : t ^ 2 ≠ 0 := by
    intro he
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
    have he' := Polynomial.natDegree_le_of_dvd he (pow_ne_zero 2 Polynomial.X_ne_zero)
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at he'
    omega
  let f := TrivSqZeroExt.inlHom R R
  refine ⟨(DualNumber.eps : DualNumber R), f t, DualNumber.eps_pow_two, ?_, ?_⟩
  · rw [← map_pow, ht3, map_zero]
  · intro he
    rw [← map_pow] at he
    have h' := congrArg (TrivSqZeroExt.snd (R := R) (M := R)) he
    have hcalc : TrivSqZeroExt.snd ((DualNumber.eps : DualNumber R) * f (t^2)) = t^2 := by
      rw [DualNumber.snd_mul]
      simp only [DualNumber.fst_eps, DualNumber.snd_eps, f, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, one_mul, zero_add]
    exact ht2 (hcalc.symm.trans (h'.trans (TrivSqZeroExt.snd_zero)))

private theorem w356_21_detect_h_square {Y : AffineChart} (U : FramedPresentation Y.chart)
    (i : Fin U.data.arity) (j : Fin U.vars) (har : U.data.arity = 1)
    (heq : U.data.equation i = MvPolynomial.X j) :
    ∃ (g : OrdLoc[U.data,2] →+* DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)^3})),
      g ((algebraMap Ord[U.data,2] OrdLoc[U.data,2]) (ordEnvModOf U.data 2
        (algebraMap S P[U.vars] h * U.data.equation i ^ 2))) ≠ 0 := by
  obtain ⟨H, x, hH, hx, hn⟩ := w356_21_nilpotent_test
  let B := DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)^3})
  let f : P[U.vars] →+* B := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom B) (1+H)) (fun _ ↦ x)
  have hH' : f (algebraMap S P[U.vars] h) = H := by
    simp only [f, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, h, map_sub,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_one, add_sub_cancel_left]
  have hX : f (U.data.equation i) = x := by rw [heq]; exact MvPolynomial.eval₂Hom_X' _ _ _
  let J : Ideal B := Ideal.span {x}
  have hJ (k : Fin U.data.arity) : f (U.data.equation k) ∈ J := by
    have hk : k = i := Fin.ext (by omega)
    rw [hk, hX]
    exact Ideal.mem_span_singleton_self _
  have hJ3 : J ^ 3 = ⊥ := by
    rw [show J = Ideal.span {x} from rfl, Ideal.span_singleton_pow, hx, Ideal.span_singleton_zero]
  obtain ⟨g, hg⟩ := w356_21_ord_detect U f J (hH' ▸ hH) hJ hJ3
  refine ⟨g, ?_⟩
  rw [hg, map_mul, map_pow, hH', hX]
  exact hn

private theorem w356_21_corrected_ne {Y : AffineChart} (U : FramedPresentation Y.chart)
    (i : Fin U.data.arity) (j : Fin U.vars) (har : U.data.arity = 1)
    (heq : U.data.equation i = MvPolynomial.X j) (C : MarkedCoeffComparison 2 U)
    (hC : IsMarkedCoeffExpansion 2 U C) :
    markedOrdinarySymbol 2 U (fun _ ↦ 2) ≠
      algebraMap Ord[U.data,2] OrdLoc[U.data,2] (markedOrdinaryPower 2 U i 2) := by
  obtain ⟨g, hg⟩ := w356_21_detect_h_square U i j har heq
  let O : Type := Ord[U.data,2]
  let L := OrdLoc[U.data,2]
  let ρ := (algebraMap O L).comp (ordEnvModOf U.data 2)
  let x := U.data.equation i
  let Q := algebraMap S P[U.vars] (qInt 2)
  let ν : Fin U.data.arity → ℕ := fun _ ↦ 2
  have hx : x ∈ RingHom.ker U.data.ε.toRingHom := U.data.generates ▸ Ideal.subset_span (Set.mem_range_self i)
  have hline : U.data.lambda.IsLine x := by dsimp only [x]; rw [heq]; exact U.toric j
  have hlam : U.data.lambda.lambda 2 x = 0 := hline.lambda_eq_zero le_rfl
  have huni : (Finset.univ : Finset (Fin U.data.arity)) = {i} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have hrel : algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars])) Q * U.data.mixed ν =
      algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars])) (x^2) := by
    rw [Presentation.mixed, huni, Finset.prod_singleton]
    simpa only [hlam, mul_zero, add_zero] using U.data.power_two x hx
  have he := w356_21_compare_cleared_symbol U C ν Q (x^2) hrel
  have he' := congrArg (g.comp (algebraMap O L)) he
  simp only [map_mul, map_natCast, RingHom.comp_apply] at he'
  rw [hC ν, map_mul, map_natCast] at he'
  have hu : IsUnit ((Nat.factorial 2 ^ BoundedComparison.a C : ℕ) : DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)^3})) := by
    rw [Nat.cast_pow]
    exact (IsUnit.natCast_factorial_of_algebra ℚ 2).pow _
  have hc : g (ρ Q) * g (markedOrdinarySymbol 2 U ν) = g (ρ (x^2)) := by
    apply hu.mul_right_cancel
    calc
      _ = g (ρ Q) * (((Nat.factorial 2 ^ BoundedComparison.a C : ℕ) : _ ) * g (markedOrdinarySymbol 2 U ν)) := by ac_rfl
      _ = _ := he'
  let E := ordEnvMod U.data 2
  let a := E.algebraMap.toRingHom (rmMk P[U.vars] 2 x)
  have ha : a ∈ E.object.ideal := E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  let F := pdSystem E.object.dividedPowers
  have hh := congrArg ((g.comp (algebraMap O L)).comp F.of)
    (E.object.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) ha)
  simp only [map_mul, map_natCast, map_pow, RingHom.comp_apply, Nat.factorial_two] at hh
  have hγ : 2 * g (algebraMap O L (markedOrdinaryPower 2 U i 2)) = g (ρ (x^2)) := by
    rw [map_pow, map_pow]
    exact hh
  have hq : qInt 2 = 2 + h := by
    rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, h]
    ring
  have hq' : g (ρ Q) = 2 + g (ρ (algebraMap S P[U.vars] h)) := by
    let F := g.comp (ρ.comp (algebraMap S P[U.vars]))
    have hqf := congrArg F hq
    rw [map_add, map_ofNat] at hqf
    exact hqf
  intro heq'
  have heq'' := congrArg g heq'
  rw [hq', heq''] at hc
  have hzero : g (ρ (algebraMap S P[U.vars] h)) * g (ρ (x^2)) = 0 := by
    linear_combination 2 * hc - (2 + g (ρ (algebraMap S P[U.vars] h))) * hγ
  exact hg (((g.comp ρ).map_mul _ _).trans hzero)

private theorem w356_21_eval_nonzero {Y : AffineChart} (U : FramedPresentation Y.chart)
    (C : MarkedCoeffComparison 2 U) (e : (locCC 2).obj ((toSmC 2).obj U.complex) ⟶
      (locCC 2).obj (dComplex 2 Y.ring)) (he : isEvaluation 2 U C e)
    (f : Rm Y.ring 2 →+* ℚ) : e ≠ 0 := by
  classical
  let I : Fin 0 ↪o Fin U.vars := OrderEmbedding.ofIsEmpty
  let z := U.data.toCompleted (U.data.generator 0)
  let N := Nat.factorial 2 ^ BoundedComparison.a C
  have hcf : BoundedComparison.f C (Submodule.Quotient.mk z) = ordEnvModOf U.data 2 (N : P[U.vars]) :=
    (BoundedComparison.f_one C).trans (map_natCast _ _).symm
  have hco := (coeffEval_spec 2 U I).1 (N : P[U.vars])
  have ht : coeffEval 2 U I (ordEnvModOf U.data 2 (N : P[U.vars])) = (N : RmLoc Y.ring 2) := by
    rw [hco, map_natCast, map_natCast, taylorSetInv, List.ofFn_zero, List.prod_nil,
      one_apply_eq_self, map_natCast]
  have hy : rmLocOf Y.ring 2 (N : Rm Y.ring 2) = ((Nat.factorial 2 ^ 0 : ℕ) : RmLoc Y.ring 2) *
      coeffEval 2 U I (BoundedComparison.f C (Submodule.Quotient.mk z)) := by
    rw [hcf, ht, map_natCast, pow_zero, Nat.cast_one, one_mul]
  have hval := he.1 0 I z 0 (N : Rm Y.ring 2) hy
  let M := (dComplex 2 Y.ring).X 0
  let ω := exteriorPower.ιMulti (Rm Y.ring 2) 0 (fun k ↦ KaehlerDifferential.D (Sm 2) (Rm Y.ring 2)
    (rmMk Y.ring 2 (U.data.ε (MvPolynomial.X (I k)))))
  intro hzero
  rw [hzero, HomologicalComplex.zero_f] at hval
  have h0 : ((1 : SmLoc 2) ⊗ₜ[Sm 2, algebraMap (Sm 2) (SmLoc 2)]
      ((N : Rm Y.ring 2) • ω : M)) = 0 := hval.symm.trans (smul_zero _)
  let s := algebraMap (Sm 2) (SmLoc 2)
  have hloc : letI := s.toAlgebra; IsLocalization.Away (Nat.factorial 2 : Sm 2) (SmLoc 2) := by
    rw [toAlgebra_algebraMap]
    exact inferInstanceAs (IsLocalization.Away _ (Localization.Away (Nat.factorial 2 : Sm 2)))
  let := s.toAlgebra
  let u := TensorProduct.mk (Sm 2) (SmLoc 2) M 1
  have hu : u ((N : Rm Y.ring 2) • ω) = 0 := h0
  let L := Submonoid.powers (Nat.factorial 2 : Sm 2)
  have : IsLocalization L (SmLoc 2) := hloc
  have : IsLocalizedModule L u := IsLocalization.tensorProduct_isLocalizedModule L (SmLoc 2)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff L u).mp hu
  have hh : (Nat.factorial 2 : Sm 2) ^ k • ((N : Rm Y.ring 2) • ω) = (0 : M) := hk
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_smul] at hh
  have hv := congrArg (exteriorPower.zeroEquiv (Rm Y.ring 2) (Ω[Rm Y.ring 2⁄Sm 2])) hh
  simp only [map_nsmul, exteriorPower.zeroEquiv_ιMulti, ω, nsmul_one] at hv
  have hv' : ((Nat.factorial 2 ^ k * N : ℕ) : Rm Y.ring 2) = 0 := hv.trans (map_zero _)
  have hf := congrArg f hv'
  rw [map_natCast, map_zero] at hf
  exact (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (Nat.factorial_ne_zero _)))) hf


end Witness

/-- Paper: Complete Lemma A.4.2.20, p. 522, clause c4. At precision `h²`, the witness has a
single auxiliary variable as its chosen equation, nonzero evaluation, and a second corrected
power whose image differs from the ordinary second divided power. -/
theorem markedEvaluation_boundedCoefficients_witness :
    ∃ (X : AffineChart) (U : FramedPresentation X.chart)
      (l : ParameterLift U.toPolynomialPresentation U.toPolynomialPresentation (AlgHom.id S X.ring))
      (C : MarkedCoeffComparison 2 U)
      (e : (locCC 2).obj ((toSmC 2).obj U.complex) ⟶ (locCC 2).obj (dComplex 2 X.ring))
      (i : Fin U.data.arity) (j : Fin U.vars),
      X.dim = 0 ∧ U.data.arity = 1 ∧ U.data.equation i = MvPolynomial.X j ∧
      Nontrivial (Rm X.ring 1) ∧ e ≠ 0 ∧
      markedOrdinarySymbol 2 U (fun _ ↦ 2) ≠
        algebraMap Ord[U.data,2] OrdLoc[U.data,2] (markedOrdinaryPower 2 U i 2) ∧
      IsMarkedCoeffExpansion 2 U C ∧ isEvaluation 2 U C e ∧
      (locCC 2).map ((toSmC 2).map (jM1 U U l)) ≫ e = taylorEvalLoc 2 X.chart ∧
      (locCC 2).map ((toSmC 2).map U.j) ≫ e = taylorEvalLoc 2 X.chart := by
  obtain ⟨U, i, j, har, heq⟩ := w356_21_frame
  let l : ParameterLift U.toPolynomialPresentation U.toPolynomialPresentation (AlgHom.id S w356_21_point.ring) :=
    ⟨Function.Embedding.refl _, by rw [show ⇑(Function.Embedding.refl (Fin U.vars)) = id from rfl,
      MvPolynomial.rename_id, AlgHom.comp_id, AlgHom.id_comp]⟩
  obtain ⟨C,e,hC,he,h₁,h₂⟩ := exists_markedEvaluation_boundedCoefficients 2 (by decide)
    (AlgHom.id S w356_21_point.ring) U U l
  have hnon : Nontrivial (Rm w356_21_point.ring 1) := (w356_21_point_eval 1 (by decide)).domain_nontrivial
  have hid : (locCC 2).map (dMap 2 (AlgHom.id S w356_21_point.ring)) = 𝟙 _ :=
    (congrArg (locCC 2).map (dMap_id (A := w356_21_point.ring) 2)).trans ((locCC 2).map_id _)
  refine ⟨w356_21_point,U,l,C,e,i,j,rfl,har,heq,hnon,
    w356_21_eval_nonzero U C e he (w356_21_point_eval 2 (by decide)),
    w356_21_corrected_ne U i j har heq C hC,hC,he,?_,h₂⟩
  rw [hid, Category.comp_id] at h₁
  exact h₁


end Masullo.ADI.AffineDiagram
