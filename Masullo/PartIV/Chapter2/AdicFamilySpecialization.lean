module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
public import Masullo.PartIV.Chapter2.ModuliGroupoid
import Masullo.PartIV.Chapter2.AdicFamilySpecialization_Imports

/-! Complete §IV.2.8.3, pp. 437–438. The parameter Frobenius is the
identity. We retain the comparison on finite projectives and use the
transported factors of (IV.2.7.3.2), with the wrap at the distinguished leg. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Opposite
open AdicFamilyAlgebra

variable {p n : ℕ} [Fact p.Prime]
open Matrix.GeneralLinearGroup (map)
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {P : DeRhamPeriods p} {C : PeriodPoint P}
variable {Y : LegCurve p} {D : ShtukaDatum p n} {K : TateLevel p n}
variable {Z W : LegTest p}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
variable {L : CyclicFactors J} {b : LegMap Z C.test}
variable {R S : Type} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
variable {r : ℕ}

local notation "Oₗ" => v.adicCompletionIntegers F
local notation "fᵥ" => Ideal.inertiaDeg (HeightOneSpectrum.asIdeal v) ℤ
local notation "Aᵢ[" Z "]" => WittVector p (PreTilt (LegTest.O Z) p)
local notation "φᵢ[" Z "]" => WittVector.frobeniusEquiv p (PreTilt (LegTest.O Z) p)
local notation "sᵥ" => canonicalLocalGround g (DivisionTower.hw U)
local notation "D₀[" R "]" => LocalDisc F H w R
local notation "t₀[" R "]" => familyDivisionFactor G v w R 1
local notation "π₀" => canonicalLocalUniformizer v
local notation "loc[" A "," z "]" => algebraMap A (Localization.Away z)

/-- Paper: Complete IV.2.8.3, p. 437. Relative W_L(U⁺) in its strict
π-adic presentation, with θ_{L,Z}, the lift from C and the cyclic splitting
obtained by base change from (IV.2.7.3.2). -/
structure RelativeWitt (L : CyclicFactors J) (b : LegMap Z C.test) where
  PZ : Type
  [ring : CommRing PZ]
  ol : Oₗ →+* PZ
  base : Aᵢ[Z] →+* PZ
  regular : IsRegular (ol π₀)
  complete : IsAdicComplete (Ideal.span {ol π₀}) PZ
  modπ : PZ →+* PreTilt Z.O p
  onto : Function.Surjective modπ
  kernel : RingHom.ker modπ = Ideal.span {ol π₀}
  coeff (x) : modπ (base x) = x.coeff 0
  φ : PZ ≃+* PZ
  phi_ol (x) : φ (ol x) = ol x
  phi_base (x) : φ (base x) = base ((φᵢ[Z] ^ fᵥ) x)
  θ : PZ →+* Z.O
  theta_base : θ.comp base = WittVector.fontaineTheta Z.O p
  fromC : J.W.P →+* PZ
  extend : fromC.comp J.W.ol = ol
  extend_base (x : P.A) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    fromC (J.W.base x) =
      base (WittVector.map (PreTilt.map p (b.plus.comp C.integers.toRingHom)) (P.witt x))
  extend_φ : fromC.comp J.W.φ.toRingHom = φ.toRingHom.comp fromC
  extend_θ : θ.comp fromC = b.plus.comp (C.integers.toRingHom.comp J.W.θL)
  ker_θ : RingHom.ker θ = (RingHom.ker J.W.θL).map fromC
  [zp : Algebra ℤ_[p] Aᵢ[Z]]
  scalars (x : ℤ_[p]) : Z.inc (algebraMap ℤ_[p] _ x) = Z.zp x
  split : letI := L.zpOL
          Aᵢ[Z] ⊗[ℤ_[p]] Oₗ ≃+* (Fin fᵥ → PZ)
  factors : letI := L.zpOL
            ∀ (x : Aᵢ[Z]) (o : Oₗ) (i : Fin fᵥ),
              split (x ⊗ₜ[ℤ_[p]] o) i = base (((φᵢ[Z]).symm ^ i.val) x) * ol o

attribute [instance] RelativeWitt.ring

section IntegerBasis

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension

private theorem integerBasis (U : DivisionTower G v w p) [Algebra ℤ_[p] Oₗ] :
    Nonempty (Module.Basis (Fin (v.asIdeal.ramificationIdx ℤ * fᵥ)) ℤ_[p] Oₗ) := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm pp
  have hp : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← U.below]
    exact CharP.cast_eq_zero _ _
  have : v.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := ℤ) v.isPrime.ne_top pp).mpr hp
  have hnu : ¬ IsUnit (p : Oₗ) := fun hu => period_prime_nonunit p (by
    simpa only [map_natCast] using (hu.map (canonicalLocalGround g U.hw).intMap).map U.emb)
  have : IsHausdorff (Ideal.span {(p : Oₗ)}) Oₗ :=
    IsHausdorff.of_isDomain _ (Ideal.span_singleton_ne_top hnu)
  let e := (PadicInt.adicCompletionIntegersEquiv ℤ pp).toRingEquiv
  let b := Module.finBasisOfFinrankEq (q.adicCompletionIntegers ℚ) Oₗ
    (q.finrank_adicCompletionIntegers_of_finite (K := ℚ) (L := F) v)
  have he : (algebraMap (q.adicCompletionIntegers ℚ) Oₗ).comp e.toRingHom =
      algebraMap ℤ_[p] Oₗ := PadicInt.ringHom_eq_of_isHausdorff _ _
  refine ⟨b.mapCoeffs e.symm fun c x => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, ← he, RingHom.comp_apply,
    show e.toRingHom (e.symm c) = c from e.apply_symm_apply c]

end IntegerBasis

section RelativeScalars

private def wittBaseMap (b : LegMap Z C.test) : P.A →+* Aᵢ[Z] :=
  letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  (WittVector.map (PreTilt.map p (b.plus.comp C.integers.toRingHom))).comp P.witt.toRingHom

private theorem wittBaseMap_frob (b : LegMap Z C.test) (x : P.A) :
    wittBaseMap b (P.φp x) = φᵢ[Z] (wittBaseMap b x) := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let ι := PreTilt.map p (b.plus.comp C.integers.toRingHom)
  change WittVector.map ι (P.witt (P.φp x)) =
    φᵢ[Z] (WittVector.map ι (P.witt x))
  rw [P.frob_spec]
  apply WittVector.ext
  intro n
  rw [WittVector.map_coeff, WittVector.frobeniusEquiv_apply, WittVector.frobeniusEquiv_apply,
    WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP,
    WittVector.map_coeff, map_pow]

private theorem wittBaseMap_pow (b : LegMap Z C.test) (n : ℕ) (x : P.A) :
    wittBaseMap b ((P.φp ^ n) x) = (φᵢ[Z] ^ n) (wittBaseMap b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (wittBaseMap_frob b _).trans (congrArg (φᵢ[Z]) ih)

@[instance_reducible] private def relativePadicAlgebra (Z : LegTest p) : Algebra ℤ_[p] Aᵢ[Z] :=
  ((WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt Z.O p))).comp (WittVector.fromPadicInt p)).toAlgebra

private theorem relativePadicScalars (Z : LegTest p) :
    letI := relativePadicAlgebra Z
    ∀ x : ℤ_[p], Z.inc (algebraMap ℤ_[p] Aᵢ[Z] x) = Z.zp x := by
  let := relativePadicAlgebra Z
  intro x
  obtain ⟨t, ht, _, happrox⟩ := Z.integral x
  suffices h : algebraMap ℤ_[p] Aᵢ[Z] x = t by rw [h, ht]
  have : IsAdicComplete (Ideal.span {(p : Aᵢ[Z])}) Aᵢ[Z] := WittVector.isAdicCompleteIdealSpanP
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := Ideal.span {(p : Aᵢ[Z])}) inferInstance
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨a, ha, ht'⟩ := happrox n
  have he := map_dvd (algebraMap ℤ_[p] Aᵢ[Z]) ha
  rw [map_pow, map_natCast, map_sub, map_natCast] at he
  simpa only [sub_sub_sub_cancel_right] using dvd_sub he ht'

private theorem wittBaseMap_scalars (b : LegMap Z C.test) :
    letI := relativePadicAlgebra Z
    (wittBaseMap b).comp (algebraMap ℤ_[p] P.A) = algebraMap ℤ_[p] Aᵢ[Z] := by
  let := relativePadicAlgebra Z
  let : IsAdicComplete (Ideal.span {(p : Aᵢ[Z])}) Aᵢ[Z] := WittVector.isAdicCompleteIdealSpanP
  exact PadicInt.ringHom_eq_of_isHausdorff _ _

end RelativeScalars


section RelativeTensor

local notation "Pᵣ" => J.W.P
variable [Algebra P.A (WittVector p (PreTilt Z.O p))] [Algebra P.A J.W.P]
local notation "QZ" => Aᵢ[Z] ⊗[P.A] Pᵣ
local notation "inclW" => (Algebra.TensorProduct.includeLeftRingHom : Aᵢ[Z] →+* QZ)
local notation "inclC" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : Pᵣ →ₐ[P.A] QZ)

private theorem relativeModPi (hA : algebraMap P.A Aᵢ[Z] = wittBaseMap b)
    (hB : algebraMap P.A Pᵣ = J.W.base) :
    ∃ red : QZ →+* PreTilt Z.O p, Function.Surjective red ∧
      RingHom.ker red = Ideal.span {inclC (J.W.ol π₀)} ∧
      ∀ x : Aᵢ[Z], red (inclW x) = x.coeff 0 := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let f := J.W.modπ
  let g := (WittVector.constantCoeff : Aᵢ[Z] →+* PreTilt Z.O p)
  let h := PreTilt.map p (b.plus.comp C.integers.toRingHom)
  have hc (x : P.A) : f (algebraMap P.A Pᵣ x) = (P.witt x).coeff 0 := by
    rw [hB]
    exact J.W.coeff x
  have hf : Function.Surjective (f.comp (algebraMap P.A Pᵣ)) := by
    intro t
    obtain ⟨x, hx⟩ := P.witt.surjective (WittVector.teichmuller p t)
    exact ⟨x, by rw [RingHom.comp_apply, hc, hx, WittVector.teichmuller_coeff_zero]⟩
  have he : g.comp (algebraMap P.A Aᵢ[Z]) = (h.comp f).comp (algebraMap P.A Pᵣ) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hc, hA]
    exact WittVector.map_coeff h (P.witt x) 0
  have hk : RingHom.ker (f.comp (algebraMap P.A Pᵣ)) = Ideal.span {(p : P.A)} := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, hc, ← WittVector.constantCoeff_apply,
      ← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      ← map_natCast P.witt, map_dvd_iff P.witt]
  have hg : RingHom.ker g = (RingHom.ker (f.comp (algebraMap P.A Pᵣ))).map (algebraMap P.A Aᵢ[Z]) := by
    rw [hk, Ideal.map_span, Set.image_singleton, map_natCast]
    exact WittVector.ker_constantCoeff
  obtain ⟨red, hsur, hr, -, hker⟩ := quotientBaseChange f g h hf (WittVector.constantCoeff_surjective p) he hg
  rw [show RingHom.ker f = Ideal.span {J.W.ol π₀} from J.W.kernel,
    Ideal.map_span, Set.image_singleton] at hker
  exact ⟨red, hsur, hker, fun x => RingHom.congr_fun hr x⟩

private theorem relativeTheta (hA : algebraMap P.A Aᵢ[Z] = wittBaseMap b)
    (hB : algebraMap P.A Pᵣ = J.W.base) :
    ∃ θ : QZ →+* Z.O,
      θ.comp (inclW) = WittVector.fontaineTheta Z.O p ∧
      θ.comp (inclC) = b.plus.comp (C.integers.toRingHom.comp J.W.θL) ∧
      RingHom.ker θ = (RingHom.ker J.W.θL).map (inclC) := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  let : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  let : TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  let : TauCeti.Perfectoid.IsIntegralPerfectoid p 𝓞_ℂ_[p] := inferInstance
  let h := b.plus.comp C.integers.toRingHom
  have hf0 : Function.Surjective P.θ := by
    intro y
    obtain ⟨x, hx⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) y
    obtain ⟨z, hz⟩ := P.witt.surjective x
    exact ⟨z, by rw [P.theta_spec, hz, hx]⟩
  have hf : J.W.θL.comp (algebraMap P.A Pᵣ) = P.θ := by
    rw [hB]
    exact RingHom.ext J.W.theta_base
  have he : (WittVector.fontaineTheta Z.O p).comp (algebraMap P.A Aᵢ[Z]) =
      (h.comp J.W.θL).comp (algebraMap P.A Pᵣ) := by
    rw [RingHom.comp_assoc, hf, hA]
    apply RingHom.ext
    intro x
    change WittVector.fontaineTheta Z.O p (WittVector.map (PreTilt.map p h) (P.witt x)) = h (P.θ x)
    rw [WittVector.theta_natural, P.theta_spec]
  have hk0 : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) =
      Ideal.span {P.witt P.ξ} := by
    ext x
    obtain ⟨y,rfl⟩ := P.witt.surjective x
    rw [RingHom.mem_ker, ← P.theta_spec, ← RingHom.mem_ker, P.ker_theta,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, map_dvd_iff P.witt]
  have hk : RingHom.ker (WittVector.fontaineTheta Z.O p) =
      (RingHom.ker (J.W.θL.comp (algebraMap P.A Pᵣ))).map (algebraMap P.A Aᵢ[Z]) := by
    rw [hf, P.ker_theta, Ideal.map_span, Set.image_singleton, hA]
    exact WittVector.ker_fontaineTheta_eq_span_map h hk0
  obtain ⟨θ, -, hl, hr, hker⟩ := quotientBaseChange J.W.θL
    (WittVector.fontaineTheta Z.O p) h (hf.symm ▸ hf0)
    (TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p)) he hk
  exact ⟨θ, hl, by rw [hr, RingHom.comp_assoc], hker⟩

private theorem relativePhi (hA : algebraMap P.A Aᵢ[Z] = wittBaseMap b)
    (hB : algebraMap P.A Pᵣ = J.W.base) :
    ∃ φ : QZ ≃+* QZ,
      (∀ x : Aᵢ[Z], φ (inclW x) = inclW ((φᵢ[Z] ^ fᵥ) x)) ∧
      φ.toRingHom.comp (inclC) = (inclC).comp J.W.φ.toRingHom := by
  have hS : (φᵢ[Z] ^ fᵥ).toRingHom.comp (algebraMap P.A Aᵢ[Z]) =
      (algebraMap P.A Aᵢ[Z]).comp (P.φp ^ fᵥ).toRingHom := by
    rw [hA]
    exact RingHom.ext fun x => (wittBaseMap_pow b fᵥ x).symm
  have hT : J.W.φ.toRingHom.comp (algebraMap P.A Pᵣ) =
      (algebraMap P.A Pᵣ).comp (P.φp ^ fᵥ).toRingHom := by
    rw [hB]
    exact RingHom.ext J.W.phi_base
  obtain ⟨φ, hφ⟩ := tensorMapEquiv (P.φp ^ fᵥ) (φᵢ[Z] ^ fᵥ) J.W.φ hS hT
  refine ⟨φ, fun x => ?_, ?_⟩
  · change φ (x ⊗ₜ[P.A] (1 : Pᵣ)) = _
    rw [hφ, map_one]
    rfl
  · apply RingHom.ext
    intro x
    change φ ((1 : Aᵢ[Z]) ⊗ₜ[P.A] x) = _
    rw [hφ, map_one]
    rfl


private theorem relativeSplit (L : CyclicFactors J) (hA : algebraMap P.A Aᵢ[Z] = wittBaseMap b)
    (hB : algebraMap P.A Pᵣ = J.W.base) :
    letI := L.zpOL
    letI := relativePadicAlgebra Z
    ∃ split : Aᵢ[Z] ⊗[ℤ_[p]] Oₗ ≃+* (Fin fᵥ → QZ),
      (∀ x o i, split (x ⊗ₜ[ℤ_[p]] o) i =
        inclW (((φᵢ[Z]).symm ^ i.val) x) * inclC (J.W.ol o)) ∧
      IsRegular (inclC (J.W.ol π₀)) ∧ IsAdicComplete (Ideal.span {inclC (J.W.ol π₀)}) QZ := by
  let := L.zpOL
  let := relativePadicAlgebra Z
  let : IsScalarTower ℤ_[p] P.A Aᵢ[Z] := IsScalarTower.of_algebraMap_eq' (by
    rw [hA]
    exact (wittBaseMap_scalars b).symm)
  have hσ (x : P.A) : algebraMap P.A Aᵢ[Z] (P.φp x) = φᵢ[Z] (algebraMap P.A Aᵢ[Z] x) := by
    rw [hA]
    exact wittBaseMap_frob b x
  obtain ⟨split, hs⟩ := baseChangeSplit P.φp (φᵢ[Z]) hσ J.W.ol L.split
    (fun x o i => by rw [hB]; exact L.factors x o i)
  refine ⟨split, fun x o i => ?_, ?_⟩
  · rw [hs]
    change _ = (((φᵢ[Z]).symm ^ i.val) x ⊗ₜ[P.A] (1 : Pᵣ)) *
      ((1 : Aᵢ[Z]) ⊗ₜ[P.A] J.W.ol o)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨basis⟩ := integerBasis U
  let := Module.Free.of_basis basis
  let := Module.Finite.of_basis basis
  obtain ⟨hp, hc⟩ := completeFactor L.positive split p WittVector.isRegular_natCast
    WittVector.isAdicCompleteIdealSpanP
  have hne : (p : Oₗ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne
    (canonicalLocalUniformizer_irreducible v)
  have hnu : ¬ IsUnit (p : Oₗ) := fun hu => period_prime_nonunit p (by
    simpa only [map_natCast] using (hu.map (canonicalLocalGround g U.hw).intMap).map U.emb)
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn
    exact hnu (hn.isUnit_iff.mpr isUnit_one)
  have hassoc := hn.map ((inclC).comp J.W.ol)
  rw [map_pow, map_natCast] at hassoc
  exact regularComplete_of_associated_pow hp hc hn0 hassoc

end RelativeTensor

/-- Paper: Complete IV.2.8.3, p. 437. The ramified periods and the cyclic
splitting are available over every affinoid test over C. -/
theorem relativeWitt_exists (L : CyclicFactors J) (b : LegMap Z C.test) :
    Nonempty (RelativeWitt L b) := by
  let : Algebra P.A Aᵢ[Z] := (wittBaseMap b).toAlgebra
  let : Algebra P.A J.W.P := J.W.base.toAlgebra
  let QZ := Aᵢ[Z] ⊗[P.A] J.W.P
  let inclW : Aᵢ[Z] →+* QZ := Algebra.TensorProduct.includeLeftRingHom
  let inclC : J.W.P →+* QZ := (Algebra.TensorProduct.includeRight : J.W.P →ₐ[P.A] QZ).toRingHom
  let ol := inclC.comp J.W.ol
  obtain ⟨red, hsur, hker, hcoeff⟩ := relativeModPi (J := J) (b := b) (hA := rfl) (hB := rfl)
  obtain ⟨θ, hθ, hθC, hθker⟩ := relativeTheta (J := J) (b := b) (hA := rfl) (hB := rfl)
  obtain ⟨φ, hφ, hφC⟩ := relativePhi (J := J) (b := b) (hA := rfl) (hB := rfl)
  obtain ⟨split, hfac, hreg, hcomplete⟩ := relativeSplit (b := b) L (hA := rfl) (hB := rfl)
  refine ⟨{ PZ := QZ
            ol := ol
            base := inclW
            regular := hreg
            complete := hcomplete
            modπ := red
            onto := hsur
            kernel := hker
            coeff := hcoeff
            φ := φ
            phi_ol := ?_
            phi_base := hφ
            θ := θ
            theta_base := hθ
            fromC := inclC
            extend := rfl
            extend_base := ?_
            extend_φ := hφC.symm
            extend_θ := hθC
            ker_θ := hθker
            zp := relativePadicAlgebra Z
            scalars := relativePadicScalars Z
            split := split
            factors := hfac }⟩
  · intro x
    change φ (inclC (J.W.ol x)) = inclC (J.W.ol x)
    have h := RingHom.congr_fun hφC (J.W.ol x)
    change φ (inclC (J.W.ol x)) = inclC (J.W.φ (J.W.ol x)) at h
    rw [J.W.phi_ol] at h
    exact h
  · intro x
    change (1 : Aᵢ[Z]) ⊗ₜ[P.A] (J.W.base x) =
      wittBaseMap b x ⊗ₜ[P.A] (1 : J.W.P)
    change (1 : Aᵢ[Z]) ⊗ₜ[P.A] algebraMap P.A J.W.P x =
      algebraMap P.A Aᵢ[Z] x ⊗ₜ[P.A] (1 : J.W.P)
    rw [Algebra.algebraMap_eq_smul_one (R := P.A) (A := J.W.P), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- Paper: Complete IV.2.8.3, p. 437. The source neighbourhood ideal
(ϖ,h) in D_{w,R₀}. -/
@[expose] def familyAdicIdeal (U : DivisionTower G v w p)
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] : Ideal D₀[R] :=
  let π := LocalDisc.fromBase F H w R (PowerSeries.C ((canonicalLocalGround g U.hw).intMap π₀))
  Ideal.span {π, familyDivisionFactor G v w R 0}

/-- Paper: Complete IV.2.8.3, p. 437. The weak topology on ramified
Witt vectors uses π and the Teichmüller lift of the tilt pseudouniformizer. -/
@[expose] def RelativeWitt.weakIdeal (B : RelativeWitt L b) : Ideal B.PZ :=
  Ideal.span {B.ol π₀, B.base (WittVector.teichmuller p (Z.ξ.coeff 0))}

/-- Paper: Complete IV.2.8.3.1 (sht:familysub), p. 437. Continuity in
terms of neighbourhood ideals, restriction to i₁ and Frobenius equivariance. -/
structure FamilySubstitution (B : RelativeWitt L b)
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] where
  u : D₀[R] →+* B.PZ
  continuous (m : ℕ) : ∃ k : ℕ, familyAdicIdeal U R ^ k ≤ (B.weakIdeal ^ m).comap u
  restriction : u.comp (LocalDisc.baseChange F H w (Algebra.ofId (𝓞 F) R)) =
    B.fromC.comp (J.i 1)
  equivariant : u.comp (familyLocalFrobenius G sᵥ R) = B.φ.toRingHom.comp u

variable {B : RelativeWitt L b}

/-- Paper: Complete IV.2.8.3.1, p. 437. Every parameter has Frobenius-fixed image. -/
theorem FamilySubstitution.fixed (u : FamilySubstitution B R) (a : R) :
    B.φ (u.u (PowerSeries.C (LocalCoeffRing.fromParam F H w R a))) =
      u.u (PowerSeries.C (LocalCoeffRing.fromParam F H w R a)) := by
  have h := RingHom.congr_fun u.equivariant (PowerSeries.C (LocalCoeffRing.fromParam F H w R a))
  exact h.symm.trans (congrArg u.u (familyLocalFrobenius_fromParam G sᵥ R a))

/-- Paper: Complete IV.2.8.3.1, p. 437. The image of t_v generates the leg ideal. -/
theorem FamilySubstitution.leg (u : FamilySubstitution B R) :
    Ideal.span {u.u t₀[R]} = RingHom.ker B.θ := by
  let a := Algebra.ofId (𝓞 F) R
  have f : (LocalDisc.baseChange F H w a).comp (LocalDisc.fromBase F H w (𝓞 F)) =
      LocalDisc.fromBase F H w R := by
    change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  have h : u.u t₀[R] = B.fromC (J.i 1 t₀[𝓞 F]) :=
    (congrArg u.u (RingHom.congr_fun f (G.localDivisionFactor v w 1)).symm).trans
      (RingHom.congr_fun u.restriction t₀[𝓞 F])
  rw [B.ker_θ, ← J.first_parameter, Ideal.map_span, Set.image_singleton, h]

section BaseContinuity

private theorem relativeWitt_mem_weakIdeal (B : RelativeWitt L b) (x : B.PZ)
    (h : (p : Z.O) ∣ (B.modπ x).untilt) : x ∈ B.weakIdeal := by
  obtain ⟨a, ha⟩ := h
  let θ := WittVector.fontaineTheta Z.O p
  obtain ⟨y, hy⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (A := Z.O) a
  let z := WittVector.teichmuller p (B.modπ x) - (p : Aᵢ[Z]) * y
  have hz : z ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hy, WittVector.fontaineTheta_teichmuller,
      ha, sub_self]
  have hc : z.coeff 0 = B.modπ x := by
    dsimp only [z]
    rw [← WittVector.constantCoeff_apply, map_sub, map_mul]
    simp only [WittVector.constantCoeff_apply, WittVector.coeff_p_zero, zero_mul, sub_zero,
      WittVector.teichmuller_coeff_zero]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Z.kernel ▸ hz)
  have hmod : B.modπ x = Z.ξ.coeff 0 * q.coeff 0 := by
    rw [← hc, hq, WittVector.mul_coeff_zero]
  let t := B.base (WittVector.teichmuller p (Z.ξ.coeff 0))
  let u := B.base (WittVector.teichmuller p (q.coeff 0))
  have ht : x - t * u ∈ RingHom.ker B.modπ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hmod]
    simp only [t, u, B.coeff, WittVector.teichmuller_coeff_zero, sub_self]
  have hle : Ideal.span {B.ol π₀} ≤ B.weakIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hu : t * u ∈ B.weakIdeal :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact sub_add_cancel x (t * u) ▸ B.weakIdeal.add_mem (hle (B.kernel ▸ ht)) hu

private theorem baseSubstitution_weak (B : RelativeWitt L b) :
    familyAdicIdeal U (𝓞 F) ≤ B.weakIdeal.radical.comap (B.fromC.comp (J.i 1)) := by
  let j := B.fromC.comp (J.i 1)
  let a := (sᵥ).intMap π₀
  let E := (B.modπ.comp j).comp (LocalDisc.fromBase F H w (𝓞 F))
  let h := familyDivisionFactor G v w (𝓞 F) 0
  let q := v.asIdeal.absNorm - 1
  have hπ : E (PowerSeries.C a) = 0 := by
    have hpV : (p : w.adicCompletionIntegers H) ≠ 0 := fun hx =>
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
        (by simpa only [map_natCast, map_zero] using congrArg U.emb hx)
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      hpV
      (localUniformizer_irreducible sᵥ _ (canonicalLocalUniformizer_irreducible v))
    have hd := map_dvd (E.comp PowerSeries.C) hk.dvd
    have hp : (p : PreTilt Z.O p) = 0 := CharP.cast_eq_zero _ _
    rw [map_natCast, hp, map_pow, zero_dvd_iff] at hd
    let : IsReduced (PreTilt Z.O p) := TauCeti.isReduced_of_perfectRing (PreTilt Z.O p) p
    exact IsReduced.eq_zero _ ⟨k, hd⟩
  have hδ : B.modπ (j t₀[𝓞 F]) = (B.modπ (j h)) ^ q := by
    have hd : PowerSeries.C a ∣ G.localDivisionFactor v w 1 - PowerSeries.X ^ q := by
      rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
        G.localDivisionFactor_mod_uniformizer sᵥ _ (canonicalLocalUniformizer_irreducible v) 0,
        map_pow, PowerSeries.map_X, pow_zero, one_mul, sub_self]
    have hv := map_dvd E hd
    have hx : G.localDivisionFactor v w 0 = PowerSeries.X := by
      rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
    rw [hπ, map_sub, map_pow, ← hx, zero_dvd_iff, sub_eq_zero] at hv
    exact hv
  have hker : B.θ (j t₀[𝓞 F]) = 0 := by
    rw [← RingHom.mem_ker, B.ker_θ, ← J.first_parameter]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  let z := B.base (WittVector.teichmuller p (B.modπ (j t₀[𝓞 F])))
  have hz : z - j t₀[𝓞 F] ∈ RingHom.ker B.modπ := by
    rw [RingHom.mem_ker, map_sub, B.coeff, WittVector.teichmuller_coeff_zero, sub_self]
  have hz' := map_dvd B.θ (Ideal.mem_span_singleton.mp (B.kernel ▸ hz))
  have hθz : B.θ z = (B.modπ (j t₀[𝓞 F])).untilt := by
    exact (RingHom.congr_fun B.theta_base _).trans (WittVector.fontaineTheta_teichmuller _)
  rw [map_sub, hker, sub_zero, hθz, hδ, map_pow] at hz'
  have hpL : (p : Oₗ) ≠ 0 := fun hx =>
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg (U.emb.comp (sᵥ).intMap) hx)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hpL
    (canonicalLocalUniformizer_irreducible v)
  have hd := map_dvd (B.θ.comp B.ol) he.dvd
  rw [map_natCast, map_pow] at hd
  have hp := hd.trans (pow_dvd_pow_of_dvd hz' e)
  rw [← pow_mul] at hp
  have hh : j h ∈ B.weakIdeal.radical := by
    refine ⟨q * e, relativeWitt_mem_weakIdeal B _ ?_⟩
    rwa [map_pow, map_pow]
  have hx : j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)) ∈ B.weakIdeal := by
    apply (show RingHom.ker B.modπ ≤ B.weakIdeal by
      rw [B.kernel]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _)))
    exact RingHom.mem_ker.mpr hπ
  exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr
    ⟨Ideal.le_radical hx, Set.singleton_subset_iff.mpr hh⟩)

end BaseContinuity

/-- Paper: Complete IV.2.8.3.1, p. 437. For R₀=A the original i₁ suffices. -/
theorem familySubstitution_base (B : RelativeWitt L b) :
    ∃ u : FamilySubstitution B (𝓞 F), u.u = B.fromC.comp (J.i 1) := by
  refine ⟨⟨B.fromC.comp (J.i 1), ?_, ?_, ?_⟩, rfl⟩
  · intro m
    have hfg : (familyAdicIdeal U (𝓞 F)).FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      ((Ideal.map_le_iff_le_comap).mpr (baseSubstitution_weak B)) (Ideal.FG.map hfg _)
    refine ⟨k * m, (Ideal.map_le_iff_le_comap).mp ?_⟩
    rw [Ideal.map_pow, pow_mul]
    exact Ideal.pow_right_mono hk m
  · rw [Algebra.ofId_self, LocalDisc.baseChange_id, RingHom.comp_id]
  · rw [RingHom.comp_assoc, J.first_equivariant, ← RingHom.comp_assoc,
      B.extend_φ, RingHom.comp_assoc]

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The composite still
identifies the source with the Frobenius pullback. -/
theorem FamilySubstitution.comp_frob (u : FamilySubstitution B S) (a : R →ₐ[𝓞 F] S) :
    (u.u.comp (LocalDisc.baseChange F H w a)).comp (familyLocalFrobenius G sᵥ R) =
      B.φ.toRingHom.comp (u.u.comp (LocalDisc.baseChange F H w a)) := by
  rw [RingHom.comp_assoc, LocalDisc.baseChange_comp_familyLocalFrobenius,
    ← RingHom.comp_assoc, u.equivariant, RingHom.comp_assoc]


/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Substitutions restrict by composition. -/
theorem FamilySubstitution.restrict (u : FamilySubstitution B S) (a : R →ₐ[𝓞 F] S) :
    ∃ t : FamilySubstitution B R, t.u = u.u.comp (LocalDisc.baseChange F H w a) := by
  have hb : (LocalDisc.baseChange F H w a).comp (LocalDisc.fromBase F H w R) =
      LocalDisc.fromBase F H w S := by
    change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  have hi : (familyAdicIdeal U R).map (LocalDisc.baseChange F H w a) = familyAdicIdeal U S := by
    have h (x) := RingHom.congr_fun hb x
    dsimp only [familyAdicIdeal, familyDivisionFactor]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact congrArg₂ (fun x y => Ideal.span {x, y}) (h _) (h _)
  refine ⟨⟨_, ?_, ?_, u.comp_frob a⟩, rfl⟩
  · intro m
    obtain ⟨k, hk⟩ := u.continuous m
    refine ⟨k, ?_⟩
    rw [← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap, Ideal.map_pow, hi]
    exact hk
  · have h : a.comp (Algebra.ofId (𝓞 F) R) = Algebra.ofId (𝓞 F) S :=
      AlgHom.ext (fun x => a.commutes x)
    rw [RingHom.comp_assoc, ← LocalDisc.baseChange_comp, h, u.restriction]

local notation "ι[" Z "]" => algebraMap Aᵢ[Z] (Localization.Away (LegTest.ξ Z))
local notation "φι[" Z "]" => RingHom.comp ι[Z] (RingEquiv.toRingHom φᵢ[Z])
local notation "Dₜ[" R "]" => AdicLocalRing G v w R
local notation "l[" R "," i "]" =>
  legMap G sᵥ R (algebraMap D₀[R] Dₜ[R]) i
local notation "N[" u "," X "]" =>
  PullbackModule (RingHom.comp (FamilySubstitution.u u) (localFamilyDiscMap F H w R))
    (Shtuka.carrier X)
local notation "ΣN[" u "," X "]" => Fin fᵥ → N[u,X]
local notation "ξₗ" => RelativeWitt.base B (LegTest.ξ Z)
local notation "ℓ" => algebraMap (RelativeWitt.PZ B) (Localization.Away ξₗ)
local notation "deg" => v.asIdeal.ramificationIdx ℤ * fᵥ

variable {X : Shtuka.{0,0,0,0} G R r} {a : AdicExtensionAt X v w U.hw}
variable {u : FamilySubstitution B R}

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Base change of α by
u, then cyclic transport. The wrap uses the original α on generators,
after clearing a power of ξ. No global basis of the family is required. -/
structure FamilyCyclic (u : FamilySubstitution B R) (a : AdicExtensionAt X v w U.hw) where
  divides : u.u t₀[R] ∣ ξₗ
  extend : Dₜ[R] →+* Localization.Away ξₗ
  square : extend.comp (algebraMap D₀[R] Dₜ[R]) = (ℓ).comp u.u
  target : PullbackModule l[R,0] X.carrier →ₛₗ[extend] PullbackModule ℓ N[u,X]
  target_tmul (m : X.carrier) : target (PullbackModule.tmul l[R,0] 1 m) =
    PullbackModule.tmul ℓ 1 (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) 1 m)
  [action : Module Aᵢ[Z] (ΣN[u,X])]
  scalar (s : Aᵢ[Z]) (x : ΣN[u,X]) (i : Fin fᵥ) :
    (s • x) i = B.base (((φᵢ[Z]).symm ^ i.val) s) • x i
  finite : Module.Finite Aᵢ[Z] (ΣN[u,X])
  projective : Module.Projective Aᵢ[Z] (ΣN[u,X])
  rank (q : PrimeSpectrum Aᵢ[Z]) : Module.rankAtStalk (R := Aᵢ[Z]) (ΣN[u,X]) q = r * (deg)
  linear : PullbackModule φι[Z] (ΣN[u,X]) ≃ₗ[Localization.Away Z.ξ]
    PullbackModule ι[Z] (ΣN[u,X])
  next (i j : Fin fᵥ) (h : i.val + 1 = j.val) (x : N[u,X]) :
    linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
      PullbackModule.tmul ι[Z] 1 (Pi.single j x)
  last (i : Fin fᵥ) (h : i.val + 1 = fᵥ) (s : B.PZ) (m : X.carrier) :
    let x := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m
    ∃ (k : ℕ) (y : N[u,X]),
      (ℓ ξₗ ^ k * ℓ (B.φ s)) • target (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) =
        PullbackModule.tmul ℓ 1 y ∧
      ι[Z] Z.ξ ^ k • linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
        PullbackModule.tmul ι[Z] 1 (Pi.single ⟨0, L.positive⟩ y)

section FamilyConstruction

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension
private theorem cancelTwist {A : Type*} [CommRing A] (σ : A ≃+* A) (x : A) (n : ℕ) :
    (σ ^ n) ((σ.symm ^ n) x) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ σ, pow_succ' σ.symm]
    exact (congrArg (σ ^ n) (σ.apply_symm_apply ((σ.symm ^ n) x))).trans ih


private theorem relativeLeg_regular (B : RelativeWitt L b) : IsRegular (B.base Z.ξ) := by
  obtain ⟨e, he⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.associated_untilt_coeff_zero Z.kernel
  have hsharp : IsRegular (Z.ξ.coeff 0).untilt :=
    IsRegular.of_mul_left (he.symm ▸ Z.regular)
  have hr : IsRegular (B.modπ (B.base Z.ξ)) := by
    rw [B.coeff]
    exact isRegular_iff_mem_nonZeroDivisors.mpr
      (PreTilt.mem_nonZeroDivisors_of_untilt (isRegular_iff_mem_nonZeroDivisors.mp hsharp))
  let := B.complete
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  apply IsHausdorff.haus (I := Ideal.span {B.ol π₀}) inferInstance
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have hzero : B.modπ x = 0 := hr.left (by
      change B.modπ (B.base Z.ξ) * B.modπ x = B.modπ (B.base Z.ξ) * 0
      rw [← map_mul, hx, map_zero, mul_zero])
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (B.kernel ▸ (RingHom.mem_ker.mpr hzero))
    rw [hy, pow_succ']
    apply mul_dvd_mul_left
    apply ih
    apply B.regular.left
    change B.ol π₀ * (B.base Z.ξ * y) = B.ol π₀ * 0
    rw [mul_zero, ← mul_assoc, mul_comm (B.ol π₀) (B.base Z.ξ), mul_assoc, ← hy, hx]

private theorem familyRankData (B : RelativeWitt L b)
    (u : FamilySubstitution B R) (X : Shtuka.{0,0,0,0} G R r)
    (β : Fin fᵥ → Aᵢ[Z] →+* B.PZ)
    (hb : ∀ i s, β i s = B.base (((φᵢ[Z]).symm ^ i.val) s))
    [Module Aᵢ[Z] (ΣN[u,X])]
    (hs : ∀ (s : Aᵢ[Z]) (x : ΣN[u,X]) i, (s • x) i = β i s • x i) :
    Module.Finite Aᵢ[Z] (ΣN[u,X]) ∧ Module.Projective Aᵢ[Z] (ΣN[u,X]) ∧
      ∀ q : PrimeSpectrum Aᵢ[Z], Module.rankAtStalk (R := Aᵢ[Z]) (ΣN[u,X]) q = r * deg := by
  let := L.zpOL
  let := B.zp
  let a := RingHom.pi (f := fun _ : Fin fᵥ => B.PZ) β
  let : Algebra Aᵢ[Z] (Fin fᵥ → B.PZ) := a.toAlgebra
  have he (s : Aᵢ[Z]) : B.split (algebraMap Aᵢ[Z] (Aᵢ[Z] ⊗[ℤ_[p]] Oₗ) s) =
      algebraMap Aᵢ[Z] (Fin fᵥ → B.PZ) s := by
    funext i
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, B.factors,
      map_one, mul_one]
    exact (hb i s).symm
  let iso : Aᵢ[Z] ⊗[ℤ_[p]] Oₗ ≃ₗ[Aᵢ[Z]] (Fin fᵥ → B.PZ) :=
    { B.split.toAddEquiv with
      map_smul' := fun s x => by
        change B.split (s • x) = s • B.split x
        rw [Algebra.smul_def, map_mul, he, Algebra.smul_def] }
  obtain ⟨basis⟩ := integerBasis U
  let b := (basis.baseChange (Aᵢ[Z])).map iso
  let V := (Vect.pullback (u.u.comp (localFamilyDiscMap F H w R)) r).obj ⟨X.carrier, X.rank_eq⟩
  let : Module.Finite B.PZ (N[u,X]) := V.finite
  let : Module.Projective B.PZ (N[u,X]) := V.projective
  have hRank (q : PrimeSpectrum B.PZ) : Module.rankAtStalk (N[u,X]) q = r := V.rank_eq q
  exact productRankData (M := N[u,X]) b hRank hs

private theorem familyRamified_data (u : FamilySubstitution B R) (a : AdicExtensionAt X v w U.hw) :
    u.u t₀[R] ∣ ξₗ ∧
    ∃ (ext : Dₜ[R] →+* Localization.Away ξₗ),
      ext.comp (algebraMap D₀[R] Dₜ[R]) = (ℓ).comp u.u ∧
      ∃ (target : PullbackModule l[R,0] X.carrier →ₛₗ[ext] PullbackModule ℓ N[u,X]),
        (∀ m : X.carrier, target (PullbackModule.tmul l[R,0] 1 m) =
          PullbackModule.tmul ℓ 1 (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) 1 m)) ∧
        ∃ Frob : PullbackModule ((ℓ).comp B.φ.toRingHom) N[u,X] ≃ₗ[Localization.Away ξₗ]
          PullbackModule ℓ N[u,X],
          ∀ s m, Frob (PullbackModule.tmul ((ℓ).comp B.φ.toRingHom) 1
              (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)) =
            ℓ (B.φ s) • target (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) := by
  have hd : u.u t₀[R] ∣ ξₗ := by
    rw [← Ideal.mem_span_singleton, u.leg, RingHom.mem_ker]
    have h := RingHom.congr_fun B.theta_base Z.ξ
    rw [RingHom.comp_apply] at h
    rw [h, ← RingHom.mem_ker, Z.kernel]
    exact Ideal.mem_span_singleton_self _
  let i := localFamilyDiscMap F H w R
  let σ := familyLocalFrobenius G sᵥ R
  have h0 : l[R,0] = (algebraMap D₀[R] Dₜ[R]).comp i := by
    rw [legMap, pow_zero, RingHom.one_def, RingHom.id_comp]
  have h1 : l[R,1] = (algebraMap D₀[R] Dₜ[R]).comp (σ.comp i) := by
    rw [legMap, pow_one]
  let α := (PullbackModule.congr h1.symm X.carrier).trans
    (a.adicComp.trans (PullbackModule.congr h0 X.carrier))
  obtain ⟨ext, he, target, ht, Frob, hF⟩ := ramifiedComparison (Q := Dₜ[R]) i u.u σ B.φ t₀[R] ξₗ u.equivariant hd α
  let : RingHomCompTriple (RingHom.id Dₜ[R]) ext ext := ⟨RingHom.comp_id _⟩
  let target' : PullbackModule l[R,0] X.carrier →ₛₗ[ext] PullbackModule ℓ N[u,X] :=
    target.comp (PullbackModule.congr h0 X.carrier).toLinearMap
  have ht' (m : X.carrier) : target' (PullbackModule.tmul l[R,0] 1 m) =
      PullbackModule.tmul ℓ 1 (PullbackModule.tmul (u.u.comp i) 1 m) := by
    simpa only [target', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.congr_tmul] using ht m
  have hF' (s : B.PZ) (m : X.carrier) :
      Frob (PullbackModule.tmul ((ℓ).comp B.φ.toRingHom) 1 (PullbackModule.tmul (u.u.comp i) s m)) =
      ℓ (B.φ s) • target' (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) := by
    rw [hF]
    simp only [target', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, α,
      LinearEquiv.trans_apply, PullbackModule.congr_tmul]
  exact ⟨hd, ext, he, target', ht', Frob, hF'⟩

private theorem familyShiftData (u : FamilySubstitution B R) (X : Shtuka.{0,0,0,0} G R r)
    (Frob : PullbackModule ((ℓ).comp B.φ.toRingHom) N[u,X] ≃ₗ[Localization.Away ξₗ]
      PullbackModule ℓ N[u,X])
    [Module.Finite B.PZ (N[u,X])] [Module.Projective B.PZ (N[u,X])]
    [Module Aᵢ[Z] (ΣN[u,X])] [Module.Finite Aᵢ[Z] (ΣN[u,X])] [Module.Projective Aᵢ[Z] (ΣN[u,X])]
    (hs : ∀ (s : Aᵢ[Z]) (x : ΣN[u,X]) (i : Fin fᵥ),
      (s • x) i = B.base (((φᵢ[Z]).symm ^ i.val) s) • x i)
    (hrank : ∀ q : PrimeSpectrum Aᵢ[Z], Module.rankAtStalk (R := Aᵢ[Z]) (ΣN[u,X]) q = r * deg) :
      ∃ E : PullbackModule φι[Z] (ΣN[u,X]) ≃ₗ[Localization.Away Z.ξ] PullbackModule ι[Z] (ΣN[u,X]),
        (∀ i j : Fin fᵥ, i.val + 1 = j.val → ∀ x : N[u,X],
          E (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
            PullbackModule.tmul ι[Z] 1 (Pi.single j x)) ∧
        (∀ i : Fin fᵥ, i.val + 1 = fᵥ → ∀ x : N[u,X], ∃ (k : ℕ) (y : N[u,X]),
          ℓ ξₗ ^ k • Frob (PullbackModule.tmul ((ℓ).comp B.φ.toRingHom) 1 x) =
            PullbackModule.tmul ℓ 1 y ∧
          ι[Z] Z.ξ ^ k • E (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
            PullbackModule.tmul ι[Z] 1 (Pi.single ⟨0,L.positive⟩ y)) := by
  let β (i : Fin fᵥ) := B.base.comp ((φᵢ[Z]).symm ^ i.val).toRingHom
  have hn (i j : Fin fᵥ) (h : i.val + 1 = j.val) (s : Aᵢ[Z]) :
      β j (φᵢ[Z] s) = β i s := by
    simp only [β, RingHom.comp_apply, ← h, pow_succ]
    exact congrArg (fun x => B.base (((φᵢ[Z]).symm ^ i.val) x)) ((φᵢ[Z]).symm_apply_apply s)
  have hw (i : Fin fᵥ) (h : i.val + 1 = fᵥ) (s : Aᵢ[Z]) :
      β ⟨0,L.positive⟩ (φᵢ[Z] s) = B.φ (β i s) := by
    simp only [β, RingHom.comp_apply, pow_zero, B.phi_base]
    have ha : (φᵢ[Z] ^ fᵥ) (((φᵢ[Z]).symm ^ i.val) s) = φᵢ[Z] s := by
      rw [show φᵢ[Z] ^ fᵥ = φᵢ[Z] * φᵢ[Z] ^ i.val from
        (congrArg (φᵢ[Z] ^ ·) h.symm).trans (pow_succ' (φᵢ[Z]) i.val)]
      exact congrArg (φᵢ[Z]) (cancelTwist (φᵢ[Z]) s i.val)
    exact congrArg B.base ha.symm
  obtain ⟨E, hnext, hlast⟩ := cyclicShift L.positive (φᵢ[Z]).toRingHom Z.ξ B.φ
    β hs hn hw hrank ξₗ rfl (relativeLeg_regular B) Frob
  exact ⟨E, hnext, hlast⟩

@[instance_reducible] private def familyAction (u : FamilySubstitution B R) (X : Shtuka.{0,0,0,0} G R r) :
    Module Aᵢ[Z] (ΣN[u,X]) :=
  Module.compHom (ΣN[u,X]) (RingHom.pi (f := fun _ => B.PZ)
    (fun (i : Fin fᵥ) => B.base.comp ((φᵢ[Z]).symm ^ i.val).toRingHom))

private theorem familyAction_scalar (u : FamilySubstitution B R) (X : Shtuka.{0,0,0,0} G R r) :
    letI := familyAction u X
    ∀ (s : Aᵢ[Z]) (x : ΣN[u,X]) (i : Fin fᵥ),
      (s • x) i = B.base (((φᵢ[Z]).symm ^ i.val) s) • x i := by
  intro s x i
  rfl

private theorem familyAction_rank (u : FamilySubstitution B R) (X : Shtuka.{0,0,0,0} G R r) :
    letI := familyAction u X
    Module.Finite Aᵢ[Z] (ΣN[u,X]) ∧ Module.Projective Aᵢ[Z] (ΣN[u,X]) ∧
      ∀ q : PrimeSpectrum Aᵢ[Z], Module.rankAtStalk (R := Aᵢ[Z]) (ΣN[u,X]) q = r * deg := by
  let := familyAction u X
  exact familyRankData B u X (fun i => B.base.comp ((φᵢ[Z]).symm ^ i.val).toRingHom)
    (fun _ _ => rfl) (familyAction_scalar u X)

end FamilyConstruction

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The resulting
Frobenius has rank r[L:ℚ_p] and is invertible off the leg. -/
theorem familyCyclic_exists (u : FamilySubstitution B R) (a : AdicExtensionAt X v w U.hw) :
    Nonempty (FamilyCyclic u a) := by
  obtain ⟨hd, ext, he, target', ht', Frob, hF'⟩ := familyRamified_data u a
  let := familyAction u X
  have hs := familyAction_scalar u X
  obtain ⟨hfin, hproj, hrank⟩ := familyAction_rank u X
  let : Module.Finite Aᵢ[Z] (ΣN[u,X]) := hfin
  let : Module.Projective Aᵢ[Z] (ΣN[u,X]) := hproj
  let V := (Vect.pullback (u.u.comp (localFamilyDiscMap F H w R)) r).obj ⟨X.carrier, X.rank_eq⟩
  let : Module.Finite B.PZ (N[u,X]) := V.finite
  let : Module.Projective B.PZ (N[u,X]) := V.projective
  obtain ⟨E, hnext, hlast⟩ := familyShiftData u X Frob hs hrank
  refine ⟨{ divides := hd
            extend := ext
            square := he
            target := target'
            target_tmul := ht'
            action := familyAction u X
            scalar := hs
            finite := hfin
            projective := hproj
            rank := hrank
            linear := E
            next := hnext
            last := ?_ }⟩
  intro i h s m
  obtain ⟨k, y, hy, he⟩ := hlast i h (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)
  refine ⟨k, y, ?_, he⟩
  rw [mul_smul, ← hF' s m]
  exact hy

/-- Paper: Complete IV.2.8.3, p. 437. The rank in the cyclic formula is n = r[L:ℚ_p]. -/
theorem familyCyclic_rank (L : CyclicFactors J) (r : ℕ) :
    letI := L.qpL
    r * (deg) = r * Module.finrank ℚ_[p] (v.adicCompletion F) :=
  congrArg (r * ·) L.degree.symm

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Both directions
are meromorphic with a uniform pole bound on an affinoid. -/
theorem FamilyCyclic.bounded (M : FamilyCyclic u a) :
    letI := M.action
    ∃ k : ℕ, ∀ x : ΣN[u,X],
      (∃ y : ΣN[u,X], ι[Z] Z.ξ ^ k • M.linear (PullbackModule.tmul φι[Z] 1 x) =
        PullbackModule.tmul ι[Z] 1 y) ∧
      (∃ y : ΣN[u,X], ι[Z] Z.ξ ^ k • M.linear.symm (PullbackModule.tmul ι[Z] 1 x) =
        PullbackModule.tmul φι[Z] 1 y) := by
  let := M.action
  have hι (x : Aᵢ[Z]) : ∃ y, ι[Z] y = ι[Z] x := ⟨x, rfl⟩
  have hφ (x : Aᵢ[Z]) : ∃ y, φι[Z] y = ι[Z] x :=
    ⟨(φᵢ[Z]).symm x, congrArg ι[Z] ((φᵢ[Z]).apply_symm_apply x)⟩
  have h := eventually_clear_finite M.finite hι (fun x => ⟨φᵢ[Z] x, rfl⟩)
    (M.linear.toLinearMap.comp (PullbackModule.toBase φι[Z] _))
  have h' := eventually_clear_finite M.finite hφ hφ
    (M.linear.symm.toLinearMap.comp (PullbackModule.toBase ι[Z] _))
  obtain ⟨k, hk, hk'⟩ := (h.and h').exists
  refine ⟨k, fun x => ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
    using And.intro (hk x) (hk' x)

section TestChange

section TensorEquivalence

local notation "Pᵣ" => J.W.P
variable [Algebra P.A (WittVector p (PreTilt Z.O p))] [Algebra P.A J.W.P]
local notation "QZ" => Aᵢ[Z] ⊗[P.A] Pᵣ
local notation "inclW" => (Algebra.TensorProduct.includeLeftRingHom : Aᵢ[Z] →+* QZ)
local notation "inclC" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : Pᵣ →ₐ[P.A] QZ)

private theorem relativeWitt_tensorEquiv (B : RelativeWitt L b)
    (hA : algebraMap P.A Aᵢ[Z] = wittBaseMap b)
    (hB : algebraMap P.A Pᵣ = J.W.base) :
    ∃ e : QZ ≃+* B.PZ, e.toRingHom.comp (inclW) = B.base ∧
      e.toRingHom.comp (inclC) = B.fromC := by
  let := L.zpOL
  let := B.zp
  let : IsAdicComplete (Ideal.span {(p : Aᵢ[Z])}) Aᵢ[Z] := WittVector.isAdicCompleteIdealSpanP
  let : IsScalarTower ℤ_[p] P.A Aᵢ[Z] := IsScalarTower.of_algebraMap_eq'
    (PadicInt.ringHom_eq_of_isHausdorff _ _)
  have he : B.base.comp (algebraMap P.A Aᵢ[Z]) = B.fromC.comp (algebraMap P.A Pᵣ) := by
    rw [hA, hB]
    exact RingHom.ext fun x => (B.extend_base x).symm
  let g := Algebra.TensorProduct.liftRingHom B.base B.fromC he
  have hσ (x : P.A) : algebraMap P.A Aᵢ[Z] (P.φp x) =
      φᵢ[Z] (algebraMap P.A Aᵢ[Z] x) := by
    rw [hA]
    exact wittBaseMap_frob b x
  obtain ⟨e, he⟩ := baseChangeSplit P.φp (φᵢ[Z]) hσ J.W.ol L.split
    (fun x o i => by rw [hB]; exact L.factors x o i)
  have h (x : Aᵢ[Z] ⊗[ℤ_[p]] Oₗ) (i : Fin fᵥ) : g (e x i) = B.split x i := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, Pi.add_apply, map_add, hx, hy, map_add, Pi.add_apply]
    | tmul x o =>
      rw [he, B.factors, Algebra.TensorProduct.liftRingHom_tmul]
      exact congrArg (B.base (((φᵢ[Z]).symm ^ i.val) x) * ·) (RingHom.congr_fun B.extend o)
  let i : Fin fᵥ := ⟨0, L.positive⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      let x' := e.symm (fun _ => x)
      let y' := e.symm (fun _ => y)
      have hh : B.split x' = B.split y' := by
        funext i
        rw [← h, ← h, show e x' = fun _ => x from e.apply_symm_apply _, show e y' = fun _ => y from e.apply_symm_apply _]
        exact hxy
      have heq := congrArg e (B.split.injective hh)
      rw [show e x' = fun _ => x from e.apply_symm_apply _, show e y' = fun _ => y from e.apply_symm_apply _] at heq
      exact congrFun heq i
    · intro y
      let x := B.split.symm (fun _ => y)
      refine ⟨e x i, (h x i).trans (congrFun (B.split.apply_symm_apply _) i)⟩
  refine ⟨RingEquiv.ofBijective g hg, ?_, ?_⟩
  · exact Algebra.TensorProduct.liftRingHom_comp_includeLeftRingHom _ _ _
  · exact Algebra.TensorProduct.liftRingHom_comp_includeRight _ _ _

end TensorEquivalence

private theorem wittBaseMap_comp (f : LegMap W Z) :
    (WittVector.map (PreTilt.map p f.plus)).comp (wittBaseMap b) =
      wittBaseMap (f.arrow ≫ b.arrow) := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  dsimp only [wittBaseMap]
  rw [← RingHom.comp_assoc, ← WittVector.map_comp, ← PreTilt.map_comp]
  rfl

private theorem wittMap_pow (f : LegMap W Z) (n : ℕ) (x : Aᵢ[Z]) :
    WittVector.map (PreTilt.map p f.plus) ((φᵢ[Z] ^ n) x) =
      (φᵢ[W] ^ n) (WittVector.map (PreTilt.map p f.plus) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (WittVector.map_frobeniusEquiv _ _).trans (congrArg (φᵢ[W]) ih)

private theorem relativeWitt_change_maps (B : RelativeWitt L b) (f : LegMap W Z)
    (BW : RelativeWitt L (f.arrow ≫ b.arrow)) :
    ∃ ψ : B.PZ →+* BW.PZ, ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)) ∧
      ψ.comp B.fromC = BW.fromC ∧ ψ.comp B.ol = BW.ol ∧
      ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ := by
  let : Algebra P.A Aᵢ[Z] := (wittBaseMap b).toAlgebra
  let : Algebra P.A Aᵢ[W] := (wittBaseMap (f.arrow ≫ b.arrow)).toAlgebra
  let : Algebra P.A J.W.P := J.W.base.toAlgebra
  obtain ⟨eZ, hZ, hZC⟩ := relativeWitt_tensorEquiv B (hA := rfl) (hB := rfl)
  obtain ⟨eW, hW, hWC⟩ := relativeWitt_tensorEquiv BW (hA := rfl) (hB := rfl)
  let ω : Aᵢ[Z] →+* Aᵢ[W] := WittVector.map (PreTilt.map p f.plus)
  have hS : ω.comp (algebraMap P.A Aᵢ[Z]) = (algebraMap P.A Aᵢ[W]).comp (RingHom.id P.A) :=
    (wittBaseMap_comp (b := b) f).trans (RingHom.comp_id _).symm
  let ψ₀ := Algebra.TensorProduct.mapRingHom (RingHom.id P.A) ω (RingHom.id J.W.P) hS
    (show (RingHom.id J.W.P).comp (algebraMap P.A J.W.P) =
      (algebraMap P.A J.W.P).comp (RingHom.id P.A) from (RingHom.id_comp _).trans (RingHom.comp_id _).symm)
  let ψ := eW.toRingHom.comp (ψ₀.comp eZ.symm.toRingHom)
  have he (x : Aᵢ[Z]) : ψ (B.base x) = BW.base (ω x) := by
    rw [← RingHom.congr_fun hZ x, RingHom.comp_apply]
    change eW (ψ₀ (eZ.symm (eZ (x ⊗ₜ[P.A] (1 : J.W.P))))) = _
    rw [eZ.symm_apply_apply, Algebra.TensorProduct.mapRingHom_tmul, RingHom.id_apply]
    exact RingHom.congr_fun hW (ω x)
  have hc (x : J.W.P) : ψ (B.fromC x) = BW.fromC x := by
    rw [← RingHom.congr_fun hZC x, RingHom.comp_apply]
    change eW (ψ₀ (eZ.symm (eZ ((1 : Aᵢ[Z]) ⊗ₜ[P.A] x)))) = _
    rw [eZ.symm_apply_apply, Algebra.TensorProduct.mapRingHom_tmul, map_one, RingHom.id_apply]
    exact RingHom.congr_fun hWC x
  refine ⟨ψ, RingHom.ext he, RingHom.ext hc, ?_, ?_⟩
  · have hc' : ψ.comp B.fromC = BW.fromC := RingHom.ext hc
    rw [← B.extend, ← RingHom.comp_assoc, hc', BW.extend]
  · apply RingHom.ext
    intro x
    change ψ (B.φ x) = BW.φ (ψ x)
    obtain ⟨y, rfl⟩ := eZ.surjective x
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
    | tmul a c =>
      have ht : eZ (a ⊗ₜ[P.A] c) = B.base a * B.fromC c := by
        rw [show a ⊗ₜ[P.A] c = Algebra.TensorProduct.includeLeftRingHom a *
          (Algebra.TensorProduct.includeRight : J.W.P →ₐ[P.A] Aᵢ[Z] ⊗[P.A] J.W.P) c from by
            rw [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
        rw [map_mul]
        exact congrArg₂ (· * ·) (RingHom.congr_fun hZ a) (RingHom.congr_fun hZC c)
      have hfrob : B.φ (B.fromC c) = B.fromC (J.W.φ c) := (RingHom.congr_fun B.extend_φ c).symm
      have hfrob' : BW.φ (BW.fromC c) = BW.fromC (J.W.φ c) := (RingHom.congr_fun BW.extend_φ c).symm
      simp only [ht, map_mul, B.phi_base, hfrob, he, hc, BW.phi_base, hfrob']
      exact congrArg (fun a => BW.base a * BW.fromC (J.W.φ c)) (wittMap_pow f fᵥ a)


private theorem weakIdeal_change (B : RelativeWitt L b) (f : LegMap W Z)
    (BW : RelativeWitt L (f.arrow ≫ b.arrow)) (ψ : B.PZ →+* BW.PZ)
    (hB : ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)))
    (hol : ψ.comp B.ol = BW.ol) :
    B.weakIdeal.map ψ ≤ BW.weakIdeal := by
  rw [Ideal.map_le_iff_le_comap, RelativeWitt.weakIdeal, Ideal.span_le]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · change ψ (B.ol π₀) ∈ BW.weakIdeal
    rw [← RingHom.comp_apply, hol]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · have h := Set.mem_singleton_iff.mp hx
    subst x
    change ψ (B.base (WittVector.teichmuller p (Z.ξ.coeff 0))) ∈ BW.weakIdeal
    have hz : WittVector.map (PreTilt.map p f.plus) Z.ξ ∈ RingHom.ker (WittVector.fontaineTheta W.O p) := by
      rw [RingHom.mem_ker, WittVector.theta_natural]
      have hz : Z.ξ ∈ RingHom.ker (WittVector.fontaineTheta Z.O p) := Z.kernel.symm ▸ Ideal.mem_span_singleton_self _
      rw [RingHom.mem_ker.mp hz, map_zero]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (W.kernel ▸ hz)
    have hc : PreTilt.map p f.plus (Z.ξ.coeff 0) = W.ξ.coeff 0 * a.coeff 0 := by
      rw [← WittVector.map_coeff, ha, WittVector.mul_coeff_zero]
    rw [← RingHom.comp_apply, hB, RingHom.comp_apply, WittVector.map_teichmuller, hc, map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private theorem substitution_change (B : RelativeWitt L b) (f : LegMap W Z)
    (BW : RelativeWitt L (f.arrow ≫ b.arrow)) (ψ : B.PZ →+* BW.PZ)
    (hB : ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)))
    (hC : ψ.comp B.fromC = BW.fromC) (hol : ψ.comp B.ol = BW.ol)
    (hφ : ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ)
    (u : FamilySubstitution B R) :
    ∃ uW : FamilySubstitution BW R, uW.u = ψ.comp u.u := by
  refine ⟨{ u := ψ.comp u.u
            continuous := ?_
            restriction := ?_
            equivariant := ?_ }, rfl⟩
  · intro m
    obtain ⟨k, hk⟩ := u.continuous m
    have hpow : (B.weakIdeal ^ m).map ψ ≤ BW.weakIdeal ^ m := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (weakIdeal_change B f BW ψ hB hol) m
    refine ⟨k, fun x hx => ?_⟩
    exact hpow (Ideal.mem_map_of_mem ψ (hk hx))
  · rw [RingHom.comp_assoc, u.restriction, ← RingHom.comp_assoc, hC]
  · rw [RingHom.comp_assoc, u.equivariant, ← RingHom.comp_assoc, hφ, RingHom.comp_assoc]

/-- Paper: Complete Proposition IV.2.8.3.1, pp. 437–438. The relative
Witt coefficients, substitution and cyclic comparison exist after any
map of tests, with compatible coefficient and Frobenius maps. -/
theorem familyTestChange_exists (f : LegMap W Z) (u : FamilySubstitution B R) :
    ∃ (BW : RelativeWitt L (f.arrow ≫ b.arrow))
      (ψ : B.PZ →+* BW.PZ) (uW : FamilySubstitution BW R) (_MW : FamilyCyclic uW a),
      ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)) ∧
      ψ.comp B.fromC = BW.fromC ∧ ψ.comp B.ol = BW.ol ∧
      ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ ∧
      uW.u = ψ.comp u.u := by
  obtain ⟨BW⟩ := relativeWitt_exists L (f.arrow ≫ b.arrow)
  obtain ⟨ψ, hB, hC, hol, hφ⟩ := relativeWitt_change_maps B f BW
  obtain ⟨uW, hu⟩ := substitution_change B f BW ψ hB hC hol hφ u
  obtain ⟨MW⟩ := familyCyclic_exists uW a
  exact ⟨BW, ψ, uW, MW, hB, hC, hol, hφ, hu⟩

end TestChange

section TestModuleTransfer

variable {f : LegMap W Z}
variable {BW : RelativeWitt L (f.arrow ≫ b.arrow)} {uW : FamilySubstitution BW R}
variable {ψ : B.PZ →+* BW.PZ}
local notation "ω" => (WittVector.map (PreTilt.map p f.plus) : Aᵢ[Z] →+* Aᵢ[W])

private theorem inverseTwist_map (n : ℕ) (x : Aᵢ[Z]) :
    ω (((φᵢ[Z]).symm ^ n) x) = ((φᵢ[W]).symm ^ n) (ω x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (WittVector.map_frobeniusEquiv_symm _ _).trans (congrArg (φᵢ[W]).symm ih)

private def familyTestMap (hu : uW.u = ψ.comp u.u) : N[u,X] →ₛₗ[ψ] N[uW,X] :=
  PullbackModule.liftSemi (u.u.comp (localFamilyDiscMap F H w R)) ψ
    ((PullbackModule.congr (show uW.u.comp (localFamilyDiscMap F H w R) =
      ψ.comp (u.u.comp (localFamilyDiscMap F H w R)) by rw [hu, RingHom.comp_assoc]) X.carrier).symm.toLinearMap.comp
        (PullbackModule.toBase (ψ.comp (u.u.comp (localFamilyDiscMap F H w R))) X.carrier))

private theorem familyTestMap_tmul (hu : uW.u = ψ.comp u.u) (s : B.PZ) (m : X.carrier) :
    familyTestMap hu (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m) =
      PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m := by
  simp only [familyTestMap, PullbackModule.liftSemi_tmul, LinearMap.comp_apply, PullbackModule.toBase_apply,
    LinearEquiv.coe_toLinearMap, PullbackModule.congr_symm, PullbackModule.congr_tmul, PullbackModule.smul_tmul, mul_one]

private def familyTestSumMap (hu : uW.u = ψ.comp u.u)
    (hB : ψ.comp B.base = BW.base.comp ω) (M : FamilyCyclic u a) (MW : FamilyCyclic uW a) :
    letI := M.action; letI := MW.action
    ΣN[u,X] →ₛₗ[ω] ΣN[uW,X] := by
  let := M.action
  let := MW.action
  refine { toFun := fun x i => familyTestMap hu (x i)
           map_add' := fun x y => funext fun i => map_add (familyTestMap hu) (x i) (y i)
           map_smul' := ?_ }
  intro s x
  funext i
  change familyTestMap hu ((s • x) i) = (ω s • (fun j => familyTestMap hu (x j))) i
  rw [M.scalar, MW.scalar, LinearMap.map_smulₛₗ, ← RingHom.comp_apply, hB, RingHom.comp_apply,
    inverseTwist_map]

private theorem familyTestSumMap_single (hu : uW.u = ψ.comp u.u)
    (hB : ψ.comp B.base = BW.base.comp ω) (M : FamilyCyclic u a) (MW : FamilyCyclic uW a) :
    letI := M.action; letI := MW.action
    ∀ (i : Fin fᵥ) (x : N[u,X]), familyTestSumMap hu hB M MW (Pi.single i x) =
      Pi.single i (familyTestMap hu x) := by
  intro i x
  funext j
  change familyTestMap (X := X) hu ((Pi.single i x : ΣN[u,X]) j) =
    (Pi.single i (familyTestMap (X := X) hu x) : ΣN[uW,X]) j
  by_cases hij : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]

private theorem familyTestEquiv_exists (hu : uW.u = ψ.comp u.u)
    (hB : ψ.comp B.base = BW.base.comp ω) (hol : ψ.comp B.ol = BW.ol)
    (M : FamilyCyclic u a) (MW : FamilyCyclic uW a) :
    letI := M.action; letI := MW.action
    ∃ e : PullbackModule ω (ΣN[u,X]) ≃ₗ[Aᵢ[W]] ΣN[uW,X],
      ∀ x, e (PullbackModule.tmul ω 1 x) = familyTestSumMap hu hB M MW x := by
  let := M.action
  let := MW.action
  let T := familyTestSumMap hu hB M MW
  let E := PullbackModule.liftSemi ω (RingHom.id Aᵢ[W])
    ((show ω = (RingHom.id Aᵢ[W]).comp ω from (RingHom.id_comp _).symm) ▸ T)
  have hE (a' : Aᵢ[W]) (x : ΣN[u,X]) : E (PullbackModule.tmul ω a' x) = a' • T x := by
    rw [PullbackModule.liftSemi_tmul, RingHom.id_apply]
  let := L.zpOL
  let := BW.zp
  have hsingle (i : Fin fᵥ) (s : BW.PZ) (m : X.carrier) :
      (Pi.single i (PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) s m) : ΣN[uW,X]) ∈
        LinearMap.range E := by
    obtain ⟨z, hz⟩ := BW.split.surjective (fun _ => s)
    have he : BW.split z i = s := congrFun hz i
    rw [← he]
    clear he hz
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, Pi.add_apply]
      have ht : PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (BW.split x i + BW.split y i) m =
        PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (BW.split x i) m +
        PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (BW.split y i) m := by
        let aW := uW.u.comp (localFamilyDiscMap F H w R)
        let e := ScalarTarget.ringEquiv aW
        change e.symm (BW.split x i + BW.split y i) ⊗ₜ[GlobalDisc F H R] m =
          e.symm (BW.split x i) ⊗ₜ[GlobalDisc F H R] m +
          e.symm (BW.split y i) ⊗ₜ[GlobalDisc F H R] m
        rw [map_add, TensorProduct.add_tmul]
      rw [ht, Pi.single_add]
      exact (LinearMap.range E).add_mem hx hy
    | tmul t o =>
      rw [BW.factors]
      refine ⟨PullbackModule.tmul ω t (Pi.single i (PullbackModule.tmul
        (u.u.comp (localFamilyDiscMap F H w R)) (B.ol o) m)), ?_⟩
      rw [hE, familyTestSumMap_single, familyTestMap_tmul]
      have ho := RingHom.congr_fun hol o
      rw [RingHom.comp_apply] at ho
      rw [ho]
      funext j
      rw [MW.scalar]
      by_cases hij : j = i
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same, PullbackModule.smul_tmul]
      · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, smul_zero]
  have hnsingle (i : Fin fᵥ) (x : N[uW,X]) : (Pi.single i x : ΣN[uW,X]) ∈ LinearMap.range E := by
    induction x using PullbackModule.inductionOn with
    | tmul s m => exact hsingle i s m
    | add x y hx hy => rw [Pi.single_add]; exact (LinearMap.range E).add_mem hx hy
  have hsur : Function.Surjective E := by
    intro x
    have hx : x ∈ LinearMap.range E := by
      rw [← Finset.univ_sum_single x]
      exact Submodule.sum_mem _ fun i _ => hnsingle i (x i)
    exact hx
  let : Module.Finite Aᵢ[Z] (ΣN[u,X]) := M.finite
  let : Module.Projective Aᵢ[Z] (ΣN[u,X]) := M.projective
  let : Module.Finite Aᵢ[W] (ΣN[uW,X]) := MW.finite
  let : Module.Projective Aᵢ[W] (ΣN[uW,X]) := MW.projective
  let V := (Vect.pullback ω (r * (deg))).obj ⟨ΣN[u,X], M.rank⟩
  let : Module.Finite Aᵢ[W] (PullbackModule ω (ΣN[u,X])) := V.finite
  let : Module.Projective Aᵢ[W] (PullbackModule ω (ΣN[u,X])) := V.projective
  have hb := Module.bijective_of_surjective_of_rankAtStalk_eq hsur (fun q _ =>
    (V.rank_eq ⟨q, inferInstance⟩).trans (MW.rank ⟨q, inferInstance⟩).symm)
  exact ⟨LinearEquiv.ofBijective E hb, fun x => (hE 1 x).trans (one_smul _ _)⟩

private theorem legMap_dvd (f : LegMap W Z) :
    (WittVector.map (PreTilt.map p f.plus)) Z.ξ ∣ W.ξ := by
  have h := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at h
  exact Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_span_singleton_self W.ξ)

local notation "ℓZ" => algebraMap B.PZ (Localization.Away (B.base Z.ξ))
local notation "ℓW" => algebraMap BW.PZ (Localization.Away (BW.base W.ξ))

private theorem legMap_unit (f : LegMap W Z) :
    IsUnit (ι[W] ((WittVector.map (PreTilt.map p f.plus)) Z.ξ)) :=
  isUnit_of_dvd_unit (map_dvd ι[W] (legMap_dvd f)) (IsLocalization.Away.algebraMap_isUnit W.ξ)

private theorem relativeLegMap_unit (hB : ψ.comp B.base = BW.base.comp ω) :
    IsUnit (ℓW (ψ (B.base Z.ξ))) := by
  have h := RingHom.congr_fun hB Z.ξ
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  rw [h]
  exact isUnit_of_dvd_unit (map_dvd ((ℓW).comp BW.base) (legMap_dvd f))
    (IsLocalization.Away.algebraMap_isUnit (BW.base W.ξ))

private def baseLocalizationMap (f : LegMap W Z) : Localization.Away Z.ξ →+* Localization.Away W.ξ :=
  IsLocalization.Away.lift (g := (ι[W]).comp (WittVector.map (PreTilt.map p f.plus))) Z.ξ (legMap_unit f)

private def relativeLocalizationMap (hB : ψ.comp B.base = BW.base.comp ω) :
    Localization.Away (B.base Z.ξ) →+* Localization.Away (BW.base W.ξ) :=
  IsLocalization.Away.lift (g := (ℓW).comp ψ) (B.base Z.ξ) (relativeLegMap_unit hB)

private theorem relativeLoc_comm (hB : ψ.comp B.base = BW.base.comp ω) :
    (ℓW).comp ψ = (relativeLocalizationMap hB).comp ℓZ :=
  (IsLocalization.Away.lift_comp (g := (ℓW).comp ψ) _ (relativeLegMap_unit hB)).symm

private theorem baseLoc_comm :
    ι[W].comp ω = (baseLocalizationMap f).comp ι[Z] :=
  (IsLocalization.Away.lift_comp (g := (ι[W]).comp ω) Z.ξ (legMap_unit f)).symm

private theorem extend_testChange (hu : uW.u = ψ.comp u.u) (hB : ψ.comp B.base = BW.base.comp ω)
    (M : FamilyCyclic u a) (MW : FamilyCyclic uW a) :
    MW.extend = (relativeLocalizationMap hB).comp M.extend := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (t₀[R]))
  rw [MW.square, RingHom.comp_assoc, M.square, hu, ← RingHom.comp_assoc, relativeLoc_comm hB, RingHom.comp_assoc]

private theorem target_testChange (hu : uW.u = ψ.comp u.u) (hB : ψ.comp B.base = BW.base.comp ω)
    (M : FamilyCyclic u a) (MW : FamilyCyclic uW a)
    (x : PullbackModule l[R,0] X.carrier) :
    scalarTransfer (relativeLoc_comm hB) (familyTestMap hu) (M.target x) = MW.target x := by
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul s m =>
    rw [← mul_one s, ← PullbackModule.smul_tmul, M.target.map_smulₛₗ, MW.target.map_smulₛₗ,
      LinearMap.map_smulₛₗ, M.target_tmul, MW.target_tmul, scalarTransfer_tmul, familyTestMap_tmul,
      map_one, map_one, extend_testChange hu hB M MW, RingHom.comp_apply]

private theorem singleZero_smul (MW : FamilyCyclic uW a) (s : Aᵢ[W]) (x : N[uW,X]) :
    letI := MW.action
    s • (Pi.single (⟨0, L.positive⟩ : Fin fᵥ) x : ΣN[uW,X]) =
      Pi.single (⟨0, L.positive⟩ : Fin fᵥ) (BW.base s • x) := by
  let := MW.action
  funext i
  rw [MW.scalar]
  by_cases hi : i = ⟨0, L.positive⟩
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same, Fin.val_mk, pow_zero]
    rfl
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero]

private theorem testWrap_change (hu : uW.u = ψ.comp u.u) (hB : ψ.comp B.base = BW.base.comp ω)
    (hφ : ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ)
    (M : FamilyCyclic u a) (MW : FamilyCyclic uW a)
    (i : Fin fᵥ) (hi : i.val + 1 = fᵥ) (s : B.PZ) (m : X.carrier) :
    letI := M.action; letI := MW.action
    scalarTransfer (baseLoc_comm (f := f)) (familyTestSumMap hu hB M MW)
      (M.linear (PullbackModule.tmul φι[Z] 1 (Pi.single i
        (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)))) =
      MW.linear (PullbackModule.tmul φι[W] 1 (Pi.single i
        (PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m))) := by
  let := M.action
  let := MW.action
  obtain ⟨k, y, h0, hy0⟩ := M.last i hi s m
  obtain ⟨l, yW, h1, hy1⟩ := MW.last i hi (ψ s) m
  let z := B.base Z.ξ
  let zW := BW.base W.ξ
  let t := MW.target (a.adicComp (PullbackModule.tmul l[R,1] 1 m))
  let T := familyTestMap (X := X) hu
  let Tloc := scalarTransfer (relativeLoc_comm hB) T
  have hψ (x : B.PZ) : relativeLocalizationMap hB (ℓZ x) = ℓW (ψ x) :=
    (RingHom.congr_fun (relativeLoc_comm hB) x).symm
  have hφ' : ψ (B.φ s) = BW.φ (ψ s) := RingHom.congr_fun hφ s
  have h0' := congrArg Tloc h0
  change Tloc ((ℓZ z ^ k * ℓZ (B.φ s)) • M.target
    (a.adicComp (PullbackModule.tmul l[R,1] 1 m))) = _ at h0'
  rw [LinearMap.map_smulₛₗ, map_mul, map_pow, hψ, hψ, hφ'] at h0'
  change (ℓW (ψ z) ^ k * ℓW (BW.φ (ψ s))) •
    Tloc (M.target (a.adicComp (PullbackModule.tmul l[R,1] 1 m))) =
      Tloc (PullbackModule.tmul ℓZ 1 y) at h0'
  rw [show Tloc (M.target (a.adicComp (PullbackModule.tmul l[R,1] 1 m))) = t from
    target_testChange hu hB M MW _, show Tloc (PullbackModule.tmul ℓZ 1 y) =
      PullbackModule.tmul ℓW 1 (T y) from by rw [scalarTransfer_tmul, map_one]] at h0'
  let V := (Vect.pullback (uW.u.comp (localFamilyDiscMap F H w R)) r).obj ⟨X.carrier, X.rank_eq⟩
  let : Module.Finite BW.PZ (N[uW,X]) := V.finite
  let : Module.Projective BW.PZ (N[uW,X]) := V.projective
  have hclear : zW ^ l • T y = (ψ z) ^ k • yW := by
    apply integralLocalization_injective (M := N[uW,X]) (relativeLeg_regular BW)
    rw [(PullbackModule.toBase ℓW _).map_smulₛₗ, (PullbackModule.toBase ℓW _).map_smulₛₗ,
      map_pow, map_pow, PullbackModule.toBase_apply, PullbackModule.toBase_apply,
      ← h0', ← h1, smul_smul, smul_smul]
    congr 1
    dsimp only [zW]
    rw [← mul_assoc, ← mul_assoc, mul_comm (ℓW (BW.base W.ξ) ^ l) (ℓW (ψ z) ^ k)]
  let E := scalarTransfer (baseLoc_comm (f := f)) (familyTestSumMap hu hB M MW)
  have hω (x : Aᵢ[Z]) : baseLocalizationMap f (ι[Z] x) = ι[W] (ω x) :=
    (RingHom.congr_fun (baseLoc_comm (f := f)) x).symm
  have hy0' := congrArg E hy0
  rw [LinearMap.map_smulₛₗ, map_pow, hω, scalarTransfer_tmul, map_one, familyTestSumMap_single] at hy0'
  have hη : BW.base (ω Z.ξ) = ψ z := (RingHom.congr_fun hB Z.ξ).symm
  have hs (x : Aᵢ[W]) (k : ℕ) (y : N[uW,X]) :
      ι[W] x ^ k • PullbackModule.tmul ι[W] 1 (Pi.single (⟨0, L.positive⟩ : Fin fᵥ) y : ΣN[uW,X]) =
        PullbackModule.tmul ι[W] 1 (Pi.single (⟨0, L.positive⟩ : Fin fᵥ) (BW.base x ^ k • y) : ΣN[uW,X]) := by
    rw [← map_pow BW.base, ← singleZero_smul MW, PullbackModule.tmul_smul,
      one_mul, map_pow, PullbackModule.smul_tmul, mul_one]
  apply (((legMap_unit f).pow k).mul ((IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away W.ξ) W.ξ).pow l)).smul_left_cancel.mp
  change (ι[W] (ω Z.ξ) ^ k * ι[W] W.ξ ^ l) • E (M.linear _) =
    (ι[W] (ω Z.ξ) ^ k * ι[W] W.ξ ^ l) • MW.linear _
  rw [mul_comm (ι[W] (ω Z.ξ) ^ k) (ι[W] W.ξ ^ l), mul_smul, hy0',
    mul_smul, smul_comm (ι[W] W.ξ ^ l) (ι[W] (ω Z.ξ) ^ k), hy1, hs, hs, hη, hclear]

private theorem testLinear_change (hu : uW.u = ψ.comp u.u) (hB : ψ.comp B.base = BW.base.comp ω)
    (hφ : ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ)
    (M : FamilyCyclic u a) (MW : FamilyCyclic uW a) :
    letI := M.action; letI := MW.action
    ∀ x : ΣN[u,X], scalarTransfer (baseLoc_comm (f := f)) (familyTestSumMap hu hB M MW)
      (M.linear (PullbackModule.tmul φι[Z] 1 x)) =
      MW.linear (PullbackModule.tmul φι[W] 1 (familyTestSumMap hu hB M MW x)) := by
  let := M.action
  let := MW.action
  let T := familyTestSumMap hu hB M MW
  let E := scalarTransfer (baseLoc_comm (f := f)) T
  let F₁ := E.toAddMonoidHom.comp (M.linear.toLinearMap.toAddMonoidHom.comp
    (PullbackModule.toBase φι[Z] (ΣN[u,X])).toAddMonoidHom)
  let F₂ := MW.linear.toLinearMap.toAddMonoidHom.comp
    ((PullbackModule.toBase φι[W] (ΣN[uW,X])).toAddMonoidHom.comp T.toAddMonoidHom)
  have hs (i : Fin fᵥ) (x : N[u,X]) : F₁ (Pi.single i x) = F₂ (Pi.single i x) := by
    induction x using PullbackModule.inductionOn with
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
    | tmul s m =>
      simp only [F₁, F₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
      rw [familyTestSumMap_single, familyTestMap_tmul]
      by_cases hi : i.val + 1 = fᵥ
      · exact testWrap_change hu hB hφ M MW i hi s m
      · have hj : i.val + 1 < fᵥ := by omega
        let j : Fin fᵥ := ⟨i.val + 1, hj⟩
        rw [M.next i j rfl, MW.next i j rfl, scalarTransfer_tmul, map_one,
          familyTestSumMap_single, familyTestMap_tmul]
  intro x
  have h : F₁ x = F₂ x := calc
    F₁ x = F₁ (∑ i, Pi.single i (x i)) := congrArg F₁ (Finset.univ_sum_single x).symm
    _ = F₂ (∑ i, Pi.single i (x i)) := by simp only [map_sum, hs]
    _ = F₂ x := congrArg F₂ (Finset.univ_sum_single x)
  simpa only [F₁, F₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply] using h

end TestModuleTransfer

section Analytic

/-- Paper: Complete IV.2.8.3, p. 437. Analytic comparison data. The two
restrictions compare global meromorphic sections on Y with the far-end
germ and the integral germ at the characteristic-p end, respectively.
Both comparisons commute with Frobenius and restrict to the same Witt sections.
The integral germ embeds Frobenius-equivariantly into the Witt vectors
of the characteristic-p boundary.
Deviation: the analytic rings and restrictions are interface parameters. -/
structure EndComparison (Y : LegCurve p) (Z : LegTest p) where
  far : FrobeniusEnd (p := p) φᵢ[Z] Z.ξ
  integral : Type
  [ring : CommRing integral]
  σ : integral ≃+* integral
  near : Localization.Away Z.ξ →+* integral
  frob (x : Aᵢ[Z]) : σ (near (ι[Z] x)) = near (ι[Z] (φᵢ[Z] x))
  etale : integral →+* WittVector p (Localization.Away (Z.ξ.coeff 0))
  etale_inj : Function.Injective etale
  etale_frob (x : integral) (k : ℕ) : (etale (σ x)).coeff k = (etale x).coeff k ^ p
  boundary (x : Aᵢ[Z]) : etale (near (ι[Z] x)) =
    WittVector.map (algebraMap _ (Localization.Away (Z.ξ.coeff 0))) x
  nonunit : ¬ IsUnit (p : integral)
  north : Type
  south : Type
  [ringN : CommRing north]
  [ringS : CommRing south]
  φN : north ≃+* north
  φS : south ≃+* south
  farMap : far.G →+* north
  nearMap : integral →+* south
  toN : Y.M Z →+* north
  toS : Y.M Z →+* south
  injN : Function.Injective toN
  injS : Function.Injective toS
  far_eq : toN.comp (Y.mer Z) = farMap.comp far.ι
  near_eq : toS.comp (Y.mer Z) = nearMap.comp near
  constants : toN.comp (Y.coeff Z) = farMap.comp far.coeff
  far_frob : φN.toRingHom.comp farMap = farMap.comp far.φ.toRingHom
  near_frob : φS.toRingHom.comp nearMap = nearMap.comp σ.toRingHom
  toN_frob : φN.toRingHom.comp toN = toN.comp (Y.φ Z).toRingHom
  toS_frob : φS.toRingHom.comp toS = toS.comp (Y.φ Z).toRingHom

attribute [instance] EndComparison.ring EndComparison.ringN EndComparison.ringS

/-- Paper: Complete IV.2.8.1 and IV.2.8.3, pp. 435, 437–438. Fix both
ends of the curve for all charts. Pullback on tests respects the integral
and far-end Frobenius modules and their comparisons with meromorphic sections. -/
structure LegEndSystem (Y : LegCurve p) where
  comp (Z : LegTest p) : EndComparison Y Z
  pullInt {W Z : LegTest p} (f : LegMap W Z) : (comp Z).integral →+* (comp W).integral
  pullInt_near {W Z : LegTest p} (f : LegMap W Z) (x : Aᵢ[Z]) :
    pullInt f ((comp Z).near (ι[Z] x)) =
      (comp W).near (ι[W] (WittVector.map (PreTilt.map p f.plus) x))
  pullInt_σ {W Z : LegTest p} (f : LegMap W Z) :
    (pullInt f).comp (comp Z).σ.toRingHom = (comp W).σ.toRingHom.comp (pullInt f)
  pullSouth {W Z : LegTest p} (f : LegMap W Z) : (comp Z).south →+* (comp W).south
  pullSouth_toS {W Z : LegTest p} (f : LegMap W Z) :
    (pullSouth f).comp (comp Z).toS = (comp W).toS.comp (Y.pull f)
  pullSouth_near {W Z : LegTest p} (f : LegMap W Z) :
    (pullSouth f).comp (comp Z).nearMap = (comp W).nearMap.comp (pullInt f)
  pullFar {W Z : LegTest p} (f : LegMap W Z) : (comp Z).far.G →+* (comp W).far.G
  pullFar_ι {W Z : LegTest p} (f : LegMap W Z) (x : Aᵢ[Z]) :
    pullFar f ((comp Z).far.ι (ι[Z] x)) =
      (comp W).far.ι (ι[W] (WittVector.map (PreTilt.map p f.plus) x))
  pullFar_φ {W Z : LegTest p} (f : LegMap W Z) :
    (pullFar f).comp (comp Z).far.φ.toRingHom = (comp W).far.φ.toRingHom.comp (pullFar f)
  pullFar_coeff {W Z : LegTest p} (f : LegMap W Z) :
    (pullFar f).comp (comp Z).far.coeff = (comp W).far.coeff
  pullNorth {W Z : LegTest p} (f : LegMap W Z) : (comp Z).north →+* (comp W).north
  pullNorth_toN {W Z : LegTest p} (f : LegMap W Z) :
    (pullNorth f).comp (comp Z).toN = (comp W).toN.comp (Y.pull f)
  pullNorth_far {W Z : LegTest p} (f : LegMap W Z) :
    (pullNorth f).comp (comp Z).farMap = (comp W).farMap.comp (pullFar f)

section FarTransport

variable {f : LegMap W Z}
variable {BW : RelativeWitt L (f.arrow ≫ b.arrow)} {uW : FamilySubstitution BW R}
variable {ψ : B.PZ →+* BW.PZ}
local notation "ω" => (WittVector.map (PreTilt.map p f.plus) : Aᵢ[Z] →+* Aᵢ[W])

private theorem farLoc_comm (ES : LegEndSystem Y) :
    (ES.comp W).far.ι.comp (baseLocalizationMap f) = (ES.pullFar f).comp (ES.comp Z).far.ι := by
  apply IsLocalization.ringHom_ext (Submonoid.powers Z.ξ)
  apply RingHom.ext
  intro x
  have hx : baseLocalizationMap f (ι[Z] x) = ι[W] (ω x) :=
    (RingHom.congr_fun (baseLoc_comm (f := f)) x).symm
  simp only [RingHom.comp_apply, hx]
  exact (ES.pullFar_ι f x).symm

private theorem farFrame_transport (hu : uW.u = ψ.comp u.u) (hB : ψ.comp B.base = BW.base.comp ω)
    (hol : ψ.comp B.ol = BW.ol) (hφ : ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ)
    (ES : LegEndSystem Y) (M : FamilyCyclic u a) (MW : FamilyCyclic uW a)
    {D : ShtukaDatum p (r * (deg))}
    (ρ : letI := M.action; EndFrame (ES.comp Z).far D M.linear) :
    ∃ ρW : letI := MW.action; EndFrame (ES.comp W).far D MW.linear,
      letI := M.action; letI := MW.action
      ∀ (i : Fin fᵥ) (s : B.PZ) (m : X.carrier) (j : Fin (r * (deg))),
         ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 (PullbackModule.tmul ι[W] 1
           (Pi.single i (PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m)))) j =
         ES.pullFar f (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 (PullbackModule.tmul ι[Z] 1
           (Pi.single i (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)))) j) := by
  let := M.action
  let := MW.action
  let T := familyTestSumMap hu hB M MW
  obtain ⟨e, he⟩ := familyTestEquiv_exists hu hB hol M MW
  obtain ⟨ρW, hρ⟩ := transportEndFrame (baseLoc_comm (f := f)) (farLoc_comm (f := f) ES)
    (ES.pullFar_φ f) (ES.pullFar_coeff f) T e he (testLinear_change hu hB hφ M MW) ρ
  refine ⟨ρW, ?_⟩
  intro i s m j
  have h : T (Pi.single i (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)) =
      Pi.single i (PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m) := by
    rw [familyTestSumMap_single, familyTestMap_tmul]
  rw [← h]
  exact hρ _ j


/-- Paper: Complete Proposition IV.2.8.3.1, pp. 437–438. The cyclic comparison
and its given far-end frame pull back under any map of tests. The transported
frame coordinates agree on the generators of every cyclic summand. -/
theorem familyFarFrame_change_exists (ES : LegEndSystem Y) (f : LegMap W Z)
    {D : ShtukaDatum p (r * (deg))} (M : FamilyCyclic u a)
    (ρ : letI := M.action; EndFrame (ES.comp Z).far D M.linear) :
    ∃ (BW : RelativeWitt L (f.arrow ≫ b.arrow))
      (ψ : B.PZ →+* BW.PZ) (uW : FamilySubstitution BW R) (MW : FamilyCyclic uW a)
      (ρW : letI := MW.action; EndFrame (ES.comp W).far D MW.linear),
      ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)) ∧
      ψ.comp B.ol = BW.ol ∧
      ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ ∧
      uW.u = ψ.comp u.u ∧
      (letI := M.action; letI := MW.action
       ∀ (i : Fin fᵥ) (s : B.PZ) (m : X.carrier) (j : Fin (r * (deg))),
         ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 (PullbackModule.tmul ι[W] 1
           (Pi.single i (PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m)))) j =
         ES.pullFar f (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 (PullbackModule.tmul ι[Z] 1
           (Pi.single i (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m)))) j)) := by
  obtain ⟨BW, ψ, uW, MW, hB, _, hol, hφ, hu⟩ := familyTestChange_exists (a := a) f u
  obtain ⟨ρW, hρ⟩ := farFrame_transport hu hB hol hφ ES M MW ρ
  exact ⟨BW, ψ, uW, MW, ρW, hB, hol, hφ, hu, hρ⟩

end FarTransport

/-- Paper: Complete IV.2.8.3, p. 437. Both trivializations continued to
the meromorphic locus. At the integral end the frame is horizontal for
ordinary Frobenius. At the other end the chosen identification is with
bφ_p. Their transition is β, on which we impose the bound. -/
structure FramedFamilyCyclic (M : FamilyCyclic u a) (Y : LegCurve p)
    (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg))) where
  ρ : letI := M.action
      EndFrame (ES.comp Z).far D M.linear
  T : letI := M.action
      PullbackModule (ES.comp Z).near (PullbackModule ι[Z] (ΣN[u,X])) ≃ₗ[(ES.comp Z).integral]
        (Fin (r * (deg)) → (ES.comp Z).integral)
  horizontal : letI := M.action
               ∀ x : ΣN[u,X],
                 T (PullbackModule.tmul (ES.comp Z).near 1
                   (M.linear (PullbackModule.tmul φι[Z] 1 x))) =
                   fun i => (ES.comp Z).σ (T (PullbackModule.tmul (ES.comp Z).near 1
                     (PullbackModule.tmul ι[Z] 1 x)) i)
  source : letI := M.action
           PullbackModule (Y.mer Z) (PullbackModule ι[Z] (ΣN[u,X])) ≃ₗ[Y.M Z]
             (Fin (r * (deg)) → Y.M Z)
  chart : LocalShtukaChart Y D Z
  south : letI := M.action
          ∀ (x : ΣN[u,X]) i, let y := PullbackModule.tmul ι[Z] 1 x
            (ES.comp Z).toS (source (PullbackModule.tmul (Y.mer Z) 1 y) i) =
              (ES.comp Z).nearMap (T (PullbackModule.tmul (ES.comp Z).near 1 y) i)
  north : letI := M.action
          ∀ (x : ΣN[u,X]) i, let y := PullbackModule.tmul ι[Z] 1 x
            (ES.comp Z).toN ((GeneralLinearGroup.toLin chart.β).toLinearEquiv
              (source (PullbackModule.tmul (Y.mer Z) 1 y)) i) =
              (ES.comp Z).farMap (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 y) i)

/-- Paper: Complete Proposition IV.2.8.3.1, pp. 437–438. Over any affinoid test Z,
a cyclic family with a far-end framing ρ admits v-locally a horizontal integral
trivialization T, a meromorphic trivialization source, and a descent matrix β
matching ρ (Scholze–Weinstein, Definition 23.1.1 and Proposition 23.3.1).
Imposing BoundedModification on geometric fibres then yields FramedFamilyCyclic. -/
theorem family_framing_vLocal_exists
    (ES : LegEndSystem Y)
    {B : RelativeWitt L b} {X : Shtuka.{0,0,0,0} G R r}
    {a : AdicExtensionAt X v w U.hw} {u : FamilySubstitution B R}
    {D : ShtukaDatum p (r * (deg))}
    (M : FamilyCyclic u a)
    (ρ : letI := M.action; EndFrame (ES.comp Z).far D M.linear) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧
      ∀ ⦃W : LegTest p⦄ (f : LegMap W Z), V f.arrow →
        ∃ (BW : RelativeWitt L (f.arrow ≫ b.arrow))
          (ψ : B.PZ →+* BW.PZ)
          (uW : FamilySubstitution BW R)
          (MW : FamilyCyclic uW a)
          (ρW : letI := MW.action; EndFrame (ES.comp W).far D MW.linear)
          (T : letI := MW.action
               PullbackModule (ES.comp W).near (PullbackModule ι[W] (ΣN[uW,X])) ≃ₗ[(ES.comp W).integral]
                 (Fin (r * (deg)) → (ES.comp W).integral))
          (source : letI := MW.action
                    PullbackModule (Y.mer W) (PullbackModule ι[W] (ΣN[uW,X])) ≃ₗ[Y.M W]
                      (Fin (r * (deg)) → Y.M W))
          (β : GL (Fin (r * (deg))) (Y.M W)),
          ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)) ∧
          ψ.comp B.ol = BW.ol ∧
          ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ ∧
          uW.u = ψ.comp u.u ∧
          map (Y.coeff W) D.b * map (Y.φ W).toRingHom β = β ∧
          (letI := MW.action
           ∀ x : ΣN[uW,X],
             T (PullbackModule.tmul (ES.comp W).near 1 (MW.linear (PullbackModule.tmul φι[W] 1 x))) =
               fun i => (ES.comp W).σ (T (PullbackModule.tmul (ES.comp W).near 1 (PullbackModule.tmul ι[W] 1 x)) i)) ∧
          (letI := MW.action
           ∀ (x : ΣN[uW,X]) i, let y := PullbackModule.tmul ι[W] 1 x
             (ES.comp W).toS (source (PullbackModule.tmul (Y.mer W) 1 y) i) =
               (ES.comp W).nearMap (T (PullbackModule.tmul (ES.comp W).near 1 y) i)) ∧
          (letI := MW.action
           ∀ (x : ΣN[uW,X]) i, let y := PullbackModule.tmul ι[W] 1 x
             (ES.comp W).toN ((GeneralLinearGroup.toLin β).toLinearEquiv
               (source (PullbackModule.tmul (Y.mer W) 1 y)) i) =
               (ES.comp W).farMap (ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 y) i)) ∧
          (letI := M.action; letI := MW.action
           ∀ (i : Fin fᵥ) (s : B.PZ) (m : X.carrier) (j : Fin (r * (deg))),
             let x := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m
             let xW := PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m
             ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 (PullbackModule.tmul ι[W] 1 (Pi.single i xW))) j =
               ES.pullFar f (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 (PullbackModule.tmul ι[Z] 1 (Pi.single i x))) j)) := by
  sorry

end Analytic


section Moduli

variable {D' : ShtukaDatum p (r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}
variable {ES : LegEndSystem Y}

/-- Paper: Complete IV.2.8.3, p. 437. A chart of Tᵃᵈ_{w,b,μ}(R₀).
The adic extension is only at w. The tail framing, taken as a germ, and
the bound belong to the data. The integral basis will be forgotten. -/
structure AdicFrame (C : PeriodPoint P) (L : CyclicFactors J) (Y : LegCurve p)
    (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg)))
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] (Z : LegTest p) where
  b : LegMap Z C.test
  B : RelativeWitt L b
  X : Shtuka.{0,0,0,0} G R r
  a : AdicExtensionAt X v w U.hw
  u : FamilySubstitution B R
  M : FamilyCyclic u a
  framed : FramedFamilyCyclic M Y ES D

/-- Paper: Complete IV.2.8.3, p. 438. The meromorphic coordinates of
the generators in the transported summands, in the source frame. -/
@[expose] def AdicFrame.column (z : AdicFrame C L Y ES D' R Z)
    (i : Fin fᵥ) (s : z.B.PZ) (m : z.X.carrier) : Fin (r * (deg)) → Y.M Z :=
  letI := z.M.action
  let x := PullbackModule.tmul (z.u.u.comp (localFamilyDiscMap F H w R)) s m
  z.framed.source (PullbackModule.tmul (Y.mer Z) 1
    (PullbackModule.tmul ι[Z] 1 (Pi.single i x)))

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. A comparison under
change of parameters and test. Extend the actual adic comparison, intertwine
the substitutions, and transport both frames on generators, allowing an
integral change of basis on the source. -/
structure AdicTransport (ES : LegEndSystem Y) (t : R →ₐ[𝓞 F] S) (f : LegMap W Z)
    (y : AdicFrame C L Y ES D' S W) (z : AdicFrame C L Y ES D' R Z) where
  over : y.b.arrow = f.arrow ≫ z.b.arrow
  ψ : z.B.PZ →+* y.B.PZ
  base : ψ.comp z.B.base = y.B.base.comp (WittVector.map (PreTilt.map p f.plus))
  coeff : ψ.comp z.B.ol = y.B.ol
  frob : ψ.comp z.B.φ.toRingHom = y.B.φ.toRingHom.comp ψ
  evaluate : ψ.comp z.u.u = y.u.u.comp (LocalDisc.baseChange F H w t)
  e : ShtukaEquiv ((Shtuka.pullback G t r).obj z.X) y.X
  adic : (AdicShtuka.pullbackComp G t U.hw z.a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] e.toLinearEquiv) =
    (PullbackModule.mapEquiv l[S,1] e.toLinearEquiv).trans y.a.adicComp
  k : GL (Fin (r * (deg))) (Y.M W)
  integral (V : LegTest p) (h : V.Geometric) (j : LegMap V W) :
    ∃ m : GL (Fin (r * (deg))) ℤ_[p],
      map ((Y.expand V).comp (Y.pull j)) k = map ((algebraMap V.R V.K).comp V.zp) m
  frames (i : Fin fᵥ) (s : z.B.PZ) (x : z.X.carrier) :
    let x' := e.toLinearEquiv (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 x)
    y.column i (ψ s) x' = (GeneralLinearGroup.toLin k).toLinearEquiv (Y.pull f ∘ z.column i s x) ∧
    (GeneralLinearGroup.toLin y.framed.chart.β).toLinearEquiv (y.column i (ψ s) x') =
      Y.pull f ∘ (GeneralLinearGroup.toLin z.framed.chart.β).toLinearEquiv (z.column i s x)

/-- Paper: Complete IV.2.8.3, p. 437. The framed functor on tests over C,
with v-descent and the parameter ring held fixed. -/
@[expose] def adicLegFunctor (C : PeriodPoint P) (L : CyclicFactors J)
    (Y : LegCurve p) (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg)))
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] : LegCharts C.test where
  obj := AdicFrame C L Y ES D R
  base z := z.b.arrow
  relates f y z := Nonempty (AdicTransport ES (AlgHom.id (𝓞 F) R) f y z)
  over h := h.some.over

variable {K' : TateLevel p (r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}

section FrameComparison

private def pullVector {A B I : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (I → A) →ₛₗ[f] (I → B) where
  toFun x := f ∘ x
  map_add' x y := funext fun i => f.map_add (x i) (y i)
  map_smul' s x := funext fun i => f.map_mul s (x i)

private theorem pullVector_matrix {A B I : Type*} [CommRing A] [CommRing B] [Fintype I]
    [DecidableEq I] (f : A →+* B) (β : GL I A) (x : I → A) :
    pullVector f ((GeneralLinearGroup.toLin β).toLinearEquiv x) =
      (GeneralLinearGroup.toLin (map f β)).toLinearEquiv (pullVector f x) :=
  funext fun i => f.map_mulVec (β : Matrix I I A) x i

private theorem mapMatrix_comp {A B C I : Type*} [CommRing A] [CommRing B] [CommRing C] [Fintype I]
    [DecidableEq I] (f : A →+* B) (g : B →+* C) (β : GL I A) :
    map g (map f β) = map (g.comp f) β := rfl

private theorem transport_matrix {t : R →ₐ[𝓞 F] S} {f : LegMap W Z}
    {y : AdicFrame C L Y ES D' S W} {z : AdicFrame C L Y ES D' R Z}
    (h : AdicTransport ES t f y z) :
    map (Y.pull f) z.framed.chart.β = y.framed.chart.β * h.k := by
  let := z.M.action
  let act (β : GL (Fin (r * (deg))) (Y.M W)) := (GeneralLinearGroup.toLin β).toLinearEquiv
  let F := (act (map (Y.pull f) z.framed.chart.β)).toLinearMap.comp
    ((pullVector (Y.pull f)).comp z.framed.source.toLinearMap)
  let G := (act (y.framed.chart.β * h.k)).toLinearMap.comp
    ((pullVector (Y.pull f)).comp z.framed.source.toLinearMap)
  have he : F = G := by
    apply frameColumns_ext
    intro i s m
    obtain ⟨h₁, h₂⟩ := h.frames i s m
    have hmul (x : Fin (r * (deg)) → Y.M W) :
        act (y.framed.chart.β * h.k) x = act y.framed.chart.β (act h.k x) := by
      dsimp only [act]
      rw [map_mul, LinearMap.GeneralLinearGroup.toLinearEquiv_mul]
      rfl
    change act (map (Y.pull f) z.framed.chart.β) (pullVector (Y.pull f) (z.column i s m)) =
      act (y.framed.chart.β * h.k) (pullVector (Y.pull f) (z.column i s m))
    rw [← pullVector_matrix, hmul]
    exact h₂.symm.trans (congrArg (act y.framed.chart.β) h₁)
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Fin (r * (deg)) → Y.M Z := Pi.single j 1
  have hx : pullVector (Y.pull f) x = Pi.single j 1 := by
    ext i
    change Y.pull f (x i) = (Pi.single j 1 : Fin (r * (deg)) → Y.M W) i
    by_cases hi : i = j
    · subst i
      simp only [x, Pi.single_eq_same, map_one]
    · simp only [x, Pi.single_eq_of_ne hi, map_zero]
  have hvec : act (map (Y.pull f) z.framed.chart.β) (pullVector (Y.pull f) x) =
      act (y.framed.chart.β * h.k) (pullVector (Y.pull f) x) := by
    obtain ⟨m, hm⟩ := z.framed.source.surjective x
    rw [← hm]
    exact DFunLike.congr_fun he m
  rw [hx] at hvec
  exact hvec

end FrameComparison

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The transported frames
give the same point after pullback. The columns range over all ramified
scalars in each summand.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem AdicTransport.point (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    {t : R →ₐ[𝓞 F] S} {f : LegMap W Z} {y : AdicFrame C L Y ES D' S W}
    {z : AdicFrame C L Y ES D' R Z} (h : AdicTransport ES t f y z) :
    T.sht.obj.map f.arrow.op (T.point z.framed.chart) = T.point y.framed.chart := by
  let pullβ := map (Y.pull f) z.framed.chart.β
  have hd : map (Y.coeff W) D'.b * map (Y.φ W).toRingHom pullβ = pullβ := by
    have hβ := congrArg (map (Y.pull f)) z.framed.chart.descent
    rw [map_mul, mapMatrix_comp, Y.pull_coeff, mapMatrix_comp, Y.pull_φ] at hβ
    exact hβ
  have hb : BoundedModification (Z := W) (map (Y.expand W) pullβ) D'.μ := by
    intro V hV l
    let lf : LegMap V Z := l.arrow ≫ f.arrow
    obtain ⟨a, A, B, ha, hβ⟩ := z.framed.chart.bound V hV lf
    have hp : lf.punct = l.punct.comp f.punct := rfl
    refine ⟨a, A, B, ha, ?_⟩
    dsimp only [pullβ]
    rw [mapMatrix_comp (Y.expand W) l.punct,
      mapMatrix_comp (Y.pull f) (l.punct.comp (Y.expand W)), RingHom.comp_assoc, Y.pull_expand]
    rw [mapMatrix_comp (Y.expand Z) lf.punct, hp, RingHom.comp_assoc] at hβ
    exact hβ
  let zW : LocalShtukaChart Y D' W := ⟨pullβ, hd, hb⟩
  rw [T.natural f zW z.framed.chart rfl, T.orbit]
  intro V hV l
  obtain ⟨k, hk⟩ := h.integral V hV l
  refine ⟨⟨k, by rw [full]; exact Subgroup.mem_top _⟩, ?_⟩
  have hβ : zW.β = y.framed.chart.β * h.k := transport_matrix h
  rw [hβ, map_mul, hk]

/-- Paper: Complete Proposition IV.2.8.3.1 (sht:adicmap), p. 438. The
bounded modification of the cyclic Frobenius gives the natural map at full
integral level, over the unchanged untilt.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem adic_specializes (C : PeriodPoint P) (L : CyclicFactors J)
    (ES : LegEndSystem Y) (R : Type) [CommRing R] [Algebra (𝓞 F) R]
    (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤) :
    ∃ sp : LegMapOver (adicLegFunctor C L Y ES D' R) T.sht,
      ∀ Z (z : AdicFrame C L Y ES D' R Z), sp.app z = T.point z.framed.chart :=
  ⟨⟨fun {Z} (z : AdicFrame C L Y ES D' R Z) => T.point z.framed.chart,
    fun {_ _} _ _ _ h => AdicTransport.point T full h.some⟩, fun _ _ => rfl⟩

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The adic specialization map. -/
def adicSpecialization (C : PeriodPoint P) (L : CyclicFactors J)
    (ES : LegEndSystem Y) (R : Type) [CommRing R] [Algebra (𝓞 F) R]
    (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤) :
    LegMapOver (adicLegFunctor C L Y ES D' R) T.sht := (adic_specializes C L ES R T full).choose

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Specialization in the given frames.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem adicSpecialization_apply (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    (z : AdicFrame C L Y ES D' R Z) :
    (adicSpecialization C L ES R T full).app z = T.point z.framed.chart :=
  (adic_specializes C L ES R T full).choose_spec Z z

section AdicChange

local notation "gc[" t "]" => GlobalDisc.baseChange F H t
local notation "bc[" t "]" => AdicLocalRing.baseChange G v w t
variable {X' : Shtuka.{0,0,0,0} G S r}
local notation "N'[" u "]" =>
  PullbackModule (RingHom.comp (FamilySubstitution.u u) (localFamilyDiscMap F H w S))
    (Shtuka.carrier X')
local notation "ΣN'[" u "]" => Fin fᵥ → N'[u]

variable {t : R →ₐ[𝓞 F] S} {u' : FamilySubstitution B S}
variable {a' : AdicExtensionAt X' v w U.hw}
variable {M₀ : FamilyCyclic u a} {M₁ : FamilyCyclic u' a'}
variable (e : PullbackModule (GlobalDisc.baseChange F H t) X.carrier ≃ₗ[GlobalDisc F H S] X'.carrier)

private theorem familyEvaluate_change
    (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t)) :
    (u'.u.comp (localFamilyDiscMap F H w S)).comp (gc[t]) =
      u.u.comp (localFamilyDiscMap F H w R) := by
  rw [RingHom.comp_assoc, ← LocalDisc.baseChange_comp_localFamilyDiscMap,
    ← RingHom.comp_assoc, ← h]

private def familyChangeEquiv
    (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t)) :
    N'[u'] ≃ₗ[B.PZ] N[u,X] :=
  (PullbackModule.mapEquiv (u'.u.comp (localFamilyDiscMap F H w S)) e.symm).trans
    ((PullbackModule.compEquiv (gc[t]) (u'.u.comp (localFamilyDiscMap F H w S)) X.carrier).trans
      (PullbackModule.congr (familyEvaluate_change h) X.carrier))

private theorem familyChangeEquiv_tmul
    (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t)) (s : B.PZ) (m : X.carrier) :
    familyChangeEquiv e h (PullbackModule.tmul (u'.u.comp (localFamilyDiscMap F H w S)) s
      (e (PullbackModule.tmul (gc[t]) 1 m))) =
        PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m := by
  simp only [familyChangeEquiv, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, PullbackModule.mapEquiv_tmul, LinearEquiv.symm_apply_apply,
    PullbackModule.congr_tmul, map_one, mul_one]

private theorem extend_change (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') :
    M₁.extend.comp (bc[t]) = M₀.extend := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t₀[R])
  apply RingHom.ext
  intro s
  simp only [RingHom.comp_apply, AdicLocalRing.baseChange_algebraMap]
  rw [← RingHom.comp_apply M₁.extend, M₁.square, RingHom.comp_apply,
    ← RingHom.comp_apply M₀.extend, M₀.square, RingHom.comp_apply]
  exact congrArg (ℓ) (RingHom.congr_fun h s).symm

private theorem target_change (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (ha : (AdicShtuka.pullbackComp G t U.hw a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] e) =
        (PullbackModule.mapEquiv l[S,1] e).trans a'.adicComp)
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') (m : X.carrier) :
    PullbackModule.mapEquiv ℓ (familyChangeEquiv e h)
      (M₁.target (a'.adicComp (PullbackModule.tmul l[S,1] 1 (e (PullbackModule.tmul (gc[t]) 1 m))))) =
    M₀.target (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) := by
  have hh := DFunLike.congr_fun ha (PullbackModule.tmul l[S,1] 1 (PullbackModule.tmul (gc[t]) 1 m))
  simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul] at hh
  rw [← hh]
  simp only [AdicShtuka.pullbackComp, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]
  generalize a.adicComp (PullbackModule.tmul l[R,1] 1 m) = x
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul s n =>
    simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, one_mul]
    have h₁ : PullbackModule.tmul l[S,0] (bc[t] s)
        (e (PullbackModule.tmul (gc[t]) 1 n)) =
      bc[t] s • PullbackModule.tmul l[S,0] 1 (e (PullbackModule.tmul (gc[t]) 1 n)) := by
      rw [PullbackModule.smul_tmul, mul_one]
    have h₂ : PullbackModule.tmul l[R,0] s n = s • PullbackModule.tmul l[R,0] 1 n := by
      rw [PullbackModule.smul_tmul, mul_one]
    rw [h₁, h₂, M₁.target.map_smulₛₗ, M₀.target.map_smulₛₗ, map_smul,
      M₁.target_tmul, M₀.target_tmul, PullbackModule.mapEquiv_tmul, familyChangeEquiv_tmul]
    rw [← RingHom.comp_apply, extend_change h M₀ M₁]

private def familySumEquiv (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') :
    letI := M₀.action
    letI := M₁.action
    ΣN'[u'] ≃ₗ[Aᵢ[Z]] ΣN[u,X] := by
  let := M₀.action
  let := M₁.action
  let E := familyChangeEquiv e h
  refine { Equiv.arrowCongr (Equiv.refl (Fin fᵥ)) E.toEquiv with
    map_add' := fun x y => funext fun i => E.map_add _ _
    map_smul' := ?_ }
  intro s x
  funext i
  change E ((s • x) i) = (s • (fun j => E (x j))) i
  rw [M₁.scalar, M₀.scalar, map_smul]

private theorem familySumEquiv_single (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') :
    letI := M₀.action
    letI := M₁.action
    ∀ (i : Fin fᵥ) (x : N'[u']), familySumEquiv e h M₀ M₁ (Pi.single i x) =
      Pi.single i (familyChangeEquiv e h x) := by
  intro i x
  funext j
  change familyChangeEquiv e h ((Pi.single i x : ΣN'[u']) j) = (Pi.single i (familyChangeEquiv e h x) : ΣN[u,X]) j
  by_cases hij : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]


private theorem familySingle_smul (M₀ : FamilyCyclic u a) (k : ℕ) (x : N[u,X]) :
    letI := M₀.action
    Z.ξ ^ k • (Pi.single ⟨0,L.positive⟩ x : ΣN[u,X]) =
      Pi.single ⟨0,L.positive⟩ (ξₗ ^ k • x) := by
  let := M₀.action
  funext i
  rw [M₀.scalar]
  by_cases hi : i = ⟨0,L.positive⟩
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same, Fin.val_mk, pow_zero]
    change B.base (Z.ξ ^ k) • x = B.base Z.ξ ^ k • x
    rw [map_pow]
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero]

private theorem familyWrap_change (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (ha : (AdicShtuka.pullbackComp G t U.hw a.adicComp).trans (PullbackModule.mapEquiv l[S,0] e) =
      (PullbackModule.mapEquiv l[S,1] e).trans a'.adicComp)
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') (i : Fin fᵥ) (hi : i.val + 1 = fᵥ)
    (s : B.PZ) (m : X.carrier) :
    letI := M₀.action
    letI := M₁.action
    let x := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m
    let x' := PullbackModule.tmul (u'.u.comp (localFamilyDiscMap F H w S)) s
      (e (PullbackModule.tmul (gc[t]) 1 m))
    PullbackModule.mapEquiv ι[Z] (familySumEquiv e h M₀ M₁)
      (M₁.linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x'))) =
      M₀.linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) := by
  let := M₀.action
  let := M₁.action
  dsimp only
  obtain ⟨k, y, h0, hy⟩ := M₀.last i hi s m
  obtain ⟨l, y', h1, hy'⟩ := M₁.last i hi s (e (PullbackModule.tmul (gc[t]) 1 m))
  let E := familyChangeEquiv e h
  let V := (Vect.pullback (u.u.comp (localFamilyDiscMap F H w R)) r).obj ⟨X.carrier, X.rank_eq⟩
  let : Module.Finite B.PZ (N[u,X]) := V.finite
  let : Module.Projective B.PZ (N[u,X]) := V.projective
  have htarget := target_change e h ha M₀ M₁ m
  rw [mul_smul] at h0 h1
  have htarget' : PullbackModule.mapEquiv ℓ E
      (ℓ (B.φ s) • M₁.target (a'.adicComp (PullbackModule.tmul l[S,1] 1
        (e (PullbackModule.tmul (gc[t]) 1 m))))) =
      ℓ (B.φ s) • M₀.target (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) := by
    rw [map_smul, htarget]
  have hclear := clearedWrap_eq (relativeLeg_regular B) E htarget' h0 h1
  let E0 := PullbackModule.mapEquiv ι[Z] (familySumEquiv e h M₀ M₁)
  have hy'' := congrArg E0 hy'
  rw [map_smul, PullbackModule.mapEquiv_tmul, familySumEquiv_single] at hy''
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Z.ξ) Z.ξ).pow (k+l)).smul_left_cancel.mp
  rw [pow_add, mul_smul, hy'', mul_comm (ι[Z] Z.ξ ^ k) (ι[Z] Z.ξ ^ l), mul_smul, hy]
  have hscale (n : ℕ) (y : N[u,X]) :
      ι[Z] Z.ξ ^ n • PullbackModule.tmul ι[Z] 1 (Pi.single (⟨0,L.positive⟩ : Fin fᵥ) y : ΣN[u,X]) =
        PullbackModule.tmul ι[Z] 1 (Pi.single (⟨0,L.positive⟩ : Fin fᵥ) (ξₗ ^ n • y) : ΣN[u,X]) := by
    rw [← familySingle_smul M₀ n, PullbackModule.tmul_smul, one_mul, map_pow,
      PullbackModule.smul_tmul, mul_one]
  rw [hscale, hscale, hclear]


private theorem familyLinear_change (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (ha : (AdicShtuka.pullbackComp G t U.hw a.adicComp).trans (PullbackModule.mapEquiv l[S,0] e) =
      (PullbackModule.mapEquiv l[S,1] e).trans a'.adicComp)
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a') :
    letI := M₀.action
    letI := M₁.action
    ∀ x : ΣN'[u'], PullbackModule.mapEquiv ι[Z] (familySumEquiv e h M₀ M₁)
      (M₁.linear (PullbackModule.tmul φι[Z] 1 x)) =
      M₀.linear (PullbackModule.tmul φι[Z] 1 (familySumEquiv e h M₀ M₁ x)) := by
  let := M₀.action
  let := M₁.action
  let E := familySumEquiv e h M₀ M₁
  let T := (PullbackModule.mapEquiv ι[Z] E).toLinearMap.comp
    (M₁.linear.toLinearMap.comp (PullbackModule.toBase φι[Z] _))
  let T' := (M₀.linear.toLinearMap.comp (PullbackModule.toBase φι[Z] _)).comp E.toLinearMap
  have hgen (i : Fin fᵥ) (s : B.PZ) (m : X.carrier) :
      T (Pi.single i (PullbackModule.tmul (u'.u.comp (localFamilyDiscMap F H w S)) s
        (e (PullbackModule.tmul (gc[t]) 1 m)))) =
      T' (Pi.single i (PullbackModule.tmul (u'.u.comp (localFamilyDiscMap F H w S)) s
        (e (PullbackModule.tmul (gc[t]) 1 m)))) := by
    simp only [T, T', E, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
    rw [familySumEquiv_single, familyChangeEquiv_tmul]
    by_cases hi : i.val + 1 = fᵥ
    · exact familyWrap_change e h ha M₀ M₁ i hi s m
    · have hj : i.val + 1 < fᵥ := by omega
      let j : Fin fᵥ := ⟨i.val+1, hj⟩
      rw [M₁.next i j rfl, PullbackModule.mapEquiv_tmul, familySumEquiv_single,
        familyChangeEquiv_tmul, M₀.next i j rfl]
  have hsingle (i : Fin fᵥ) (x : N'[u']) : T (Pi.single i x) = T' (Pi.single i x) := by
    let E' := familyChangeEquiv e h
    obtain ⟨y,rfl⟩ := E'.symm.surjective x
    induction y using PullbackModule.inductionOn with
    | tmul s m =>
      have hh : E'.symm (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m) =
          PullbackModule.tmul (u'.u.comp (localFamilyDiscMap F H w S)) s
            (e (PullbackModule.tmul (gc[t]) 1 m)) :=
        E'.symm_apply_eq.mpr (familyChangeEquiv_tmul e h s m).symm
      rw [hh]
      exact hgen i s m
    | add x y hx hy => rw [map_add, Pi.single_add, map_add, map_add, hx, hy]
  intro x
  have hx : T x = T' x := calc
    T x = T (∑ i, Pi.single i (x i)) := congrArg T (Finset.univ_sum_single x).symm
    _ = T' (∑ i, Pi.single i (x i)) := by simp only [map_sum, hsingle]
    _ = T' x := congrArg T' (Finset.univ_sum_single x)
  simpa only [T, T', E, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply] using hx



private theorem familyFramed_change
    (h : u.u = u'.u.comp (LocalDisc.baseChange F H w t))
    (ha : (AdicShtuka.pullbackComp G t U.hw a.adicComp).trans (PullbackModule.mapEquiv l[S,0] e) =
      (PullbackModule.mapEquiv l[S,1] e).trans a'.adicComp)
    (M₀ : FamilyCyclic u a) (M₁ : FamilyCyclic u' a')
    (F₀ : FramedFamilyCyclic M₀ Y ES D') :
    ∃ F₁ : FramedFamilyCyclic M₁ Y ES D',
      F₁.chart.β = F₀.chart.β ∧
      (letI := M₀.action; letI := M₁.action
       ∀ x : ΣN'[u'],
         F₁.source (PullbackModule.tmul (Y.mer Z) 1 (PullbackModule.tmul ι[Z] 1 x)) =
           F₀.source (PullbackModule.tmul (Y.mer Z) 1
             (PullbackModule.tmul ι[Z] 1 (familySumEquiv e h M₀ M₁ x)))) := by
  let := M₀.action
  let := M₁.action
  let E := familySumEquiv e h M₀ M₁
  let E₀ := PullbackModule.mapEquiv ι[Z] E
  have hlin (x : ΣN'[u']) : E₀ (M₁.linear (PullbackModule.tmul φι[Z] 1 x)) =
      M₀.linear (PullbackModule.tmul φι[Z] 1 (E x)) :=
    familyLinear_change e h ha M₀ M₁ x
  let ρ : EndFrame (ES.comp Z).far D' M₁.linear :=
    { frame := (PullbackModule.mapEquiv (ES.comp Z).far.ι E₀).trans F₀.ρ.frame
      equivariant := by
        intro x
        simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hlin,
          E₀]
        exact F₀.ρ.equivariant (E x) }
  refine ⟨{ ρ := ρ
            T := (PullbackModule.mapEquiv (ES.comp Z).near E₀).trans F₀.T
            horizontal := ?_
            source := (PullbackModule.mapEquiv (Y.mer Z) E₀).trans F₀.source
            chart := F₀.chart
            south := ?_
            north := ?_ }, rfl, ?_⟩
  · intro x
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hlin, E₀]
    exact F₀.horizontal (E x)
  · intro x i
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, E₀]
    exact F₀.south (E x) i
  · intro x i
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, E₀, ρ]
    exact F₀.north (E x) i
  · intro x
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, E₀, E]


end AdicChange

section FinalChange

private theorem adic_change_aux (t : R →ₐ[𝓞 F] S) (z : AdicFrame C L Y ES D' R Z)
    (u : FamilySubstitution z.B S) (h : z.u.u = u.u.comp (LocalDisc.baseChange F H w t))
    (X' : Shtuka.{0,0,0,0} G S r) (a' : AdicExtensionAt X' v w U.hw)
    (e : ShtukaEquiv ((Shtuka.pullback G t r).obj z.X) X')
    (ha : (AdicShtuka.pullbackComp G t U.hw z.a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] e.toLinearEquiv) =
        (PullbackModule.mapEquiv l[S,1] e.toLinearEquiv).trans a'.adicComp) :
    ∃ (M' : FamilyCyclic u a') (F' : FramedFamilyCyclic M' Y ES D'),
      Nonempty (AdicTransport ES t (𝟙 Z) (AdicFrame.mk z.b z.B X' a' u M' F') z) := by
  obtain ⟨M'⟩ := familyCyclic_exists u a'
  obtain ⟨F', hβ, hsource⟩ := familyFramed_change e.toLinearEquiv h ha z.M M' z.framed
  refine ⟨M', F', ⟨{
    over := (Category.id_comp z.b.arrow).symm
    ψ := RingHom.id z.B.PZ
    base := ?_
    coeff := RingHom.id_comp _
    frob := (RingHom.id_comp _).trans (RingHom.comp_id _).symm
    evaluate := (RingHom.id_comp _).trans h
    e := e
    adic := ha
    k := 1
    integral := ?_
    frames := ?_ }⟩⟩
  · change (RingHom.id _).comp z.B.base =
      z.B.base.comp (WittVector.map (PreTilt.map p (RingHom.id Z.O)))
    rw [RingHom.id_comp, PreTilt.map_id, WittVector.map_id, RingHom.comp_id]
  · intro V hV j
    refine ⟨1, ?_⟩
    rw [map_one, map_one]
  · intro i s m
    let := z.M.action
    let := M'.action
    let η : PullbackModule (GlobalDisc.baseChange F H t) z.X.carrier ≃ₗ[GlobalDisc F H S] X'.carrier :=
      e.toLinearEquiv
    let x' := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w S)) s
      (η (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 m))
    let E := familySumEquiv η h z.M M'
    have heq : E (Pi.single i x') =
        Pi.single i (PullbackModule.tmul (z.u.u.comp (localFamilyDiscMap F H w R)) s m) := by
      exact (familySumEquiv_single η h z.M M' i x').trans
        (congrArg (Pi.single i) (familyChangeEquiv_tmul η h s m))
    have hcol := hsource (Pi.single i x')
    have heq' : familySumEquiv e.toLinearEquiv h z.M M' (Pi.single i x') =
        Pi.single i (PullbackModule.tmul (z.u.u.comp (localFamilyDiscMap F H w R)) s m) := heq
    rw [heq'] at hcol
    have hcol' : (AdicFrame.mk z.b z.B X' a' u M' F').column i s
        (η (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 m)) = z.column i s m := hcol
    change (AdicFrame.mk z.b z.B X' a' u M' F').column i s
        (η (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 m)) =
      (GeneralLinearGroup.toLin (1 : GL (Fin (r * deg)) (Y.M Z))).toLinearEquiv
        (Y.pull (𝟙 Z) ∘ z.column i s m) ∧ _
    rw [hcol', Y.pull_id, map_one]
    constructor
    · rfl
    · change (GeneralLinearGroup.toLin F'.chart.β).toLinearEquiv
          ((AdicFrame.mk z.b z.B X' a' u M' F').column i s
            (η (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 m))) =
        RingHom.id _ ∘ (GeneralLinearGroup.toLin z.framed.chart.β).toLinearEquiv (z.column i s m)
      rw [hβ, hcol']
      rfl

end FinalChange

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. A substitution over
S extending the original one gives the transported family and framing. -/
theorem adic_change_exists (t : R →ₐ[𝓞 F] S) (z : AdicFrame C L Y ES D' R Z)
    (u : FamilySubstitution z.B S) (h : z.u.u = u.u.comp (LocalDisc.baseChange F H w t)) :
    ∃ (X' : Shtuka.{0,0,0,0} G S r) (a' : AdicExtensionAt X' v w U.hw)
      (M' : FamilyCyclic u a') (F' : FramedFamilyCyclic M' Y ES D'),
      Nonempty (AdicTransport ES t (𝟙 Z) (AdicFrame.mk z.b z.B X' a' u M' F') z) := by
  let X' := (Shtuka.pullback G t r).obj z.X
  obtain ⟨a', ha'⟩ := adicExtension_change U.hw t z.a
  let e := ShtukaEquiv.refl X'
  have ha : (AdicShtuka.pullbackComp G t U.hw z.a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] e.toLinearEquiv) =
        (PullbackModule.mapEquiv l[S,1] e.toLinearEquiv).trans a'.adicComp := by
    rw [ha']
    change (AdicShtuka.pullbackComp G t U.hw z.a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] (LinearEquiv.refl (GlobalDisc F H S)
        (PullbackModule (GlobalDisc.baseChange F H t) z.X.carrier))) =
        (PullbackModule.mapEquiv l[S,1] (LinearEquiv.refl (GlobalDisc F H S)
          (PullbackModule (GlobalDisc.baseChange F H t) z.X.carrier))).trans
          (AdicShtuka.pullbackComp G t U.hw z.a.adicComp)
    rw [mapEquiv_refl_aux, mapEquiv_refl_aux, LinearEquiv.trans_refl, LinearEquiv.refl_trans]
  obtain ⟨M', F', ht⟩ := adic_change_aux t z u h X' a' e ha
  exact ⟨X', a', M', F', ht⟩

/-- Paper: Complete Proposition IV.2.8.3.1 (sht:adicsp), p. 438. The map
commutes with parameter change and composition of substitutions, including
simultaneous pullback in the perfectoid test.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem adic_specializes_change (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    {t : R →ₐ[𝓞 F] S} {f : LegMap W Z} {y : AdicFrame C L Y ES D' S W}
    {z : AdicFrame C L Y ES D' R Z} (h : AdicTransport ES t f y z) :
    T.sht.obj.map f.arrow.op ((adicSpecialization C L ES R T full).app z) =
      (adicSpecialization C L ES S T full).app y := by
  rw [adicSpecialization_apply, adicSpecialization_apply]
  exact h.point T full

end Moduli

end Masullo.PartIV.Shtukas
