module

public import Mathlib.FieldTheory.KrullTopology
public import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter

import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter_Imports

public section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section RayCharacter

open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields (Modulus integralIdealsPrimeTo idealClass idealClassLift
  idealClassLift_idealClass idealClass_eq_one_iff_exists_generator)

variable {k : Type} [Field k] [NumberField k]
variable {H : Type*} [Field H] [NumberField H]

private theorem sw340_n22_comap_ne_bot {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {J : Ideal B} (hJ : J ≠ ⊥) : J.comap e ≠ ⊥ := by
  intro h
  exact hJ (by rw [← Ideal.map_comap_of_surjective e (e).surjective J, h, Ideal.map_bot])

private noncomputable def sw340_n22_modulus (f : k ≃+* H) (J : (Ideal (𝓞 H))⁰)
    (T : Set {τ : InfinitePlace H // τ.IsReal}) : Modulus k :=
  ⟨J.val.comap (RingOfIntegers.mapRingEquiv f),
    sw340_n22_comap_ne_bot _ (nonZeroDivisors.ne_zero J.property),
    (T.image fun τ ↦
      ⟨τ.val.comap f.toRingHom, (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩).toFinite.toFinset⟩

variable (f : k ≃+* H) (J : (Ideal (𝓞 H))⁰) (T : Set {τ : InfinitePlace H // τ.IsReal})
local notation "m" => sw340_n22_modulus f J T
local notation "e" => RingOfIntegers.mapRingEquiv f

private theorem sw340_n22_map_coprime (a : integralIdealsPrimeTo m) :
    a.val.map e ≠ ⊥ ∧ IsCoprime (a.val.map e) J.val := by
  obtain ⟨h0, hcop⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp a.property)
  refine ⟨(Ideal.map_eq_bot_iff_of_injective (e).injective).not.mpr h0,
    Ideal.isCoprime_iff_sup_eq.mpr ?_⟩
  have hm := congrArg (Ideal.map e) (show a.val ⊔ J.val.comap e = ⊤ from hcop)
  rwa [Ideal.map_sup, Ideal.map_comap_of_surjective e (e).surjective, Ideal.map_top] at hm

private noncomputable def sw340_n22_mapIdeal (a : integralIdealsPrimeTo m) : (Ideal (𝓞 H))⁰ :=
  ⟨a.val.map e, mem_nonZeroDivisors_of_ne_zero (sw340_n22_map_coprime f J T a).1⟩

private noncomputable def sw340_n22_mapIdealHom : integralIdealsPrimeTo m →* idealsPrimeToLevel J where
  toFun a := ⟨FractionalIdeal.mk0 H (sw340_n22_mapIdeal f J T a),
    Subgroup.subset_closure ⟨sw340_n22_mapIdeal f J T a, (sw340_n22_map_coprime f J T a).2, rfl⟩⟩
  map_one' := by
    have he : sw340_n22_mapIdeal f J T 1 = 1 := Subtype.ext
      (by simp only [sw340_n22_mapIdeal, OneMemClass.coe_one, Ideal.one_eq_top, Ideal.map_top])
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 H) he).trans (map_one _))
  map_mul' a b := by
    have he : sw340_n22_mapIdeal f J T (a * b) = sw340_n22_mapIdeal f J T a * sw340_n22_mapIdeal f J T b :=
      Subtype.ext (Ideal.map_mul e a.val b.val)
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 H) he).trans (map_mul _ _ _))

private theorem sw340_n22_map_principal (a : integralIdealsPrimeTo m) (ha : idealClass m a = 1) :
    sw340_n22_mapIdealHom f J T a ∈ rayPrincipalSubgroup J T := by
  obtain ⟨b, hb, hpos, hspan⟩ := (idealClass_eq_one_iff_exists_generator a).mp ha
  have hb0 : b ≠ 0 := fun h ↦
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp a.property)).1
      (hspan.trans (Ideal.span_singleton_eq_bot.mpr h))
  let z := Units.mk0 (algebraMap (𝓞 H) H (e b))
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).mpr ((map_ne_zero_iff e (e).injective).mpr hb0))
  apply (mem_rayPrincipalSubgroup_iff J T _).mpr
  refine ⟨z, Units.ext ?_, ?_, e b, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, ?_, ?_⟩
  · have hmap := congrArg (Ideal.map e) hspan
    rw [Ideal.map_span, Set.image_singleton] at hmap
    have ha' : (sw340_n22_mapIdealHom f J T a).val =
        FractionalIdeal.mk0 H (sw340_n22_mapIdeal f J T a) := by rfl
    rw [ha', FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, Units.val_mk0,
      ← FractionalIdeal.coeIdeal_span_singleton]
    exact congrArg (fun A : Ideal (𝓞 H) ↦ (A : FractionalIdeal (𝓞 H)⁰ H)) hmap.symm
  · intro τ hτ
    let v : {v : InfinitePlace k // v.IsReal} :=
      ⟨τ.val.comap f.toRingHom, (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩
    have hv : v ∈ (m).infinitePart := (Set.Finite.mem_toFinset _).mpr ⟨τ, hτ, rfl⟩
    rw [Units.val_mk0, ← RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.mapRingEquiv_apply]
    exact lt_of_lt_of_eq (hpos v hv)
      (DFunLike.congr_fun (InfinitePlace.embedding_of_isReal_comap f.toRingHom τ.property) (b : k))
  · rw [RingOfIntegers.coe_eq_algebraMap (1 : 𝓞 H), map_one, mul_one]
    rfl
  · have h : b - 1 ∈ J.val.comap e := hb
    rwa [Ideal.mem_comap, map_sub, map_one] at h

private theorem sw340_n22_prime_comap (w : HeightOneSpectrum (𝓞 H)) (hw : ¬ w.asIdeal ∣ J.val) :
    w.asIdeal.comap e ∈ integralIdealsPrimeTo m := by
  refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
    ⟨sw340_n22_comap_ne_bot e w.ne_bot, ?_⟩)
  exact (map_sup (e).idealComapOrderIso w.asIdeal J.val).symm.trans
    ((congrArg (e).idealComapOrderIso (primeIdeal_isCoprime_of_not_dvd w hw).sup_eq).trans
      (map_top (e).idealComapOrderIso))

/-- The Artin value transported from the ray class field of the small copy of H. -/
private theorem sw340_n22_artin {K : Type*} [Field K] [NumberField K] [Algebra H K]
    (d : rayClassField m ≃+* K)
    (hd : ∀ x : k, d (algebraMap k _ x) = algebraMap H K (f x))
    (w : HeightOneSpectrum (𝓞 H)) (hw : ¬ w.asIdeal ∣ J.val)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hPw : P.LiesOver w.asIdeal)
    {σ : Gal(K/H)} (hσ : IsArithFrobAt (𝓞 H) σ P) :
    σ = RingEquiv.algAutCongr f d hd (rayClassArtinEquiv m
      (idealClass m ⟨_, sw340_n22_prime_comap f J T w hw⟩)) := by
  let p : integralIdealsPrimeTo m := ⟨_, sw340_n22_prime_comap f J T w hw⟩
  let U := P.comap (RingOfIntegers.mapRingEquiv d)
  have : U.IsPrime := hP.comap _
  have hcomm := RingEquiv.algebraMap_comp_mapRingEquiv f d hd
  have hunder : U.under (𝓞 k) = (P.under (𝓞 H)).comap e := by
    ext x
    exact Iff.of_eq (congrArg (fun y ↦ y ∈ P) (RingHom.congr_fun hcomm x).symm)
  have : U.LiesOver p.val := ⟨(congrArg (Ideal.comap e) hPw.over).trans hunder.symm⟩
  have hm := isAdmissibleModulus_rayClassField m
  have : Algebra.IsUnramifiedAt (𝓞 H) P :=
    (RingEquiv.isUnramifiedAt_iff_of_eq_comap (q := P) e
      (RingOfIntegers.mapRingEquiv d) hcomm rfl).mp
      (hm.isUnramifiedAt_of_integralIdealsPrimeTo p U)
  have hArt := RingEquiv.isArithFrobAt_algAutCongr f d hd
    (isArithFrobAt_rayClassArtinMap_idealClass hm p U)
  have hUP : U.comap (RingOfIntegers.mapRingEquiv d).symm = P := by
    ext x
    simp only [U, Ideal.mem_comap, RingEquiv.apply_symm_apply]
  rw [hUP] at hArt
  rw [rayClassArtinEquiv_apply]
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσ hArt

end RayCharacter

section FrobeniusRestriction

variable {H Ω : Type*} [Field H] [NumberField H] [Field Ω] [Algebra H Ω]

private def sw340_n22_integersInClosure (K : IntermediateField H Ω) [NumberField K] :
    𝓞 K →+* integralClosure (𝓞 H) Ω :=
  ((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict (integralClosure (𝓞 H) Ω) fun x ↦
    ((RingOfIntegers.isIntegral_coe x).algebraMap (B := Ω)).tower_top

private theorem sw340_n22_restrict_frobenius (K : IntermediateField H Ω) [NumberField K]
    [IsGalois H K] (w : HeightOneSpectrum (𝓞 H)) (σ : Gal(Ω/H))
    (Q : Ideal (integralClosure (𝓞 H) Ω)) [Q.IsPrime] (hQ : Q.LiesOver w.asIdeal)
    (hσ : IsArithFrobAt (𝓞 H) σ Q) :
    (Q.comap (sw340_n22_integersInClosure K)).LiesOver w.asIdeal ∧
      IsArithFrobAt (𝓞 H) (AlgEquiv.restrictNormalHom K σ)
        (Q.comap (sw340_n22_integersInClosure K)) := by
  have hmap (a : 𝓞 H) :
      sw340_n22_integersInClosure K (algebraMap (𝓞 H) (𝓞 K) a) =
        algebraMap (𝓞 H) (integralClosure (𝓞 H) Ω) a := by
    apply Subtype.ext
    rfl
  have hunder : (Q.comap (sw340_n22_integersInClosure K)).under (𝓞 H) = Q.under (𝓞 H) := by
    ext a
    simp only [Ideal.under_def, Ideal.mem_comap, hmap]
  refine ⟨⟨hQ.over.trans hunder.symm⟩, fun x ↦ ?_⟩
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  convert hσ (sw340_n22_integersInClosure K x) using 2
  apply Subtype.ext
  exact AlgEquiv.restrictNormal_commutes σ K (x : K)

end FrobeniusRestriction

open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields (integralIdealsPrimeTo idealClass idealClassLift
  idealClassLift_idealClass)

/-- Paper: Complete Lemma III.2.5.2.1, p. 269. Clause c1. There is a continuous character
from the absolute Galois group of the ordinary Hilbert class field to the signed residue class
group with the discrete topology. At every prime of the Hilbert class field away from the
extended level, it sends each arithmetic Frobenius element to the norm character of that prime. -/
theorem exists_isSignedRealizationExact
    {F H Ω : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (g : Ground F H) :
    ∃ ρ : Gal(Ω/H) →* SignedResidueClass I S,
      @Continuous _ _ (krullTopology H Ω) ⊥ ρ ∧
        ∀ (w : HeightOneSpectrum (𝓞 H)) (hw : ¬ w.asIdeal ∣ (extendedLevel H I).val)
          (σ : Gal(Ω/H)), IsFrobeniusAbove σ w →
            ρ σ = normCharacter I S g (primeToLevel (extendedLevel H I) w hw) := by
  classical
  let J := extendedLevel H I
  let T := realPlacesAbove H S
  have : Small.{0} H := Module.Finite.small ℚ H
  let k := Shrink.{0} H
  let f : k ≃+* H := Shrink.ringEquiv H
  have : NumberField k := NumberField.of_ringEquiv H k f.symm
  let m := sw340_n22_modulus f J T
  let L := rayClassField m
  let : Algebra H L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H
  let i := IsAlgClosed.lift (R := H) (S := L) (M := Ω)
  let K := i.fieldRange
  let d := i.equivFieldRange.toRingEquiv
  have hd (x : k) : d (algebraMap k L x) = algebraMap H K (f x) := by
    rw [← i.equivFieldRange.commutes (f x)]
    exact congrArg i.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply x).symm)
  have : NumberField K := NumberField.of_ringEquiv L K d
  have : IsAbelianGalois H K := IsAbelianGalois.of_equiv_equiv f d
    (RingHom.ext fun a ↦ (hd a).symm)
  let a := RingEquiv.algAutCongr f d hd
  let φ := (normCharacter I S g).comp (sw340_n22_mapIdealHom f J T)
  have hφ (b : integralIdealsPrimeTo m) (hb : idealClass m b = 1) : φ b = 1 :=
    MonoidHom.mem_ker.mp (rayPrincipal_le_ker_normCharacter I S g
      (sw340_n22_map_principal f J T b hb))
  let ψ := (idealClassLift φ hφ).comp (rayClassArtinEquiv m).symm.toMonoidHom
  let χ := ψ.comp a.symm.toMonoidHom
  refine ⟨χ.comp (AlgEquiv.restrictNormalHom K), ?_, fun w hw σ hσ ↦ ?_⟩
  · let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
    have : FiniteDimensional H K := inferInstance
    have : DiscreteTopology Gal(K/H) := krullTopology_discreteTopology_of_finiteDimensional H K
    exact (continuous_of_discreteTopology (f := χ)).comp
      (InfiniteGalois.restrictNormalHom_continuous K)
  · obtain ⟨Q, hQ, hQw, hFrob⟩ := hσ
    obtain ⟨hPw, hP⟩ := sw340_n22_restrict_frobenius K w σ Q hQw hFrob
    let p : integralIdealsPrimeTo m := ⟨_, sw340_n22_prime_comap f J T w hw⟩
    have hres := sw340_n22_artin f J T d hd w hw
      (Q.comap (sw340_n22_integersInClosure K)) inferInstance hPw hP
    have hp : sw340_n22_mapIdealHom f J T p = primeToLevel J w hw := by
      apply Subtype.ext
      rw [primeToLevel_val]
      apply congrArg (FractionalIdeal.mk0 H)
      exact Subtype.ext (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective _)
    dsimp only [MonoidHom.comp_apply, χ, ψ, MulEquiv.coe_toMonoidHom]
    rw [hres, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, idealClassLift_idealClass]
    exact congrArg (normCharacter I S g) hp

section RationalWitness

local notation "AllReal" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

/-- No rational integer unit has both the residue of 2 modulo 3 and positive sign. -/
private theorem sw340_n22_two_signed_ne_one (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) (b : (𝓞 ℚ ⧸ I.val)ˣ)
    (hb : (b : 𝓞 ℚ ⧸ I.val) = Ideal.Quotient.mk I.val 2) :
    (QuotientGroup.mk (b, (1 : AllReal → SignTypeˣ)) : SignedResidueClass I AllReal) ≠ 1 := by
  intro h
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (N := (signedUnitHom I AllReal).range) _).mp h
  let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  have hunits : u = 1 ∨ u = -1 := by
    rcases Int.units_eq_one_or (e u) with h | h
    · exact Or.inl (e.injective (h.trans (map_one e).symm))
    · exact Or.inr (e.injective (h.trans (Units.ext (Rat.ringOfIntegersEquiv.map_neg_one).symm)))
  rcases hunits with rfl | rfl
  · rw [map_one] at hu
    have hq : Ideal.Quotient.mk I.val 2 = Ideal.Quotient.mk I.val 1 :=
      hb.symm.trans ((congrArg (fun p : (𝓞 ℚ ⧸ I.val)ˣ × (AllReal → SignTypeˣ) ↦ p.1.val)
        hu).symm.trans (map_one _).symm)
    rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv,
      map_ofNat, map_sub, map_ofNat, map_one] at hq
    norm_num at hq
  · let τ : AllReal := ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
    have hs : unitSignHom AllReal (-1 : (𝓞 ℚ)ˣ) τ = 1 := by
      simpa only [signedUnitHom_snd, Pi.one_apply] using congrFun (congrArg Prod.snd hu) τ
    have hneg : unitSignHom AllReal (-1 : (𝓞 ℚ)ˣ) τ = -1 := by
      apply Units.ext
      simp [unitSignHom, modulusSigns]
    rw [hneg] at hs
    exact (by decide : (-1 : SignTypeˣ) ≠ 1) hs

end RationalWitness

/-- Non-vacuity of the Frobenius prescription over ℚ. For modulus (3) with the real place,
the prime (2) is away from the level, has an arithmetic Frobenius element, and has nonidentity
norm character value. -/
theorem rationalThreeFrobeniusWitness :
    ∃ (g : Ground ℚ ℚ) (I : (Ideal (𝓞 ℚ))⁰) (w : HeightOneSpectrum (𝓞 ℚ))
      (hw : ¬ w.asIdeal ∣ (extendedLevel ℚ I).val) (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ w.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} ∧
        IsFrobeniusAbove σ w ∧
          normCharacter I (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal}) g
            (primeToLevel (extendedLevel ℚ I) w hw) ≠ 1 := by
  obtain ⟨g, c, hc, hnorm, _⟩ := rationalExample
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {3}, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact OfNat.ofNat_ne_zero 3)⟩
  have hI : I.val = Ideal.span {(3 : 𝓞 ℚ)} := rfl
  let p : Ideal (𝓞 ℚ) := Ideal.span {2}
  have hN : p.absNorm = 2 := by
    suffices (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}).absNorm = 2 from this
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hp : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hN]; exact Nat.prime_two)
  have hp0 : p ≠ ⊥ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (by rwa [h, Ideal.absNorm_bot] at hN)
  let w : HeightOneSpectrum (𝓞 ℚ) := ⟨p, hp, hp0⟩
  have hw : w.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := rfl
  have hwi : ¬ w.asIdeal ∣ I.val := by
    rw [hw, hI, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_ofNat, map_ofNat]
    decide
  have hlevel : (extendedLevel ℚ I).val = I.val := by
    rw [extendedLevel_val, hI, Ideal.map_span, Set.image_singleton, map_ofNat]
  have hwn : ¬ w.asIdeal ∣ (extendedLevel ℚ I).val := hlevel.symm ▸ hwi
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAbove (Ω := AlgebraicClosure ℚ) w
  refine ⟨g, I, w, hwn, σ, hI, hw, hσ, ?_⟩
  let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
  have huu : IsUnit (Ideal.Quotient.mk I.val (2 : 𝓞 ℚ)) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val 2)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, hI]
    exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  have hww : w.asIdeal.LiesOver w.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  have hξ : algebraMap (𝓞 ℚ) (𝓞 ℚ) 2 = normParameter g w ⟨c.pi w, c.generates w⟩ := by
    rw [hnorm w, hc w, show w.asIdeal.absNorm = 2 from hN, Nat.cast_ofNat, map_ofNat]
  let z : ℚˣ := Units.mk0 2 two_ne_zero
  have hsign : modulusSigns S z = 1 := by
    funext τ
    apply Units.ext
    change SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property (2 : ℚ)) = 1
    rw [map_ofNat]
    exact sign_pos (by norm_num)
  have hmem : FractionalIdeal.mk0 ℚ (primeIdeal w) ∈ idealsPrimeToLevel (extendedLevel ℚ I) := by
    rw [← primeToLevel_val w hwn]
    exact (primeToLevel (extendedLevel ℚ I) w hwn).property
  have hvalue := normCharacter_prime I S c w hwi w hww hmem 2 hξ z rfl huu.unit huu.unit_spec
  have hb : (⟨FractionalIdeal.mk0 ℚ (primeIdeal w), hmem⟩ : idealsPrimeToLevel (extendedLevel ℚ I)) =
      primeToLevel (extendedLevel ℚ I) w hwn :=
    Subtype.ext (primeToLevel_val w hwn).symm
  rw [hb, hsign] at hvalue
  intro h
  exact sw340_n22_two_signed_ne_one I hI huu.unit huu.unit_spec (hvalue.symm.trans h)

/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The character is continuous from the Krull
topology to the discrete topology and takes the prescribed arithmetic Frobenius value
at every prime away from the extended level. This names the condition in
`exists_isSignedRealizationExact`. -/
@[expose] def IsSignedRealizationExact
    {F H Ω : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    [Field Ω] [Algebra H Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (g : Ground F H)
    (ρ : Gal(Ω/H) →* SignedResidueClass I S) : Prop :=
  @Continuous _ _ (krullTopology H Ω) ⊥ ρ ∧
    ∀ (w : HeightOneSpectrum (𝓞 H)) (hw : ¬ w.asIdeal ∣ (extendedLevel H I).val)
      (σ : Gal(Ω/H)), IsFrobeniusAbove σ w →
        ρ σ = normCharacter I S g (primeToLevel (extendedLevel H I) w hw)

section

variable {H : Type*} [Field H] [NumberField H]

private theorem gce334_prime_not_dvd_of_mem {J : (Ideal (𝓞 H))⁰}
    (w : HeightOneSpectrum (𝓞 H))
    (hw : FractionalIdeal.mk0 H (primeIdeal w) ∈ idealsPrimeToLevel J) :
    ¬ w.asIdeal ∣ J.val := by
  intro hdvd
  have count_zero {b : (FractionalIdeal (𝓞 H)⁰ H)ˣ} (hb : b ∈ idealsPrimeToLevel J) :
      FractionalIdeal.count H w (b : FractionalIdeal (𝓞 H)⁰ H) = 0 := by
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have ha₀ : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal H w ha₀]
      by_contra hne
      have hwa : w.asIdeal ∣ a.val :=
        (Associates.count_ne_zero_iff_dvd ha₀ w.irreducible).mp (by exact_mod_cast hne)
      exact w.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp ha) ▸
        sup_le (Ideal.le_of_dvd hwa) (Ideal.le_of_dvd hdvd)))
    | one => rw [Units.val_one, FractionalIdeal.count_one]
    | mul x y _ _ hx hy =>
      rw [Units.val_mul, FractionalIdeal.count_mul H w x.ne_zero y.ne_zero, hx, hy, add_zero]
    | inv x _ hx => rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hx, neg_zero]
  have hz := count_zero hw
  rw [FractionalIdeal.coe_mk0] at hz
  exact one_ne_zero ((FractionalIdeal.count_self H w).symm.trans hz)

end

/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The exact Frobenius prescription in clause c1
gives a signed realization in the sense of Definition III.2.5.1.1, with empty exceptional set. -/
theorem IsSignedRealizationExact.isSignedRealization
    {F H Ω : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    [Field Ω] [Algebra H Ω]
    {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}} {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealizationExact I S g ρ) :
    IsSignedRealization I S g ρ := by
  refine ⟨hρ.1, ∅, fun w _ hw σ hσ ↦ ?_⟩
  exact hρ.2 w (gce334_prime_not_dvd_of_mem w hw) σ hσ

end Masullo.ADIII
