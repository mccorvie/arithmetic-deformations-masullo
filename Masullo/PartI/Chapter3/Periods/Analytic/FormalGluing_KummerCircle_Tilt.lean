module

public import Masullo.PartII.Chapter3.Comparisons.EtaleComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier.Affine
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.ULift
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tilt_Imports

/-!
# Algebraic tilting for an integral perfectoid ring

Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1. Let `S` be an integral perfectoid
ring and let `ϖ` in the tilt `S♭` have sharp associated to `p`. The mod `p` étale cochains of
`Spec S[1/p]` are the Artin–Schreier fibre of `1 - F` on `S♭[1/ϖ]`, and also the mod `p` étale
cochains of `Spec S♭[1/ϖ]`. The proof is the second proof of BS §9: it applies the affine
comparison `nearbyCycles_affineBasis`, which comes from v-descent, to the perfect prism
`(W(S♭), ker θ)`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Perfectoid
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ArtinSchreier
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard
universe u

section Transport

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The derived étale sections of an affine scheme
depend only on the ring up to isomorphism. -/
public theorem value_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (m : ℕ) : Nonempty (value (Spec (CommRingCat.of R)) m ≅ value (Spec (CommRingCat.of R')) m) :=
  let t : Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of R') :=
    asIso (Spec.map e.symm.toCommRingCatIso.hom)
  ⟨(Descent.Big.sectionsFunctorIso m _).symm ≪≫
    (Descent.Big.sectionsFunctor m).mapIso t.symm.op ≪≫
    Descent.Big.sectionsFunctorIso m _⟩

/-- The affine comparison modulo `p`, for any smooth algebra over the residue ring of a bounded
perfect prism and any presentation. -/
private theorem fixed_iso {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] (P : Prism p.val T) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) {e : T}
    (he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (smooth : Algebra.Smooth (T ⧸ P.ideal) R) {D : RelativeCech p R} (L : RelativeLaurent D e) :
    Nonempty (value (Spec (CommRingCat.of
      (Localization.Away (p.val : AdicCompletion (Ideal.span {(p.val : R)}) R)))) p.val ≅
      FiniteFixed.lift.{u}.obj
        (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) p.val)) := by
  obtain ⟨I, O, ⟨hO⟩, cmp, hf, -⟩ := (nearbyCycles_affineBasis p P hb perf e he R smooth).2 D L
  obtain ⟨f⟩ := hf 0
  have key (m : ℕ) (hm : m = p.val ^ (0 + 1)) : Nonempty (value (Spec (CommRingCat.of
      (Localization.Away (p.val : AdicCompletion (Ideal.span {(p.val : R)}) R)))) m ≅
      FiniteFixed.lift.{u}.obj
        (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) m)) := by
    subst hm
    exact ⟨(extendedIso hO (I 0)).symm ≪≫ cmp 0 ≪≫ f⟩
  exact key p.val (pow_one _).symm

end Transport

variable {p : Nat.Primes} [Fact p.val.Prime] {S : Type u} [CommRing S]
  [IsIntegralPerfectoid p.val S] [Fact (¬ IsUnit (p.val : S))]

local notation "W" => WittVector p.val (PreTilt S p.val)

section Prism

/-- The quotient of the period ring by the kernel of `θ` is the perfectoid ring. -/
private def residue : (W ⧸ (Prism.ainf p.val S).ideal) ≃+* S :=
  (Ideal.quotEquivOfEq Prism.ainf_ideal).trans
    (RingHom.quotientKerEquivOfSurjective IsIntegralPerfectoid.surjective_fontaineTheta)

private theorem ideal_eq {ξ : W}
    (hξ : RingHom.ker (WittVector.fontaineTheta S p.val) = Ideal.span {ξ}) :
    (Prism.ainf p.val S).ideal = Ideal.span {ξ} :=
  Prism.ainf_ideal.trans hξ

/-- The completed coefficient ring of the comparison, with `p` inverted, is `S[1/p]`. -/
private def genericEquiv {ξ : W}
    (hξ : RingHom.ker (WittVector.fontaineTheta S p.val) = Ideal.span {ξ})
    (X : Type u) [CommRing X] [Algebra S X]
    [IsLocalization.Away (p.val : S) X] :
    let B := W ⧸ (Prism.ainf p.val S).ideal
    let H := AdicCompletion (Ideal.span {(p.val : B)}) B
    Localization.Away (p.val : H) ≃+* X := by
  intro B H
  have := boundedPrism_residue_complete (Prism.ainf p.val S) Prism.isBounded_ainf ⟨ξ, ideal_eq hξ⟩
  let i : H ≃+* S := (AdicCompletion.ofAlgEquiv (Ideal.span {(p.val : B)})).symm.toRingEquiv.trans
    residue
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p.val : H)) _
    (T := Submonoid.powers (p.val : S)) X i (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (map_natCast i p.val))

/-- The mod `p` étale sections of the generic fibre and of the reduced Laurent open agree. -/
private theorem generic_iso {ξ : W}
    (hξ : RingHom.ker (WittVector.fontaineTheta S p.val) = Ideal.span {ξ})
    (X : Type u) [CommRing X] [Algebra S X]
    [IsLocalization.Away (p.val : S) X] :
    Nonempty (value (Spec (CommRingCat.of X)) p.val ≅
      value (Spec (CommRingCat.of (Localization (BaseOpen.orbit p ξ) ⧸
        Ideal.span {(p.val : Localization (BaseOpen.orbit p ξ))}))) p.val) := by
  let P := Prism.ainf p.val S
  let E := Localization (BaseOpen.orbit p ξ)
  have hb : P.IsBounded := Prism.isBounded_ainf
  have hp : Function.Bijective (DeltaRing.frobenius p.val W) :=
    DeltaRing.isPerfect_iff.mp isPerfect_wittVector
  have he : P.ideal = Ideal.span {ξ} := ideal_eq hξ
  let L := BaseOpen.laurent p P hb ξ E
  obtain ⟨t⟩ := value_ringEquiv (genericEquiv hξ X) p.val
  obtain ⟨k⟩ := fixed_iso P hb hp he (CommAlgCat.of (W ⧸ P.ideal) (W ⧸ P.ideal)) inferInstance L
  exact ⟨t.symm ≪≫ k ≪≫ BaseOpen.modPEtaleIso P E L he hb hp⟩

end Prism

section Tilt

/-- Elements dividing each other have the same localizations. -/
private theorem away_of_dvd {R : Type*} [CommRing R] {a b : R} (hab : a ∣ b) (hba : b ∣ a)
    (X : Type*) [CommRing X] [Algebra R X] [h : IsLocalization.Away a X] :
    IsLocalization.Away b X := by
  have ha : IsLocalization (Submonoid.powers a ⊔ Submonoid.powers b) X :=
    (IsLocalization.iff_of_le_of_exists_dvd (S := X) _ _ le_sup_left (by
      intro n hn
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hn
      exact ⟨a ^ i * a ^ j, mul_mem ⟨i, rfl⟩ ⟨j, rfl⟩,
        mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hba j)⟩)).mp h
  exact (IsLocalization.iff_of_le_of_exists_dvd (S := X) _ _ le_sup_right (by
      intro n hn
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hn
      exact ⟨b ^ i * b ^ j, mul_mem ⟨i, rfl⟩ ⟨j, rfl⟩,
        mul_dvd_mul_right (pow_dvd_pow_of_dvd hab i) _⟩)).mpr ha

local notation "π" => Ideal.Quotient.mk (Ideal.span {(p.val : W)})

/-- The reduced Laurent open is the localization of the tilt at the zeroth coordinate of the
generator. -/
private def laurentEquiv (ξ : W) (E : Type u) [CommRing E] [Algebra W E]
    [IsLocalization (BaseOpen.orbit p ξ) E] :
    (E ⧸ Ideal.span {(p.val : E)}) ≃+* Localization.Away (ξ.coeff 0) := by
  let := (Ideal.quotientMap (Ideal.span {(p.val : E)}) (algebraMap W E)
    (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
  have : IsLocalization (Submonoid.powers (π ξ)) (E ⧸ Ideal.span {(p.val : E)}) := by
    rw [← PrismTilt.orbit_mod]
    apply IsLocalization.of_surjective (BaseOpen.orbit p ξ) E π Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (Ideal.span {(p.val : E)})) Ideal.Quotient.mk_surjective rfl
    simp only [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (π ξ)) _
    (T := Submonoid.powers (ξ.coeff 0)) _ WittVector.quotientPEquiv (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (WittVector.quotientPEquiv_mk ξ))

/-- The prime vanishes on every localization of the tilt. -/
public theorem tilt_natCast (ϖ : PreTilt S p.val) :
    (p.val : Localization.Away ϖ) = 0 := by
  rw [← map_natCast (algebraMap (PreTilt S p.val) (Localization.Away ϖ)), CharP.cast_eq_zero,
    map_zero]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. Let `S` be an
integral perfectoid ring, let `X = S[1/p]`, and let `ϖ` in the tilt have sharp associated to `p`.
The derived étale sections with coefficients `ℤ/p` of `Spec X` and of `Spec S♭[1/ϖ]` are
isomorphic. -/
public theorem tilting (X : Type u) [CommRing X] [Algebra S X] [IsLocalization.Away (p.val : S) X]
    (ϖ : PreTilt S p.val) (hϖ : Associated ϖ.untilt (p.val : S)) :
    Nonempty (value (Spec (CommRingCat.of X)) p.val ≅
      value (Spec (CommRingCat.of (Localization.Away ϖ))) p.val) := by
  obtain ⟨ξ, -, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p.val) (A := S)
  have h₀ := IsIntegralPerfectoid.associated_untilt_coeff_zero hξ
  have hs := (IsIntegralPerfectoid.span_singleton_eq_span_singleton_iff_untilt h₀.dvd hϖ.dvd).mpr
    (le_antisymm (Ideal.span_singleton_le_span_singleton.mpr (h₀.trans hϖ.symm).symm.dvd)
      (Ideal.span_singleton_le_span_singleton.mpr (h₀.trans hϖ.symm).dvd))
  have : IsLocalization.Away ϖ (Localization.Away (ξ.coeff 0)) :=
    away_of_dvd (Ideal.span_singleton_le_span_singleton.mp hs.ge)
      (Ideal.span_singleton_le_span_singleton.mp hs.le) _
  let e := (IsLocalization.algEquiv (Submonoid.powers ϖ) (Localization.Away (ξ.coeff 0))
    (Localization.Away ϖ)).toRingEquiv
  obtain ⟨a⟩ := generic_iso hξ X
  obtain ⟨b⟩ := value_ringEquiv
    ((laurentEquiv ξ (Localization (BaseOpen.orbit p ξ))).trans e) p.val
  exact ⟨a ≪≫ b⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9. The Artin–Schreier fibre on `S♭[1/ϖ]`:
the additive group of the ring in degrees `0` and `1`, with differential `x ↦ x - xᵖ`. This is
the fibre of `F - 1` up to the sign of the differential. -/
@[expose] public def tiltFibre (ϖ : PreTilt S p.val) : CochainComplex AddCommGrpCat.{u} ℤ :=
  (CochainComplex.mappingCone ((CochainComplex.singleFunctor _ 0).map
    (oneSubFrobenius (Localization.Away ϖ) p.property (tilt_natCast ϖ))))⟦(-1 : ℤ)⟧

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. For an integral
perfectoid ring `S`, the derived étale sections of `Spec S[1/p]` with coefficients `ℤ/p` are the
fibre of `1 - F` on `S♭[1/ϖ]`. -/
public theorem artinSchreier_tilt (X : Type u) [CommRing X] [Algebra S X]
    [IsLocalization.Away (p.val : S) X] (ϖ : PreTilt S p.val)
    (hϖ : Associated ϖ.untilt (p.val : S)) :
    Nonempty (value (Spec (CommRingCat.of X)) p.val ≅ FiniteFixed.lift.{u}.obj (tiltFibre ϖ)) := by
  obtain ⟨a⟩ := tilting X ϖ hϖ
  let Y := Spec (CommRingCat.of (Localization.Away ϖ))
  let I := coefficientResolution Y p.val
  let t := identityTerminal Y
  exact ⟨a ≪≫ (modelIso I t).symm ≪≫
    affineUliftIso (Localization.Away ϖ) p.property (tilt_natCast ϖ) I _ t⟩

end Tilt
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
