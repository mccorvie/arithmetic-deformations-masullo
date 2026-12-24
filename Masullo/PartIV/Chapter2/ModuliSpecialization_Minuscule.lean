module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
import Masullo.PartIV.Chapter2.ModuliSpecialization_Minuscule_Imports

/-! Complete IV.2.8.2.1, p. 437. To construct local adapted bases, cover the
test by a product of complete algebraically closed valuation cells. Geometric
bounds detect parameter divisibility in the period ring over this product.
Smith reduction on the residue rings gives the required rows, and regularity
of the parameter and the determinant recover the integral comparison. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open TauCeti
open CategoryTheory
open scoped Matrix
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

section

variable {p : ℕ} [Fact p.Prime]

local notation "L[" A "]" => Localization.Away (p : WittVector p (PreTilt A p))
local notation "ι[" A "]" => algebraMap (WittVector p (PreTilt A p)) L[A]
local notation "I[" g "]" => Ideal.span {g}
local notation "J[" A "," g "]" => Ideal.map ι[A] I[g]
local notation "B[" A "," g "]" => AdicCompletion J[A,g] L[A]
local notation "incP[" A "," g "]" => RingHom.comp (algebraMap L[A] B[A,g]) ι[A]

private def nativeIso (Z : LegTest p) : B[Z.O,Z.ξ] ≃+* Z.R :=
  Z.completion.choose

private theorem nativeIso_inc (Z : LegTest p) (x : WittVector p (PreTilt Z.O p)) :
    nativeIso Z (incP[Z.O,Z.ξ] x) = Z.inc x :=
  Z.completion.choose_spec x

private def pMap {R S : Type} [CommRing R] [CommRing S] (p : ℕ) (f : R →+* S) :
    Localization.Away (p : R) →+* Localization.Away (p : S) :=
  IsLocalization.map (M := Submonoid.powers (p : R)) (T := Submonoid.powers (p : S))
    _ f (Submonoid.powers_le.mpr (by rw [Submonoid.mem_comap, map_natCast]; exact Submonoid.mem_powers _))

private theorem pMap_apply {R S : Type} [CommRing R] [CommRing S] (p : ℕ)
    (f : R →+* S) (x : R) : pMap p f (algebraMap R _ x) = algebraMap S _ (f x) :=
  IsLocalization.map_eq _ x

private theorem localizedTheta_ker (Z : LegTest p) :
    RingHom.ker (pMap p (WittVector.fontaineTheta Z.O p)) = J[Z.O,Z.ξ] := by
  rw [pMap, IsLocalization.ker_map _ _ (by rw [Submonoid.map_powers, map_natCast]),
    Z.kernel]

private theorem localizedTheta_surj (Z : LegTest p) :
    Function.Surjective (pMap p (WittVector.fontaineTheta Z.O p)) := by
  intro x
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (p : Z.O)) x
  obtain ⟨b, rfl⟩ := Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := Z.O) a
  refine ⟨IsLocalization.mk' L[Z.O] b (⟨(p : WittVector p (PreTilt Z.O p)) ^ n, n, rfl⟩ :
    Submonoid.powers (p : WittVector p (PreTilt Z.O p))), ?_⟩
  rw [pMap, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simp only [map_pow, map_natCast]

private def completedResidue (Z : LegTest p) : B[Z.O,Z.ξ] →+* Localization.Away (p : Z.O) :=
  ((pMap p (WittVector.fontaineTheta Z.O p)).kerLift.comp
    (Ideal.quotEquivOfEq (localizedTheta_ker Z).symm).toRingHom).comp
      (AdicCompletion.evalOneₐ J[Z.O,Z.ξ]).toRingHom

private theorem completedResidue_ker (Z : LegTest p) :
    RingHom.ker (completedResidue Z) = Ideal.span {incP[Z.O,Z.ξ] Z.ξ} := by
  have hi : J[Z.O,Z.ξ] = Ideal.span {ι[Z.O] Z.ξ} := by
    rw [Ideal.map_span, Set.image_singleton]
  have fg : J[Z.O,Z.ξ].FG := hi.symm ▸ Submodule.fg_span_singleton _
  have he : Function.Injective (((pMap p (WittVector.fontaineTheta Z.O p)).kerLift.comp
      (Ideal.quotEquivOfEq (localizedTheta_ker Z).symm).toRingHom)) :=
    (RingHom.kerLift_injective _).comp (Ideal.quotEquivOfEq _).injective
  rw [completedResidue, RingHom.ker_comp_of_injective _ he,
    AdicCompletion.ker_evalOneₐ_eq_map _ fg]
  simp only [Ideal.map_span, Set.image_singleton, RingHom.comp_apply]


private def nativeResidue (Z : LegTest p) : Z.R →+* Localization.Away (p : Z.O) :=
  (completedResidue Z).comp (nativeIso Z).symm.toRingHom

private theorem nativeResidue_surjective (Z : LegTest p) : Function.Surjective (nativeResidue Z) := by
  have hs : Function.Surjective
      (pMap p (WittVector.fontaineTheta Z.O p)).kerLift := by
    intro y
    obtain ⟨x, rfl⟩ := localizedTheta_surj Z y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact (hs.comp ((Ideal.quotEquivOfEq _).surjective.comp
    (AdicCompletion.evalOneₐ_surjective _))).comp (nativeIso Z).symm.surjective

private theorem nativeResidue_ker (Z : LegTest p) :
    RingHom.ker (nativeResidue Z) = Ideal.span {Z.inc Z.ξ} := by
  rw [nativeResidue, ← RingHom.comap_ker, completedResidue_ker]
  refine (Ideal.comap_symm (I := Ideal.span {incP[Z.O,Z.ξ] Z.ξ}) (nativeIso Z)).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x => Ideal.span {x}) (nativeIso_inc Z Z.ξ)

private theorem completedResidue_of (Z : LegTest p) (x : L[Z.O]) :
    completedResidue Z (algebraMap L[Z.O] B[Z.O,Z.ξ] x) =
      pMap p (WittVector.fontaineTheta Z.O p) x := by
  simp only [completedResidue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalOneₐ_of, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.quotEquivOfEq_mk, RingHom.kerLift_mk]

private theorem nativeResidue_inc (Z : LegTest p) (x : WittVector p (PreTilt Z.O p)) :
    nativeResidue Z (Z.inc x) = algebraMap Z.O (Localization.Away (p : Z.O))
      (WittVector.fontaineTheta Z.O p x) := by
  rw [← nativeIso_inc Z x, nativeResidue, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.symm_apply_apply]
  exact (completedResidue_of Z (ι[Z.O] x)).trans (pMap_apply p _ x)

private theorem periodHom_ext {T : Type} [CommRing T] (Z : LegTest p)
    (g h : Z.R →+* T) (hg : g (Z.inc Z.ξ) = 0) (hh : h (Z.inc Z.ξ) = 0)
    (he : ∀ a, g (Z.inc a) = h (Z.inc a)) : g = h := by
  let e := nativeIso Z
  have hI : J[Z.O,Z.ξ] = I[ι[Z.O] Z.ξ] := by rw [Ideal.map_span, Set.image_singleton]
  have fg : J[Z.O,Z.ξ].FG := hI.symm ▸ Submodule.fg_span_singleton _
  have hl (k : Z.R →+* T) (hk : k (Z.inc Z.ξ) = 0) :
      J[Z.O,Z.ξ].map (algebraMap L[Z.O] B[Z.O,Z.ξ]) ≤
        (⊥ : Ideal T).comap (k.comp e.toRingHom) := by
    simp only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.mem_bot]
    exact (congrArg k (nativeIso_inc Z Z.ξ)).trans hk
  have eq : g.comp e.toRingHom = h.comp e.toRingHom := by
    apply AdicCompletion.ringHom_ext fg (hl g hg) (hl h hh)
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt Z.O p)))
    exact RingHom.ext fun a => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact (congrArg g (nativeIso_inc Z a)).trans ((he a).trans
        (congrArg h (nativeIso_inc Z a)).symm)
  exact RingHom.ext fun a => by
    obtain ⟨b, rfl⟩ := e.surjective a
    exact RingHom.congr_fun eq b

private theorem residueNatural {Z W : LegTest p} (f : LegMap W Z) :
    (nativeResidue W).comp f.dR = (pMap p f.plus).comp (nativeResidue Z) := by
  have hz : WittVector.fontaineTheta Z.O p Z.ξ = 0 :=
    RingHom.mem_ker.mp (Z.kernel.symm ▸ Ideal.mem_span_singleton_self _)
  have hw (a : WittVector p (PreTilt Z.O p)) :
      nativeResidue W (f.dR (Z.inc a)) =
        pMap p f.plus (nativeResidue Z (Z.inc a)) := by
    rw [show f.dR (Z.inc a) = W.inc (WittVector.map (PreTilt.map p f.plus) a) from
      RingHom.congr_fun f.witt a, nativeResidue_inc, nativeResidue_inc, pMap_apply,
      WittVector.theta_natural]
  apply periodHom_ext Z
  · exact (hw Z.ξ).trans (by rw [nativeResidue_inc, hz, map_zero, map_zero])
  · simp only [RingHom.comp_apply, nativeResidue_inc, hz, map_zero]
  · exact hw

variable {A : Type} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A]
    [Fact (¬ IsUnit (p : A))] [IsAdicComplete (Ideal.span {(p : A)}) A]

private theorem nativeCompleteRegular {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = I[ξ]) :
    IsAdicComplete (I[incP[A,ξ] ξ]) B[A,ξ] ∧ IsRegular (incP[A,ξ] ξ) := by
  let t := ι[A] ξ
  have hreg : IsRegular t := isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : WittVector p (PreTilt A p))) L[A]
      (Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ))
  have hI : J[A,ξ] = I[t] := by rw [Ideal.map_span, Set.image_singleton]
  have hc : IsAdicComplete (J[A,ξ].map (algebraMap L[A] B[A,ξ])) B[A,ξ] :=
    AdicCompletion.isAdicComplete_self _ (hI.symm ▸ Submodule.fg_span_singleton _)
  refine ⟨?_, ?_⟩
  · simpa only [hI, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, t] using hc
  · change IsRegular (algebraMap L[A] B[A,ξ] t)
    rw [hI]
    exact hreg.adicCompletion

local notation "φ[" f "]" => WittVector.map (PreTilt.map p f)
local notation "ξ[" x "," f "]" => φ[f] x

private def transferPeriod (Z : LegTest p) (f : Z.O →+* A) :
    Z.R →+* B[A,ξ[Z.ξ,f]] := by
  have := (nativeCompleteRegular (WittVector.ker_fontaineTheta_eq_span_map f Z.kernel)).1
  let g := (algebraMap L[A] B[A,ξ[Z.ξ,f]]).comp (pMap p φ[f])
  have hg : J[Z.O,Z.ξ].map g ≤ I[incP[A,ξ[Z.ξ,f]] ξ[Z.ξ,f]] := by
    simp only [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, g, pMap_apply]
    exact le_rfl
  exact (AdicCompletion.liftOfComplete g hg).comp (nativeIso Z).symm.toRingHom

private theorem transferPeriod_inc (Z : LegTest p) (f : Z.O →+* A)
    (x : WittVector p (PreTilt Z.O p)) :
    transferPeriod Z f (Z.inc x) = incP[A,ξ[Z.ξ,f]] (φ[f] x) := by
  rw [← nativeIso_inc Z x]
  simp only [transferPeriod, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, AdicCompletion.liftOfComplete_algebraMap, pMap_apply]

private def pullTest (Z : LegTest p) (f : Z.O →+* A)
    (hclosed : IsIntegrallyClosedIn A (Localization.Away (p : A))) (hp : IsRegular (p : A)) :
    LegTest p where
  O := A
  closed := hclosed
  regular := hp
  residue := (PreTilt.map p f).comp Z.residue
  ξ := WittVector.map (PreTilt.map p f) Z.ξ
  kernel := WittVector.ker_fontaineTheta_eq_span_map f Z.kernel
  R := B[A,ξ[Z.ξ,f]]
  inc := incP[A,ξ[Z.ξ,f]]
  completion := ⟨RingEquiv.refl _, fun _ => rfl⟩
  separated := (nativeCompleteRegular (WittVector.ker_fontaineTheta_eq_span_map f Z.kernel)).1
  parameter := (nativeCompleteRegular (WittVector.ker_fontaineTheta_eq_span_map f Z.kernel)).2
  K := Localization.Away (incP[A,ξ[Z.ξ,f]] (WittVector.map (PreTilt.map p f) Z.ξ))
  unram := (transferPeriod Z f).comp Z.unram
  unram_witt x := by
    rw [RingHom.comp_apply, Z.unram_witt, transferPeriod_inc, WittVector.map_comp,
      RingHom.comp_apply]
    rfl
  zp := (transferPeriod Z f).comp Z.zp
  integral x := by
    obtain ⟨t, ht, hφ, h⟩ := Z.integral x
    refine ⟨WittVector.map (PreTilt.map p f) t, ?_, ?_, fun m => ?_⟩
    · exact (transferPeriod_inc Z f t).symm.trans (congrArg (transferPeriod Z f) ht)
    · exact (WittVector.map_frobenius (PreTilt.map p f) t).symm.trans (congrArg φ[f] hφ)
    · obtain ⟨a, ha, hb⟩ := h m
      have hd := map_dvd (WittVector.map (PreTilt.map p f)) hb
      exact ⟨a, ha, by simpa only [map_pow, map_natCast, map_sub] using hd⟩

private theorem transferUnit (Z : LegTest p) (f : Z.O →+* A) :
    IsUnit (((algebraMap B[A,ξ[Z.ξ,f]] (Localization.Away (incP[A,ξ[Z.ξ,f]] ξ[Z.ξ,f]))).comp
      (transferPeriod Z f)) (Z.inc Z.ξ)) := by
  have he := congrArg (algebraMap B[A,ξ[Z.ξ,f]]
    (Localization.Away (incP[A,ξ[Z.ξ,f]] ξ[Z.ξ,f]))) (transferPeriod_inc Z f Z.ξ)
  exact he.symm ▸ IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (incP[A,ξ[Z.ξ,f]] ξ[Z.ξ,f])) (incP[A,ξ[Z.ξ,f]] ξ[Z.ξ,f])

private def legMapOfPeriod {Z T : LegTest p} (f : Z.O →+* T.O) (g : Z.R →+* T.R)
    (hb : (PreTilt.map p f).comp Z.residue = T.residue)
    (hw : g.comp Z.inc = T.inc.comp (WittVector.map (PreTilt.map p f)))
    (hc : g.comp Z.unram = T.unram) (hi : g.comp Z.zp = T.zp)
    (hu : IsUnit (((algebraMap T.R T.K).comp g) (Z.inc Z.ξ))) : LegMap T Z where
  plus := f
  base := hb
  dR := g
  witt := hw
  constants := hc
  integral := hi
  punct := IsLocalization.Away.lift (Z.inc Z.ξ) hu
  square := RingHom.ext (IsLocalization.Away.lift_eq _ hu)

private def pullTestMap (Z : LegTest p) (f : Z.O →+* A)
    (hclosed : IsIntegrallyClosedIn A (Localization.Away (p : A))) (hp : IsRegular (p : A)) :
    LegMap (pullTest Z f hclosed hp) Z :=
  legMapOfPeriod f (transferPeriod Z f) rfl (RingHom.ext (transferPeriod_inc Z f))
    rfl rfl (transferUnit Z f)

end


section

variable {p : ℕ} [Fact p.Prime]

private theorem valuationSubring_dvd {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (a b : v.valuationSubring) :
    v a.val ≤ v b.val ↔ b ∣ a := by
  rw [(v.isEquiv_valuation_valuationSubring) a.val b.val, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, Subtype.ext (hc.symm.trans (mul_comm _ _))⟩,
    fun ⟨c, hc⟩ => ⟨c, (mul_comm _ _).trans (congrArg Subtype.val hc).symm⟩⟩

private theorem localMap_dvd {A W : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing W] [IsDomain W] (f : A →+* W) [IsLocalHom f] (hf : Function.Injective f)
    (a b : A) : f a ∣ f b ↔ a ∣ b := by
  refine ⟨fun hd => ?_, map_dvd f⟩
  rcases ValuationRing.dvd_total a b with h | ⟨c, hc⟩
  · exact h
  by_cases hb : b = 0
  · rw [hb]
    exact dvd_zero _
  obtain ⟨d, hd⟩ := hd
  have he := hd
  rw [hc, map_mul, mul_assoc] at he
  have hunit : IsUnit (f c) := by
    have hb' : f b ≠ 0 := fun h => hb (hf (h.trans (map_zero f).symm))
    exact isUnit_iff_exists_inv.mpr ⟨d, mul_left_cancel₀ hb' (by simpa only [mul_one] using he.symm)⟩
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit f c hunit
  exact ⟨u⁻¹.val, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩

-- Extend the original valuation by a local map from its valuation subring.
-- The powers of p are cofinal, so the local map is injective and reflects divisibility.
private theorem cellAtValuation {Z : LegTest p} (x : LegValuation Z) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsCell p W) (f : Z.O →+* W),
      ∀ a b, x.val a ≤ x.val b ↔ f b ∣ f a := by
  let P := x.val.supp
  let v := x.val.residueFieldValuation (𝔭 := P) rfl
  let A := v.valuationSubring
  let f : Z.O →+* A := (algebraMap Z.O P.ResidueField).codRestrict A.toSubring
    (fun a => (v.mem_valuationSubring_iff _).mpr ((x.val.residueFieldValuation_algebraMap rfl a).trans_le (x.bounded a)))
  have hf (a : Z.O) : v (f a).val = x.val a := x.val.residueFieldValuation_algebraMap rfl a
  have hp : (p : A) ≠ 0 := by
    intro h
    have he := hf (p : Z.O)
    rw [map_natCast f, h, ZeroMemClass.coe_zero, map_zero] at he
    exact x.analytic he.symm
  have hpval : x.val (p : Z.O) < 1 := by
    obtain ⟨m, hm⟩ := x.continuous 1 one_ne_zero
    exact lt_of_not_ge fun h => (not_lt_of_ge (one_le_pow₀ h)) hm
  have hpunit : ¬IsUnit (p : A) := by
    intro hu
    have hval : v (p : A).val = 1 := by
      apply (v.isEquiv_valuation_valuationSubring).eq_one_iff_eq_one.mpr
      exact (A.valuation_eq_one_iff _).mp hu
    have he := hf (p : Z.O)
    rw [map_natCast f, hval] at he
    exact hpval.ne he.symm
  obtain ⟨W, _, _, _, _, y, hcomplete, hne, hlocal⟩ :=
    TauCeti.exists_isAdicComplete_of_isLocalRing (isRegular_iff_ne_zero.mpr hp) hpunit
  have hcell : IsCell p W :=
    { toIsAdicComplete := by rwa [map_natCast] at hcomplete
      p_ne_zero := by rwa [map_natCast] at hne }
  have hinj : Function.Injective y := by
    apply (RingHom.injective_iff_ker_eq_bot y).mpr
    apply bot_unique
    intro a ha
    rw [Ideal.mem_bot]
    by_contra hne'
    have hv : v a.val ≠ 0 := by
      exact (map_ne_zero v).mpr (fun hc => hne' (Subtype.ext hc))
    obtain ⟨m, hm⟩ := x.continuous (v a.val) hv
    have hd : a ∣ (p : A) ^ m := by
      apply (valuationSubring_dvd v _ _).mp
      rw [show ((p : A) ^ m).val = (p : A).val ^ m from rfl]
      have he := hf (p : Z.O)
      rw [map_natCast f] at he
      rw [map_pow, he]
      exact hm.le
    obtain ⟨b, hb⟩ := map_dvd y hd
    rw [RingHom.mem_ker.mp ha, zero_mul, map_pow] at hb
    exact pow_ne_zero _ hne hb
  refine ⟨W, inferInstance, hcell, y.comp f, fun a b => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, localMap_dvd y hinj,
    ← valuationSubring_dvd v, hf, hf]

private theorem geoCell {W : Type} [CommRing W] [IsCell p W] :
    let := IsCell.toIsDomain (p := p) (V := W)
    let := IsCell.toValuationRing (p := p) (V := W)
    let := IsCell.toIsAdicComplete (p := p) (V := W)
    IsAlgClosed (FractionRing W) ∧ ∀ x : FractionRing W, ∃ (m : ℕ) (a : W),
      (p : FractionRing W) ^ m * x = algebraMap W (FractionRing W) a := by
  let := IsCell.toIsDomain (p := p) (V := W)
  let := IsCell.toValuationRing (p := p) (V := W)
  let := IsCell.toIsAdicComplete (p := p) (V := W)
  let := IsCell.toIsAbsolutelyIntegrallyClosed (p := p) (V := W)
  have : IsLocalization.Away (p : W) (FractionRing W) :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing (IsCell.p_ne_zero (p := p)) _
  refine ⟨?_, fun x => ?_⟩
  · exact IsAbsolutelyIntegrallyClosed.isAlgClosed_fractionRing
  · obtain ⟨m, a, h⟩ := IsLocalization.Away.surj (p : W) x
    exact ⟨m, a, by simpa only [map_natCast, mul_comm] using h⟩


private theorem cellClosed {W : Type} [CommRing W] [IsCell p W] :
    IsIntegrallyClosedIn W (Localization.Away (p : W)) := by
  let : IsDomain W := IsCell.toIsDomain (p := p)
  let : ValuationRing W := IsCell.toValuationRing (p := p)
  let : IsAdicComplete (Ideal.span {(p : W)}) W := IsCell.toIsAdicComplete (p := p)
  let : IsLocalization.Away (p : W) (FractionRing W) :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing (IsCell.p_ne_zero (p := p)) _
  let : IsFractionRing W (Localization.Away (p : W)) :=
    IsLocalization.isLocalization_of_algEquiv _ (IsLocalization.algEquiv (Submonoid.powers (p : W))
      (FractionRing W) (Localization.Away (p : W)))
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp inferInstance

private theorem cellValuationCofinal {W : Type} [CommRing W] [IsDomain W] [ValuationRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] (hp : (p : W) ≠ 0) (hu : ¬IsUnit (p : W)) :
    ∀ γ : ValuationRing.ValueGroup W (FractionRing W), γ ≠ 0 →
      ∃ m : ℕ, (ValuationRing.valuation W (FractionRing W) (algebraMap W (FractionRing W) p)) ^ m < γ := by
  let K := FractionRing W
  let q := algebraMap W K
  let v := ValuationRing.valuation W K
  have hv := ValuationRing.integers W K
  have hpv : v (q p) < 1 := by
    have h : ¬ v (q p) = 1 := by
      intro he
      exact hu ((hv.isUnit_iff_valuation_eq_one (x := (p : W))).mpr he)
    exact lt_of_le_of_ne (hv.map_le_one _) h
  intro γ hγ
  obtain ⟨x, rfl⟩ := Quotient.exists_rep γ
  change ∃ m : ℕ, v (q p) ^ m < v x
  let : IsLocalization.Away (p : W) K :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : W) x
  have ha' : a ≠ 0 := by
    intro he
    have hq : q (p : W) ≠ 0 := by
      exact fun h => hp (IsFractionRing.injective W K (h.trans (map_zero q).symm))
    rw [he, map_zero, mul_eq_zero] at ha
    exact ha.elim (fun h => hγ (show v x = 0 by rw [h, map_zero]))
      (pow_ne_zero _ hq)
  obtain ⟨r, hr⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := (p : W)) ha'
  have hvle : v (q p) ^ r ≤ v (q a) := by
    rw [← map_pow, ← map_pow]
    exact hv.le_iff_dvd.mpr hr
  have hax : v (q a) = v x * v (q p) ^ m := by
    rw [← ha, map_mul, map_pow]
  have hle : v (q a) ≤ v x := by
    rw [hax]
    exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hpv.le)
  have hz : v (q p) ≠ 0 := (map_ne_zero v).mpr (fun h =>
    hp (IsFractionRing.injective W K (h.trans (map_zero q).symm)))
  refine ⟨r + 1, lt_of_lt_of_le ?_ (hvle.trans hle)⟩
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (pos_iff_ne_zero.mpr hz) _) hpv

private def cellValuation (Z : LegTest p) (h : IsCell p Z.O) : LegValuation Z := by
  let : IsCell p Z.O := h
  let : IsDomain Z.O := IsCell.toIsDomain (p := p)
  let : ValuationRing Z.O := IsCell.toValuationRing (p := p)
  let v := ValuationRing.valuation Z.O (FractionRing Z.O)
  let q := algebraMap Z.O (FractionRing Z.O)
  exact
    { Γ := ValuationRing.ValueGroup Z.O (FractionRing Z.O)
      val := v.comap q
      bounded := (ValuationRing.integers Z.O _).map_le_one
      analytic := (map_ne_zero v).mpr (fun he => IsCell.p_ne_zero (p := p)
        (IsFractionRing.injective Z.O _ (he.trans (map_zero q).symm)))
      continuous := cellValuationCofinal (IsCell.p_ne_zero (p := p)) (IsCell.not_isUnit_p (p := p)) }

private theorem cellValuation_dvd {Z : LegTest p} (h : IsCell p Z.O) (a b : Z.O) :
    (cellValuation Z h).val a ≤ (cellValuation Z h).val b ↔ b ∣ a := by
  let : IsDomain Z.O := IsCell.toIsDomain (p := p) (V := Z.O)
  let : ValuationRing Z.O := IsCell.toValuationRing (p := p) (V := Z.O)
  exact (ValuationRing.integers Z.O (FractionRing Z.O)).le_iff_dvd



-- Use quotient cells of one polynomial ring to keep the product index in Type.
-- Their solution-closed maps reflect the divisibility relations of the valuations.
private theorem cellProductCover (Z : LegTest p) (hne : Nonempty (LegValuation Z)) :
    ∃ c : PadicTest p Z.O, ∀ x : LegValuation Z, ∃ i : c.Index, ∀ a b,
      x.val a ≤ x.val b ↔ c.structureMap b i ∣ c.structureMap a i := by
  obtain ⟨x⟩ := hne
  obtain ⟨W, _, _, f, _⟩ := cellAtValuation x
  have hne' := PadicTest.nonempty_coveringCellIndex_of_ringHom (p := p) f
  let c : PadicTest p Z.O :=
    { Index := PadicTest.CoveringCellIndex p Z.O
      Cell i := MvPolynomial (TestRing.SolutionName Z.O) Z.O ⧸ i.val
      nonempty := hne'
      isCell i := i.property
      structureMap := PadicTest.coveringRingHom p Z.O }
  refine ⟨c, fun x => ?_⟩
  obtain ⟨T, _, _, g, hg⟩ := cellAtValuation x
  obtain ⟨k, hk, hc⟩ := TestRing.exists_isSolutionClosed g
  let i : c.Index := ⟨RingHom.ker k, hc.isCell (p := p)⟩
  refine ⟨i, fun a b => ?_⟩
  have he (a : Z.O) : k.kerLift (c.structureMap a i) = g a := by
    change k.kerLift (PadicTest.coveringRingHom p Z.O a ⟨RingHom.ker k, hc.isCell (p := p)⟩) = _
    rw [PadicTest.coveringRingHom_apply, RingHom.kerLift_mk]
    exact RingHom.congr_fun hk a
  rw [hg, ← he, ← he]
  exact hc.map_dvd_iff

private theorem productGeneric_zero {R : Type} [CommRing R] (c : PadicTest p R)
    (x : Localization.Away (p : c.ProdRing))
    (h : ∀ i, Localization.awayNatCastMap p (Pi.evalRingHom c.Cell i) x = 0) : x = 0 := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (p : c.ProdRing)) x
  have ha (i : c.Index) : a i = 0 := by
    let q := Localization.awayNatCastMap p (Pi.evalRingHom c.Cell i)
    have he := congrArg q (IsLocalization.mk'_spec (Localization.Away (p : c.ProdRing)) a s)
    rw [map_mul, h i, zero_mul, Localization.awayNatCastMap_algebraMap] at he
    have : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
    have hinj : Function.Injective (algebraMap (c.Cell i) (Localization.Away (p : c.Cell i))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (IsCell.p_ne_zero (p := p)))
    exact hinj (he.symm.trans (map_zero _).symm)
  have : a = 0 := funext ha
  rw [this, IsLocalization.mk'_zero]

private theorem productClosed {R : Type} [CommRing R] (c : PadicTest p R) :
    IsIntegrallyClosedIn c.ProdRing (Localization.Away (p : c.ProdRing)) := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨IsLocalization.injective _ (Submonoid.powers_le.mpr c.natCast_mem_nonZeroDivisors_prodRing), ?_⟩
  intro x hx
  let f (i : c.Index) := Localization.awayNatCastMap p (Pi.evalRingHom c.Cell i)
  have hi (i : c.Index) : IsIntegral (c.Cell i) (f i x) := by
    apply IsIntegral.map_of_comp_eq (Pi.evalRingHom c.Cell i) (f i) _ hx
    exact RingHom.ext fun a => (Localization.awayNatCastMap_algebraMap p (Pi.evalRingHom c.Cell i) a).symm
  have he (i : c.Index) : ∃ a : c.Cell i, algebraMap (c.Cell i) _ a = f i x :=
    ((isIntegrallyClosedIn_iff).mp (cellClosed (p := p) (W := c.Cell i))).2 (hi i)
  choose a ha using he
  refine ⟨a, sub_eq_zero.mp (productGeneric_zero c _ fun i => ?_)⟩
  rw [map_sub, Localization.awayNatCastMap_algebraMap, Pi.evalRingHom_apply, ha, sub_self]


end

section

variable {n : ℕ}

private theorem valuationRowReduction {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (A : Matrix (Fin n) (Fin n) R) (a : Fin n → ℤ)
    (h : (A.map (algebraMap R (FractionRing R))).rank = Fintype.card {i // a i = 0}) :
    ∃ U : GL (Fin n) R, ∀ i j, a i ≠ 0 → (U.val * A) i j = 0 := by
  classical
  let q := algebraMap R (FractionRing R)
  obtain ⟨L, Q, d, hL, hQ, _, hD⟩ := Matrix.exists_smith_normal_form_of_preValuationRing A
  let V := GeneralLinearGroup.mk'' Q hQ
  have hL' : IsUnit (L.map q).det := by
    change IsUnit (q.mapMatrix L).det
    rw [← RingHom.map_det]
    exact hL.map q
  have hQ' : IsUnit (Q.map q).det := by
    change IsUnit (q.mapMatrix Q).det
    rw [← RingHom.map_det]
    exact hQ.map q
  have hr := congrArg (fun B : Matrix (Fin n) (Fin n) R => (B.map q).rank) hD
  simp only [Matrix.map_mul, Matrix.diagonal_map (map_zero q)] at hr
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL',
    h, Matrix.rank_diagonal] at hr
  have he : Fintype.card {i // a i = 0} = Fintype.card {i // d i ≠ 0} :=
    hr.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      not_congr ((IsFractionRing.injective R _).eq_iff' (map_zero q))))
  let e : {i // a i = 0} ≃ {i // d i ≠ 0} := Fintype.equivOfCardEq he
  let σ := e.extendSubtype
  have hd (i : Fin n) (hi : a i ≠ 0) : d (σ i) = 0 := not_not.mp (e.extendSubtype_not_mem i hi)
  have hu : IsUnit (L.submatrix σ id).det := by
    rw [Matrix.det_permute]
    exact (IsUnit.map (Int.castRingHom R) (Equiv.Perm.sign σ).isUnit).mul hL
  refine ⟨GeneralLinearGroup.mk'' (L.submatrix σ id) hu, fun i j hi => ?_⟩
  have hLV : L * A = Matrix.diagonal d * V⁻¹.val := by
    rw [← hD, Matrix.mul_assoc, show Q * V⁻¹.val = 1 from V.mul_inv, Matrix.mul_one]
  change ((L * A) (σ i) j) = 0
  rw [hLV, Matrix.diagonal_mul, hd i hi, zero_mul]

end


section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private def cellFractionEquiv (c : PadicTest p R) (i : c.Index) :
    Localization.Away (p : c.Cell i) ≃+* FractionRing (c.Cell i) := by
  let : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  let : ValuationRing (c.Cell i) := IsCell.toValuationRing (p := p)
  let : IsAdicComplete (Ideal.span {(p : c.Cell i)}) (c.Cell i) :=
    IsCell.toIsAdicComplete (p := p)
  let : IsLocalization.Away (p : c.Cell i) (FractionRing (c.Cell i)) :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing (IsCell.p_ne_zero (p := p)) _
  exact (IsLocalization.algEquiv (Submonoid.powers (p : c.Cell i)) _ _).toRingEquiv

private theorem cellFractionEquiv_apply (c : PadicTest p R) (i : c.Index) (a : c.Cell i) :
    cellFractionEquiv c i (algebraMap _ _ a) = algebraMap _ _ a := by
  exact AlgEquiv.commutes _ a

private def cellEval (c : PadicTest p R) (i : c.Index) : Localization.Away (p : c.ProdRing) →+* FractionRing (c.Cell i) :=
  (cellFractionEquiv c i).toRingHom.comp (Localization.awayNatCastMap p (Pi.evalRingHom c.Cell i))

private theorem cellEval_apply (c : PadicTest p R) (i : c.Index) (a : c.ProdRing) :
    cellEval c i (algebraMap _ _ a) = algebraMap _ _ (a i) := by
  rw [cellEval, RingHom.comp_apply, Localization.awayNatCastMap_algebraMap]
  exact cellFractionEquiv_apply c i (a i)

private theorem cellEval_zero (c : PadicTest p R) (x : Localization.Away (p : c.ProdRing))
    (h : ∀ i, cellEval c i x = 0) : x = 0 :=
  productGeneric_zero c x fun i => (cellFractionEquiv c i).injective ((h i).trans
    (map_zero (cellFractionEquiv c i)).symm)

private theorem productRowReduction {n : ℕ} (c : PadicTest p R)
    (M : Matrix (Fin n) (Fin n) (Localization.Away (p : c.ProdRing))) (a : Fin n → ℤ)
    (h : ∀ i, (M.map (cellEval c i)).rank = Fintype.card {j // a j = 0}) :
    ∃ U : GL (Fin n) (Localization.Away (p : c.ProdRing)),
      ∀ i j, a i ≠ 0 → (U.val * M) i j = 0 := by
  let q := algebraMap c.ProdRing (Localization.Away (p : c.ProdRing))
  obtain ⟨b, A, hA⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul
    (Submonoid.powers (p : c.ProdRing)) M
  have hA' : A.map q = (q b.val) • M := by
    rw [hA]
    ext i j
    simp only [Matrix.smul_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, q]
  have hcell (k : c.Index) : ∃ U : GL (Fin n) (c.Cell k), ∀ i j, a i ≠ 0 →
      (U.val * A.map (Pi.evalRingHom c.Cell k)) i j = 0 := by
    let : IsDomain (c.Cell k) := IsCell.toIsDomain (p := p)
    let : ValuationRing (c.Cell k) := IsCell.toValuationRing (p := p)
    have he : (A.map (Pi.evalRingHom c.Cell k)).map (algebraMap _ (FractionRing (c.Cell k))) =
        (cellEval c k (q b.val)) • M.map (cellEval c k) := by
      have hm := congrArg (fun X : Matrix (Fin n) (Fin n) _ => X.map (cellEval c k)) hA'
      rw [Matrix.map_smulₛₗ (cellEval c k) (cellEval c k) _ (fun _ => map_mul _ _ _)] at hm
      refine (Matrix.ext fun i j => ?_).trans hm
      exact (cellEval_apply c k (A i j)).symm
    have hu : IsUnit (cellEval c k (q b.val)) := (IsLocalization.map_units _ b).map _
    apply valuationRowReduction _ a
    rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ hu.mem_nonZeroDivisors, h]
  choose U hU using hcell
  let V := (GeneralLinearGroup.piEquiv (n := Fin n) c.Cell).symm U
  have hV (k : c.Index) : V.val.map (Pi.evalRingHom c.Cell k) = (U k).val := rfl
  refine ⟨map q V, fun i j hi => ?_⟩
  apply cellEval_zero c
  intro k
  have hzero : cellEval c k (q ((V.val * A) i j)) = 0 := by
    rw [cellEval_apply]
    change algebraMap (c.Cell k) (FractionRing (c.Cell k))
      (((V.val * A).map (Pi.evalRingHom c.Cell k)) i j) = 0
    rw [Matrix.map_mul, hV, hU k i j hi, map_zero]
  have hsum : (V.val * A).map q = q b.val • ((map q V).val * M) := by
    rw [Matrix.map_mul, hA', Matrix.mul_smul]
    rfl
  have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) _ => X i j) hsum
  change q ((V.val * A) i j) = q b.val * ((map q V).val * M) i j at hentry
  rw [hentry, map_mul] at hzero
  have hu : IsUnit (cellEval c k (q b.val)) := (IsLocalization.map_units _ b).map _
  exact (hu.mul_right_eq_zero.mp hzero)

end

section

variable {p : ℕ} [Fact p.Prime]

private def pullLegValuation {T Z : LegTest p} (f : LegMap T Z) (v : LegValuation T) :
    LegValuation Z where
  Γ := v.Γ
  val := v.val.comap f.plus
  bounded a := v.bounded (f.plus a)
  analytic := by simpa only [Valuation.comap_apply, map_natCast] using v.analytic
  continuous γ h := by simpa only [Valuation.comap_apply, map_natCast] using v.continuous γ h

private theorem pMap_eq_awayNatCastMap {R S : Type} [CommRing R] [CommRing S]
    (p : ℕ) (f : R →+* S) : pMap p f = Localization.awayNatCastMap p f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
  exact RingHom.ext fun a => (pMap_apply p f a).trans
    (Localization.awayNatCastMap_algebraMap p f a).symm

-- The residue maps of the product test and its geometric factors commute with pullback.
private structure ProductLegCover (Z : LegTest p) where
  c : PadicTest p Z.O
  T : LegTest p
  f : LegMap T Z
  covers : ∀ x : LegValuation Z, ∃ y : LegValuation T, x.val.IsEquiv (y.val.comap f.plus)
  W : c.Index → LegTest p
  g : ∀ i, LegMap (W i) T
  geom : ∀ i, (W i).Geometric
  parameter : ∀ i, (g i).dR (T.inc T.ξ) = (W i).inc (W i).ξ
  res : T.R →+* Localization.Away (p : c.ProdRing)
  surj : Function.Surjective res
  ker : RingHom.ker res = Ideal.span {T.inc T.ξ}
  res_i : ∀ i, (W i).R →+* FractionRing (c.Cell i)
  ker_i : ∀ i, RingHom.ker (res_i i) = Ideal.span {(W i).inc (W i).ξ}
  square : ∀ i, (res_i i).comp (g i).dR = (cellEval c i).comp res

private theorem productLegCover_exists (Z : LegTest p) (hne : Nonempty (LegValuation Z)) :
    Nonempty (ProductLegCover Z) := by
  obtain ⟨c, hc⟩ := cellProductCover Z hne
  let : Fact (¬ IsUnit (p : c.ProdRing)) := ⟨fun h =>
    IsCell.not_isUnit_p (p := p) (V := c.Cell c.nonempty.some)
      (by simpa only [map_natCast] using h.map (Pi.evalRingHom c.Cell c.nonempty.some))⟩
  let : ∀ i : c.Index, IsAdicComplete (Ideal.span {(p : c.Cell i)}) (c.Cell i) :=
    fun i => IsCell.toIsAdicComplete (p := p)
  let : IsAdicComplete (Ideal.span {(p : c.ProdRing)}) c.ProdRing := inferInstance
  let : Perfectoid.IsIntegralPerfectoid p c.ProdRing := Perfectoid.isIntegralPerfectoid_pi_iff.mpr inferInstance
  let hp := isRegular_iff_mem_nonZeroDivisors.mpr c.natCast_mem_nonZeroDivisors_prodRing
  let T := pullTest Z c.structureMap (productClosed c) hp
  let f := pullTestMap Z c.structureMap (productClosed c) hp
  let W (i : c.Index) := pullTest T (Pi.evalRingHom c.Cell i : T.O →+* c.Cell i)
    (cellClosed (p := p)) (isRegular_iff_ne_zero.mpr (IsCell.p_ne_zero (p := p)))
  let g (i : c.Index) : LegMap (W i) T :=
    pullTestMap T (Pi.evalRingHom c.Cell i : T.O →+* c.Cell i)
      (cellClosed (p := p)) (isRegular_iff_ne_zero.mpr (IsCell.p_ne_zero (p := p)))
  refine ⟨{
    c := c
    T := T
    f := f
    covers := ?_
    W := W
    g := g
    geom := ?_
    parameter := ?_
    res := nativeResidue T
    surj := nativeResidue_surjective T
    ker := nativeResidue_ker T
    res_i := fun i => (cellFractionEquiv c i).toRingHom.comp (nativeResidue (W i))
    ker_i := ?_
    square := ?_ }⟩
  · intro x
    obtain ⟨i, hi⟩ := hc x
    let y := cellValuation (W i) (c.isCell i)
    refine ⟨pullLegValuation (g i) y, fun a b => ?_⟩
    exact (hi a b).trans (cellValuation_dvd (Z := W i) (c.isCell i) (c.structureMap a i) (c.structureMap b i)).symm
  · intro i
    let : IsCell p (W i).O := c.isCell i
    exact ⟨IsCell.toIsDomain (p := p) (V := (W i).O), IsCell.toValuationRing (p := p),
      geoCell (p := p) (W := (W i).O)⟩
  · intro i
    exact RingHom.congr_fun (g i).witt T.ξ
  · intro i
    exact (RingHom.ker_comp_of_injective _ (cellFractionEquiv c i).injective).trans
      (nativeResidue_ker (W i))
  · intro i
    have he := residueNatural (g i)
    have he' : pMap p (g i).plus = Localization.awayNatCastMap p (Pi.evalRingHom c.Cell i) :=
      pMap_eq_awayNatCastMap p (Pi.evalRingHom c.Cell i)
    exact RingHom.ext fun a => congrArg (cellFractionEquiv c i)
      ((RingHom.congr_fun he a).trans (RingHom.congr_fun he' (nativeResidue T a)))

end

section

variable {p : ℕ} [Fact p.Prime] {Z : LegTest p}
local notation "t[" Z "]" => LegTest.inc Z (LegTest.ξ Z)
local notation "q[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)

private theorem legInj (Z : LegTest p) : Function.Injective q[Z] :=
  IsLocalization.injective Z.K
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp Z.parameter))

private theorem legSquare {Z W : LegTest p} (f : LegMap W Z) (a : Z.R) :
    f.punct (q[Z] a) = q[W] (f.dR a) :=
  RingHom.congr_fun f.square a

-- Divisibility by a parameter power is detected on the factors, by induction using
-- their jointly injective residue maps and cancellation of their regular parameters.
private theorem productDvdPow (E : ProductLegCover Z) (m : ℕ) (a : E.T.R)
    (h : ∀ i, t[E.W i] ^ m ∣ (E.g i).dR a) : t[E.T] ^ m ∣ a := by
  induction m generalizing a with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    have hr : E.res a = 0 := by
      apply cellEval_zero E.c
      intro i
      rw [← RingHom.comp_apply, ← E.square i, RingHom.comp_apply, ← RingHom.mem_ker, E.ker_i i]
      exact Ideal.mem_span_singleton.mpr ((dvd_pow_self _ m.succ_ne_zero).trans (h i))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (E.ker ▸ RingHom.mem_ker.mpr hr)
    have h' (i : E.c.Index) : t[E.W i] ^ m ∣ (E.g i).dR b := by
      obtain ⟨v, hv⟩ := h i
      rw [hb, map_mul, E.parameter i, pow_succ', mul_assoc] at hv
      exact ⟨v, (E.W i).parameter.left hv⟩
    obtain ⟨v, hv⟩ := ih b h'
    exact ⟨v, by rw [hb, hv, ← mul_assoc, pow_succ']⟩

private theorem productIntegral (E : ProductLegCover Z) (a : E.T.K)
    (h : ∀ i, ∃ b : (E.W i).R, q[E.W i] b = (E.g i).punct a) :
    ∃ b : E.T.R, q[E.T] b = a := by
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj t[E.T] a
  have hd (i : E.c.Index) : t[E.W i] ^ m ∣ (E.g i).dR x := by
    obtain ⟨b, hb⟩ := h i
    have he := congrArg (E.g i).punct hx
    rw [map_mul, map_pow, legSquare, E.parameter i, ← hb, legSquare, ← map_pow, ← map_mul] at he
    exact ⟨b, ((legInj (E.W i)) he).symm.trans (mul_comm _ _)⟩
  obtain ⟨b, hb⟩ := productDvdPow E m x hd
  refine ⟨b, ?_⟩
  rw [hb, map_mul, map_pow, mul_comm _ (q[E.T] b)] at hx
  have hu : IsUnit (q[E.T] t[E.T] ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit (S := E.T.K) t[E.T]).pow m
  exact (hu.mul_right_cancel hx).symm

-- An element invertible after inverting the parameter and regular modulo the
-- parameter is already a unit. Cancel the parameter successively from its inverse relation.
private theorem unitOfRegularResidue (E : ProductLegCover Z) (a : E.T.R)
    (h : ∀ i, cellEval E.c i (E.res a) ≠ 0) (hu : IsUnit (q[E.T] a)) : IsUnit a := by
  obtain ⟨m, w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := E.T.K) t[E.T]).mp hu
  induction m generalizing w with
  | zero =>
    rw [pow_zero] at hw
    exact isUnit_iff_exists_inv.mpr ⟨w, hw.symm⟩
  | succ m ih =>
    have hr : E.res w = 0 := by
      apply cellEval_zero E.c
      intro i
      have := IsCell.toIsDomain (p := p) (V := E.c.Cell i)
      have he := congrArg (fun x => cellEval E.c i (E.res x)) hw
      have hz : E.res t[E.T] = 0 := RingHom.mem_ker.mp
        (E.ker.symm ▸ Ideal.mem_span_singleton_self _)
      simp only [pow_succ, map_mul, hz, mul_zero, map_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (h i)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (E.ker ▸ RingHom.mem_ker.mpr hr)
    apply ih v
    apply E.T.parameter.left
    change t[E.T] * t[E.T] ^ m = t[E.T] * (a * v)
    calc
      _ = t[E.T] ^ (m + 1) := (pow_succ' _ _).symm
      _ = a * w := hw
      _ = _ := by rw [hv]; ac_rfl

end

section

variable {n : ℕ} {R S K : Type} [CommRing R] [CommRing S] [CommRing K]

private theorem liftGLResidue (t : R) [IsAdicComplete (Ideal.span {t}) R]
    (r : R →+* S) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {t})
    (U : GL (Fin n) S) : ∃ V : GL (Fin n) R, map r V = U := by
  choose a ha using fun i j : Fin n => hr (U.val i j)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of a
  have hA : A.map r = U.val := Matrix.ext ha
  let : IsLocalHom r := (RingHom.isLocalHom_iff_ker_le_jacobson hr).mpr
    (hk.symm ▸ IsAdicComplete.le_jacobson (Ideal.span {t}))
  have hu : IsUnit A.det := by
    apply isUnit_of_map_unit r
    rw [RingHom.map_det]
    change IsUnit (A.map r).det
    rw [hA]
    exact U.det.isUnit
  exact ⟨GeneralLinearGroup.mk'' A hu, Units.ext hA⟩

private theorem diagonal_map_leg (q : R →+* K) (t : R) (z : Kˣ) (hz : q t = z.val)
    (a : Fin n → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (Matrix.diagonal (fun i => if a i = 0 then 1 else t)).map q = (legDiagonal z a).val := by
  rw [Matrix.diagonal_map (map_zero q)]
  congr 1
  funext i
  rcases ha i with hi | hi
  · simp only [hi, ite_true, map_one, zpow_zero, Units.val_one]
  · simp only [hi, one_ne_zero, ite_false, hz, zpow_one]

private theorem det_zero_one (t : R) (a : Fin n → ℤ) :
    (Matrix.diagonal (fun i => if a i = 0 then 1 else t)).det =
      t ^ (Finset.univ.filter fun i => a i ≠ 0).card := by
  simp only [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, one_pow, one_mul]

private theorem matrixRankReduction {F : Type} [Field F] (r : R →+* F) (t : R)
    (hz : r t = 0) (a : Fin n → ℤ) (U V : GL (Fin n) R) :
    ((U.val * Matrix.diagonal (fun i => if a i = 0 then 1 else t) * V.val).map r).rank =
      Fintype.card {i // a i = 0} := by
  classical
  have hU : IsUnit (U.val.map r).det := by
    change IsUnit (r.mapMatrix U.val).det
    rw [← RingHom.map_det]
    exact U.det.isUnit.map r
  have hV : IsUnit (V.val.map r).det := by
    change IsUnit (r.mapMatrix V.val).det
    rw [← RingHom.map_det]
    exact V.det.isUnit.map r
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.diagonal_map (map_zero r),
    Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by split_ifs <;>
    simp only [map_one, one_ne_zero, ne_eq, not_false_eq_true, not_true_eq_false, *])

end

section

variable {p n : ℕ} [Fact p.Prime] {Z : LegTest p}
local notation "t[" Z "]" => LegTest.inc Z (LegTest.ξ Z)
local notation "q[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)

-- First recover the integral matrix and its residue rank. After lifting the row
-- transformation, divide the prescribed rows by the parameter and use the determinant
-- to see that the resulting matrix is invertible.
private theorem productMinusculeFactor (E : ProductLegCover Z) (B : GL (Fin n) E.T.K) (a : Fin n → ℤ)
    (ha : ∀ i, a i = 0 ∨ a i = 1)
    (h : ∀ k, ∃ U V : GL (Fin n) (E.W k).R, map (E.g k).punct B =
      map q[E.W k] U * legDiagonal (E.W k).uniformizer a * map q[E.W k] V) :
    ∃ U V : GL (Fin n) E.T.R, B = map q[E.T] U * legDiagonal E.T.uniformizer a * map q[E.T] V := by
  choose U V hUV using h
  let A₀ (k : E.c.Index) := (U k).val *
    Matrix.diagonal (fun i => if a i = 0 then 1 else t[E.W k]) * (V k).val
  have hA₀ (k : E.c.Index) : (A₀ k).map q[E.W k] = (map (E.g k).punct B).val := by
    dsimp only [A₀]
    rw [Matrix.map_mul, Matrix.map_mul, diagonal_map_leg q[E.W k] t[E.W k] (E.W k).uniformizer
      rfl a ha]
    exact (congrArg Units.val (hUV k)).symm
  choose A hA using fun i j : Fin n => productIntegral E (B.val i j)
    (fun k => ⟨A₀ k i j, congrFun (congrFun (congrArg Matrix.of.symm (hA₀ k)) i) j⟩)
  let M : Matrix (Fin n) (Fin n) E.T.R := Matrix.of A
  have hM : M.map q[E.T] = B.val := Matrix.ext hA
  have hmap (k : E.c.Index) : M.map (E.g k).dR = A₀ k := by
    apply Matrix.map_injective (legInj (E.W k))
    change (M.map (E.g k).dR).map q[E.W k] = (A₀ k).map q[E.W k]
    rw [hA₀]
    ext i j
    exact ((legSquare (E.g k) (M i j)).symm.trans (congrArg (E.g k).punct (hA i j)))
  have hrank (k : E.c.Index) :
      ((M.map E.res).map (cellEval E.c k)).rank = Fintype.card {i // a i = 0} := by
    let : IsDomain (E.c.Cell k) := IsCell.toIsDomain (p := p)
    have he : (M.map E.res).map (cellEval E.c k) = (A₀ k).map (E.res_i k) := by
      rw [← hmap]
      exact Matrix.ext fun i j => (RingHom.congr_fun (E.square k) (M i j)).symm
    have hz : E.res_i k t[E.W k] = 0 := RingHom.mem_ker.mp
      ((E.ker_i k).symm ▸ Ideal.mem_span_singleton_self _)
    rw [he]
    exact matrixRankReduction (E.res_i k) t[E.W k] hz a (U k) (V k)
  obtain ⟨L, hL⟩ := productRowReduction E.c (M.map E.res) a hrank
  have := E.T.separated
  obtain ⟨L', hL'⟩ := liftGLResidue t[E.T] E.res E.surj E.ker L
  let d := (Finset.univ.filter fun i => a i ≠ 0).card
  have hdet (k : E.c.Index) :
      (E.g k).dR M.det = t[E.W k] ^ d * ((U k).det * (V k).det).val := by
    rw [RingHom.map_det]
    change (M.map (E.g k).dR).det = _
    rw [hmap]
    dsimp only [A₀]
    rw [Matrix.det_mul, Matrix.det_mul, det_zero_one]
    change (U k).det.val * t[E.W k] ^ d * (V k).det.val = _
    rw [Units.val_mul]
    ac_rfl
  obtain ⟨u, hu⟩ := productDvdPow E d M.det (fun k => ⟨_, hdet k⟩)
  have hres (k : E.c.Index) : cellEval E.c k (E.res u) ≠ 0 := by
    let : IsDomain (E.c.Cell k) := IsCell.toIsDomain (p := p)
    have he := congrArg (E.g k).dR hu
    rw [hdet, map_mul, map_pow, E.parameter k] at he
    have hs := ((E.W k).parameter.pow d).left he
    rw [← RingHom.comp_apply, ← E.square k, RingHom.comp_apply, ← hs]
    exact ((IsUnit.map (E.res_i k) (((U k).det * (V k).det).isUnit))).ne_zero
  have hMu : IsUnit (q[E.T] M.det) := by
    rw [RingHom.map_det]
    change IsUnit (M.map q[E.T]).det
    rw [hM]
    exact B.det.isUnit
  have hunit : IsUnit u := unitOfRegularResidue E u hres
    (isUnit_of_dvd_unit (map_dvd q[E.T] (show u ∣ M.det from ⟨_, hu.trans (mul_comm _ _)⟩)) hMu)
  have hrows (i j : Fin n) :
      (if a i = 0 then 1 else t[E.T]) ∣ (L'.val * M) i j := by
    by_cases hi : a i = 0
    · simp only [hi, ite_true, one_dvd]
    · simp only [hi, ite_false]
      apply Ideal.mem_span_singleton.mp
      rw [← E.ker, RingHom.mem_ker]
      have hz := congrArg (fun X : Matrix (Fin n) (Fin n) _ => X i j)
        (show (L'.val * M).map E.res = L.val * M.map E.res by
          rw [Matrix.map_mul]
          exact congrArg (fun X : GL (Fin n) _ => X.val * M.map E.res) hL')
      exact hz.trans (hL i j hi)
  choose P hP using hrows
  let N := Matrix.of P
  let D := Matrix.diagonal (fun i => if a i = 0 then 1 else t[E.T])
  have hN : L'.val * M = D * N := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hP i j
  have hdetN : N.det = L'.det.val * u := by
    have he := congrArg Matrix.det hN
    rw [Matrix.det_mul, Matrix.det_mul, det_zero_one, hu] at he
    change L'.det.val * (t[E.T] ^ d * u) = t[E.T] ^ d * N.det at he
    apply (E.T.parameter.pow d).left
    change t[E.T] ^ d * N.det = t[E.T] ^ d * (L'.det.val * u)
    exact he.symm.trans (by ac_rfl)
  let V' : GL (Fin n) E.T.R := GeneralLinearGroup.mk'' N (hdetN.symm ▸ L'.det.isUnit.mul hunit)
  refine ⟨L'⁻¹, V', Units.ext ?_⟩
  have hM' : M = L'⁻¹.val * D * N := by
    rw [Matrix.mul_assoc, ← hN, ← Matrix.mul_assoc, L'.inv_mul, Matrix.one_mul]
  have hfinal := congrArg (fun X : Matrix (Fin n) (Fin n) E.T.R => X.map q[E.T]) hM'
  rw [hM, Matrix.map_mul, Matrix.map_mul, diagonal_map_leg q[E.T] t[E.T] E.T.uniformizer rfl a ha] at hfinal
  exact hfinal

end

section

variable {n : ℕ} {R K T : Type} [CommRing R] [CommRing K] [CommRing T]

private theorem gl_map_map (f : R →+* K) (g : K →+* T) (A : GL (Fin n) R) :
    map g (map f A) = map (g.comp f) A := rfl

private theorem central_diagonal (z : Tˣ) (c : ℤ) (a : Fin n → ℤ) :
    GeneralLinearGroup.scalar (Fin n) (z ^ c) * legDiagonal z a =
      legDiagonal z (fun i => c + a i) := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin n => (z ^ c).val) *
    Matrix.diagonal (fun i => (z ^ a i).val) = Matrix.diagonal (fun i => (z ^ (c + a i)).val)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact congrArg Units.val (zpow_add z c (a i)).symm

private theorem centralFactor (q : R →+* K) (z : Kˣ) (c : ℤ) (a : Fin n → ℤ)
    (B : GL (Fin n) K) (U V : GL (Fin n) R)
    (h : B = map q U * legDiagonal z a * map q V) :
    GeneralLinearGroup.scalar (Fin n) (z ^ c) * B =
      map q U * legDiagonal z (fun i => c + a i) * map q V := by
  rw [h, ← mul_assoc, ← mul_assoc, GeneralLinearGroup.scalar_commute,
    mul_assoc (map q U), central_diagonal]

private theorem diagonal_map (f : R →+* T) (z : Rˣ) (a : Fin n → ℤ) :
    map f (legDiagonal z a) = legDiagonal (Units.map f.toMonoidHom z) a := by
  apply Units.ext
  change (Matrix.diagonal fun i => (z ^ a i).val).map f =
    Matrix.diagonal fun i => ((Units.map f.toMonoidHom z) ^ a i).val
  rw [Matrix.diagonal_map (map_zero f)]
  congr 1
  funext i
  exact congrArg Units.val (map_zpow (Units.map f.toMonoidHom) z (a i))

private theorem diagonal_mul_units (u v : Tˣ) (a : Fin n → ℤ) :
    legDiagonal (u * v) a = legDiagonal u a * legDiagonal v a := by
  apply Units.ext
  simp only [legDiagonal, Units.val_mul, mul_zpow, Matrix.diagonal_mul_diagonal]

end

section
variable {p n : ℕ} [Fact p.Prime] {Z W : LegTest p}
local notation "t[" Z "]" => LegTest.inc Z (LegTest.ξ Z)
local notation "q[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)

private theorem uniformizer_map_associated (f : LegMap W Z) :
    ∃ v : W.Rˣ, Units.map f.punct.toMonoidHom Z.uniformizer =
      W.uniformizer * Units.map q[W].toMonoidHom v := by
  have hk := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at hk
  have he : f.dR t[Z] = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  have hspan : Ideal.span {f.dR t[Z]} = Ideal.span {t[W]} := by
    simpa only [Ideal.map_span, Set.image_singleton, he] using
      congrArg (Ideal.map W.inc) hk.symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.mem_span_singleton_self _)
  have hrs : r * s = 1 := W.parameter.left (by
    calc
      t[W] * (r * s) = f.dR t[Z] * s := by rw [← mul_assoc, ← hr]
      _ = t[W] * 1 := by rw [← hs, mul_one])
  let v : W.Rˣ := ⟨r, s, hrs, (mul_comm s r).trans hrs⟩
  refine ⟨v, Units.ext ?_⟩
  simp only [LegTest.uniformizer, IsUnit.unit_spec, Units.coe_map, Units.val_mul]
  exact (legSquare f t[Z]).trans ((congrArg q[W] hr).trans (map_mul q[W] _ _))

private theorem factorPull (f : LegMap W Z) (B : GL (Fin n) Z.K) (a : Fin n → ℤ)
    (U V : GL (Fin n) Z.R)
    (h : B = map q[Z] U * legDiagonal Z.uniformizer a * map q[Z] V) :
    ∃ U V : GL (Fin n) W.R,
      map f.punct B = map q[W] U * legDiagonal W.uniformizer a * map q[W] V := by
  obtain ⟨v, hv⟩ := uniformizer_map_associated f
  have eq := congrArg (map f.punct) h
  rw [map_mul, map_mul, gl_map_map, f.square, gl_map_map, f.square,
    diagonal_map, hv, diagonal_mul_units, ← diagonal_map] at eq
  exact ⟨map f.dR U, legDiagonal v a * map f.dR V, by
    simpa only [gl_map_map, map_mul, mul_assoc] using eq⟩

private theorem normalizedFactorOnCover (E : ProductLegCover Z) (B : GL (Fin n) Z.K)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (c : ℤ) (hc : ∀ i, μ i = c ∨ μ i = c + 1)
    (bound : BoundedModification B μ) :
    ∃ U V : GL (Fin n) E.T.R, map E.f.punct B =
      map q[E.T] U * legDiagonal E.T.uniformizer μ * map q[E.T] V := by
  let B₀ := GeneralLinearGroup.scalar (Fin n) (E.T.uniformizer ^ (-c)) * map E.f.punct B
  have ha (i : Fin n) : μ i - c = 0 ∨ μ i - c = 1 := by
    rcases hc i with h | h <;> omega
  have hb (k : E.c.Index) : ∃ U V : GL (Fin n) (E.W k).R, map (E.g k).punct B₀ =
      map q[E.W k] U * legDiagonal (E.W k).uniformizer (fun i => μ i - c) * map q[E.W k] V := by
    obtain ⟨a, U, V, hbound, hβ⟩ := bound (E.W k) (E.geom k) ((E.g k).arrow ≫ E.f.arrow)
    rw [LegBound.eq_minuscule hbound ⟨hμ, c, hc⟩] at hβ
    have hu : Units.map (E.g k).punct.toMonoidHom E.T.uniformizer = (E.W k).uniformizer :=
      Units.ext ((legSquare (E.g k) t[E.T]).trans (congrArg q[E.W k] (E.parameter k)))
    refine ⟨U, V, ?_⟩
    dsimp only [B₀]
    rw [map_mul, GeneralLinearGroup.map_scalar, map_zpow]
    change GeneralLinearGroup.scalar (Fin n)
      ((Units.map (E.g k).punct.toMonoidHom E.T.uniformizer) ^ (-c)) *
        map (E.g k).punct (map E.f.punct B) = _
    rw [hu, gl_map_map]
    have he : map ((E.g k).punct.comp E.f.punct) B =
        map q[E.W k] U * legDiagonal (E.W k).uniformizer μ * map q[E.W k] V := hβ
    have hf := centralFactor q[E.W k] (E.W k).uniformizer (-c) μ _ U V he
    simpa only [sub_eq_add_neg, add_comm] using hf
  obtain ⟨U, V, hUV⟩ := productMinusculeFactor E B₀ (fun i => μ i - c) ha hb
  have hf := centralFactor q[E.T] E.T.uniformizer c (fun i => μ i - c) B₀ U V hUV
  dsimp only [B₀] at hf
  rw [← mul_assoc, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one, one_mul] at hf
  have he : (fun i => c + (μ i - c)) = μ := funext fun i => by omega
  rw [he] at hf
  exact ⟨U, V, hf⟩

/-- Paper: Complete Theorem IV.2.8.2.1, p. 437. A pointwise minuscule modification
admits the prescribed diagonal matrix in integral bases on a covering sieve.
The cover is a product of algebraically closed valuation cells, and the matrix
is reduced in that product before lifting its rows over the de Rham period ring. -/
theorem boundedModification_minuscule_factorization (J : LegSite p)
    (B : GL (Fin n) Z.K) (μ : Fin n → ℤ) (hμ : Antitone μ) (c : ℤ)
    (hc : ∀ i, μ i = c ∨ μ i = c + 1) (bound : BoundedModification B μ) :
    ∃ V : Sieve Z, V ∈ J.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      ∃ U V : GL (Fin n) W.R,
        map f.punct B = map q[W] U * legDiagonal W.uniformizer μ * map q[W] V := by
  let V : Sieve Z :=
    { arrows := fun W f => ∃ U V : GL (Fin n) W.R,
        map (LegMap.punct f) B = map q[W] U * legDiagonal W.uniformizer μ * map q[W] V
      downward_closed := by
        rintro W T f ⟨U, V, h⟩ g
        exact factorPull g (map (LegMap.punct f) B) μ U V h }
  refine ⟨V, ?_, fun _ _ => id⟩
  rw [J.covers]
  by_cases hne : Nonempty (LegValuation Z)
  · obtain ⟨E⟩ := productLegCover_exists Z hne
    obtain ⟨U, V', huv⟩ := normalizedFactorOnCover E B μ hμ c hc bound
    exact ⟨1, fun _ => E.T, fun _ => E.f, fun _ => ⟨U, V', huv⟩,
      fun x => let ⟨y, hy⟩ := E.covers x; ⟨0, y, hy⟩⟩
  · exact ⟨0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), fun x => (hne ⟨x⟩).elim⟩

end

section

variable {n : ℕ} {R K : Type} [CommRing R] [CommRing K]

private theorem diagonalImage {Q : Type} [CommRing Q]
    (a : Fin n → ℤ) (U V : GL (Fin n) Q) :
    IsComplemented (Matrix.mulVecLin
      (U.val * Matrix.diagonal (fun i => if a i = 0 then 1 else 0) * V.val)).range := by
  classical
  let s : Set (Fin n) := {i | a i ≠ 0}
  let P : Submodule Q (Fin n → Q) := Submodule.pi s (fun _ => ⊥)
  let T : Matrix (Fin n) (Fin n) Q := Matrix.diagonal (fun i => if a i = 0 then 1 else 0)
  let u := (GeneralLinearGroup.toLin U).toLinearEquiv
  have hP : T.mulVecLin.range = P := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_pi]
    constructor
    · rintro ⟨y, rfl⟩ i hi
      rw [Submodule.mem_bot]
      exact (Matrix.mulVec_diagonal _ _ i).trans (by
        simp only [s, Set.mem_ofPred_eq] at hi
        simp only [hi, ite_false, zero_mul])
    · intro hx
      refine ⟨x, funext fun i => ?_⟩
      change (T *ᵥ x) i = x i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : a i = 0
      · simp only [hi, ite_true, one_mul]
      · simp only [hi, ite_false, zero_mul]
        have he := hx i hi
        rw [Submodule.mem_bot] at he
        exact he.symm
  have hV : Function.Surjective V.val.mulVecLin :=
    (GeneralLinearGroup.toLin V).toLinearEquiv.surjective
  rw [Matrix.mul_assoc, Matrix.mulVecLin_mul, LinearMap.range_comp, Matrix.mulVecLin_mul,
    LinearMap.range_comp, LinearMap.range_eq_top.mpr hV, Submodule.map_top, hP]
  change IsComplemented (P.map u.toLinearMap)
  exact ⟨_, Submodule.isCompl_map u (Submodule.isCompl_pi_bot_compl s)⟩

private theorem flagOfReduction (q : R →+* K)
    (t : R) (B : GL (Fin n) K) (A C : Matrix (Fin n) (Fin n) R)
    (hA : A.map q = B.val) (hAC : A * C = t • 1)
    (a : Fin n → ℤ)
    (U V : GL (Fin n) (R ⧸ Ideal.span {t}))
    (hred : A.map (Ideal.Quotient.mk (Ideal.span {t})) =
      U.val * Matrix.diagonal (fun i => if a i = 0 then 1 else 0) * V.val) :
    let Q := R ⧸ Ideal.span {t}
    let red := Ideal.Quotient.mk (Ideal.span {t})
    ∃ N : Submodule Q (Fin n → Q), IsComplemented N ∧
      ∀ y : Fin n → K, (∃ x : Fin n → R, y = B.val *ᵥ (q ∘ x)) ↔
        ∃ x : Fin n → R, y = q ∘ x ∧ red ∘ x ∈ N := by
  intro Q red
  let N := (A.map red).mulVecLin.range
  have hN : IsComplemented N := by
    dsimp only [N, red]
    rw [hred]
    exact diagonalImage a U V
  refine ⟨N, hN, fun y => ?_⟩
  have hh (x : Fin n → R) : q ∘ (A *ᵥ x) = B.val *ᵥ (q ∘ x) := by
    funext i
    rw [← hA]
    exact RingHom.map_mulVec q A x i
  have hr (x : Fin n → R) : red ∘ (A *ᵥ x) = A.map red *ᵥ (red ∘ x) :=
    funext fun i => RingHom.map_mulVec red A x i
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A *ᵥ x, (hh x).symm, ⟨red ∘ x, (hr x).symm⟩⟩
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨w, hw⟩ := hx
    obtain ⟨v, rfl⟩ : ∃ v : Fin n → R, red ∘ v = w :=
      Function.Surjective.piMap (fun _ => Ideal.Quotient.mk_surjective) w
    have he (i : Fin n) : t ∣ (x - A *ᵥ v) i := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [Pi.sub_apply, map_sub, sub_eq_zero]
      exact (congrFun hw i).symm.trans ((congrFun (hr v) i).symm)
    choose u hu using he
    have hs : x - A *ᵥ v = t • u := funext hu
    refine ⟨v + C *ᵥ u, ?_⟩
    rw [← hh, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAC, Matrix.smul_mulVec, Matrix.one_mulVec, ← hs]
    rw [add_sub_cancel]


-- The complementary diagonal gives a matrix C with AC equal to the parameter
-- times the identity. This identifies the image with the preimage of its reduction.
private theorem flagOfFactor (q : R →+* K) (t : R) (z : Kˣ) (hz : q t = z.val)
    (a : Fin n → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (B : GL (Fin n) K) (U V : GL (Fin n) R)
    (h : B = map q U * legDiagonal z a * map q V) :
    let Q := R ⧸ Ideal.span {t}
    let red := Ideal.Quotient.mk (Ideal.span {t})
    ∃ N : Submodule Q (Fin n → Q), IsComplemented N ∧
      ∀ y : Fin n → K, (∃ x : Fin n → R, y = B.val *ᵥ (q ∘ x)) ↔
        ∃ x : Fin n → R, y = q ∘ x ∧ red ∘ x ∈ N := by
  let D := Matrix.diagonal (fun i => if a i = 0 then 1 else t)
  let D' := Matrix.diagonal (fun i => if a i = 0 then t else 1)
  let A := U.val * D * V.val
  let C := V⁻¹.val * D' * U⁻¹.val
  let red := Ideal.Quotient.mk (Ideal.span {t})
  have hA : A.map q = B.val := by
    dsimp only [A, D]
    rw [Matrix.map_mul, Matrix.map_mul, diagonal_map_leg q t z hz a ha]
    exact (congrArg Units.val h).symm
  have hDD' : D * D' = t • 1 := by
    dsimp only [D, D']
    rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    split_ifs <;> simp only [one_mul, mul_one]
  have hAC : A * C = t • 1 := by
    dsimp only [A, C]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val V⁻¹.val, V.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc D D', hDD', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, U.mul_inv]
  have hred : A.map red = (map red U).val *
      Matrix.diagonal (fun i => if a i = 0 then 1 else 0) * (map red V).val := by
    have hD : D.map red = Matrix.diagonal (fun i => if a i = 0 then 1 else 0) := by
      rw [Matrix.diagonal_map (map_zero red)]
      congr 1
      funext i
      have hz : red t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      split_ifs <;> simp only [map_one, hz]
    dsimp only [A]
    rw [Matrix.map_mul, Matrix.map_mul, hD]
    rfl
  exact flagOfReduction q t B A C hA hAC a (map red U) (map red V) hred

private theorem central_mulVec (z : Kˣ) (B : GL (Fin n) K) (x : Fin n → K) :
    (GeneralLinearGroup.scalar (Fin n) z * B).val *ᵥ x = z.val • (B.val *ᵥ x) := by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, GeneralLinearGroup.coe_scalar]
  ext i
  exact Matrix.mulVec_diagonal _ _ i

end

section
variable {p n : ℕ} [Fact p.Prime] {Z : LegTest p}
local notation "t[" Z "]" => LegTest.inc Z (LegTest.ξ Z)
local notation "q[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)

/-- Paper: Complete Theorem IV.2.8.2.1, p. 437. Removing the central shift
gives the inverse image of a direct summand modulo the leg parameter,
locally for the v-topology. -/
theorem boundedModification_minuscule_flag (J : LegSite p)
    (B : GL (Fin n) Z.K) (μ : Fin n → ℤ) (hμ : Antitone μ) (c : ℤ)
    (hc : ∀ i, μ i = c ∨ μ i = c + 1) (bound : BoundedModification B μ) :
    ∃ V : Sieve Z, V ∈ J.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      let Q := W.R ⧸ Ideal.span {t[W]}
      let red := Ideal.Quotient.mk (Ideal.span {t[W]})
      ∃ N : Submodule Q (Fin n → Q), IsComplemented N ∧
        ∀ y : Fin n → W.K, (∃ x : Fin n → W.R,
          y = (W.uniformizer ^ (-c)).val • ((map f.punct B).val *ᵥ (q[W] ∘ x))) ↔
          ∃ x : Fin n → W.R, y = q[W] ∘ x ∧ red ∘ x ∈ N := by
  obtain ⟨V, hV, hf⟩ := boundedModification_minuscule_factorization J B μ hμ c hc bound
  refine ⟨V, hV, fun W f hf' => ?_⟩
  obtain ⟨U, V, hβ⟩ := hf W f hf'
  have he := centralFactor q[W] W.uniformizer (-c) μ _ U V hβ
  have ha (i : Fin n) : -c + μ i = 0 ∨ -c + μ i = 1 := by
    rcases hc i with hi | hi <;> omega
  obtain ⟨N, hN, hmem⟩ := flagOfFactor q[W] t[W] W.uniformizer rfl _ ha _ U V he
  exact ⟨N, hN, fun y => by simpa only [central_mulVec] using hmem y⟩

end

end Masullo.PartIV.Shtukas
