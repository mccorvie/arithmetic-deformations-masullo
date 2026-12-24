module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
import Masullo.PartIV.Chapter2.MinusculeShimura_Geometric_Imports

/-! Geometric tests for finitely many basic modifications can be compared over
one valuation ring. Tensor the plus rings over the unramified integers and
pass to a complete valuation domain above the special fibre. -/

noncomputable section
namespace Masullo.PartIV.Shtukas

open TauCeti
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
local notation "κ" => AlgebraicClosure (ZMod p)
local notation "W₀" => WittVector p κ

section Tensor

private theorem wittFlat {B : Type} [CommRing B] [IsDomain B] [ValuationRing B]
    [Algebra W₀ B] (hp : IsRegular (p : B)) (hn : ¬IsUnit (p : B)) :
    Module.FaithfullyFlat W₀ B := by
  have ht : Module.IsTorsionFree W₀ B := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply bot_unique
    intro x hx
    rw [Ideal.mem_bot]
    by_contra h
    obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h
    rw [RingHom.mem_ker, map_mul, map_pow, map_natCast] at hx
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (u.isUnit.map _).ne_zero hx
  have hl : IsLocalHom (algebraMap W₀ B) := by
    constructor
    intro x hx
    obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x
      (fun h => hx.ne_zero (h ▸ map_zero _))
    cases m with
    | zero => rw [pow_zero, one_mul]; exact u.isUnit
    | succ m =>
      rw [map_mul, map_pow, map_natCast, pow_succ', mul_assoc] at hx
      exact (hn (isUnit_of_mul_isUnit_left hx)).elim
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

private theorem tensorCell {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.FaithfullyFlat R B]
    (hp : IsRegular (p : A)) (hn : ¬IsUnit (p : A)) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsCell p V) (f : A →+* V) (g : B →+* V),
      f.comp (algebraMap R A) = g.comp (algebraMap R B) := by
  let T := A ⊗[R] B
  have hreg : IsRegular (p : T) := by
    have hi : Function.Injective (fun x : T => (p : T) * x) := by
      simpa only [Algebra.smul_def, map_natCast] using hp.smul_right_injective (M := T)
    exact ⟨hi, fun x y e => hi (by simpa only [mul_comm (p : T)] using e)⟩
  have hnu : ¬IsUnit (p : T) := fun h =>
    hn (isUnit_of_map_unit (algebraMap A T) _ (by rwa [map_natCast]))
  obtain ⟨V, _, _, _, _, y, hc, he, _⟩ :=
    exists_isAdicComplete_valuationRing_of_isRegular
      (mt Ideal.span_singleton_eq_top.mp hnu) hreg (Ideal.mem_span_singleton_self _)
  have hcell : IsCell p V :=
    { toIsAdicComplete := by rwa [map_natCast] at hc
      p_ne_zero := by rwa [map_natCast] at he }
  let f : A →ₐ[R] T := Algebra.TensorProduct.includeLeft
  let g : B →ₐ[R] T := Algebra.TensorProduct.includeRight
  exact ⟨V, inferInstance, hcell, y.comp f.toRingHom, y.comp g.toRingHom,
    RingHom.ext fun x => congrArg y ((f.commutes x).trans (g.commutes x).symm)⟩

private theorem jointCell (X Z : LegTest p) (hZ : Z.Geometric) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsCell p V) (f : X.O →+* V) (g : Z.O →+* V),
      (PreTilt.map p f).comp X.residue = (PreTilt.map p g).comp Z.residue := by
  obtain ⟨_, _, _⟩ := hZ
  let := ((WittVector.fontaineTheta X.O p).comp (WittVector.map X.residue)).toAlgebra
  let := ((WittVector.fontaineTheta Z.O p).comp (WittVector.map Z.residue)).toAlgebra
  have hff := wittFlat Z.regular Z.nonunit.out
  obtain ⟨V, _, hV, f, g, he⟩ := tensorCell (R := W₀) (B := Z.O) X.regular X.nonunit.out
  let : IsAdicComplete (Ideal.span {(p : V)}) V := IsCell.toIsAdicComplete (p := p)
  refine ⟨V, inferInstance, hV, f, g, (PreTilt.wittVectorHomEquiv p κ V).injective ?_⟩
  apply RingHom.ext
  intro x
  simp only [PreTilt.wittVectorHomEquiv_apply, WittVector.map_comp, RingHom.comp_apply,
    WittVector.theta_natural]
  exact RingHom.congr_fun he x

end Tensor

section Period

local notation "A[" V "]" => WittVector p (PreTilt V p)
local notation "L[" V "]" => Localization.Away (p : A[V])
local notation "ι[" V "]" => algebraMap A[V] L[V]
local notation "I[" g "]" => Ideal.span {g}
local notation "B[" V "," ξ "]" => AdicCompletion I[ι[V] ξ] L[V]

-- Extend a map of plus rings to the period completion. The chosen generators
-- of the two Fontaine kernels need only span the same ideal after pullback.
private theorem extendPeriod (Z : LegTest p) {V R : Type} [CommRing V] [CommRing R] [Fact (¬ IsUnit (p : V))]
    (f : Z.O →+* V) (j : A[V] →+* R) (hp : IsUnit (p : R)) (t : R)
    (hc : IsAdicComplete I[t] R)
    (ht : j (WittVector.map (PreTilt.map p f) Z.ξ) ∈ I[t]) :
    ∃ g : Z.R →+* R, ∀ x, g (Z.inc x) = j (WittVector.map (PreTilt.map p f) x) := by
  let a := j.comp (WittVector.map (PreTilt.map p f))
  have hu : IsUnit (a (p : A[Z.O])) := by rwa [map_natCast]
  let b : L[Z.O] →+* R := IsLocalization.Away.lift _ hu
  have hb (x : A[Z.O]) : b (ι[Z.O] x) = a x := IsLocalization.Away.lift_eq _ hu x
  have hi : (I[Z.ξ].map ι[Z.O]).map b ≤ I[t] := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      hb, Ideal.span_singleton_le_iff_mem]
    exact ht
  obtain ⟨e, he⟩ := Z.completion
  refine ⟨(AdicCompletion.liftOfComplete b hi).comp e.symm.toRingHom, fun x => ?_⟩
  rw [← he, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]
  exact (AdicCompletion.liftOfComplete_algebraMap b hi (ι[Z.O] x)).trans (hb x)

-- Reduction modulo the leg can be checked on Witt vectors after clearing a power of p.
private theorem residueKernel {F : Type} [Field F] (Z : LegTest p) (r : Z.R →+* F)
    (i : Z.O →+* F) (hi : Function.Injective i)
    (h : r.comp Z.inc = i.comp (WittVector.fontaineTheta Z.O p)) :
    RingHom.ker r = Ideal.span {Z.inc Z.ξ} := by
  have hw (a) : r (Z.inc a) = 0 ↔ Z.ξ ∣ a := by
    rw [← RingHom.comp_apply, h, RingHom.comp_apply, map_eq_zero_iff _ hi,
      ← RingHom.mem_ker, Z.kernel, Ideal.mem_span_singleton]
  have hle : Ideal.span {Z.inc Z.ξ} ≤ RingHom.ker r :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ((hw _).mpr dvd_rfl)))
  refine le_antisymm (fun x hx => ?_) hle
  let A := WittVector p (PreTilt Z.O p)
  let L := Localization.Away (p : A)
  let j := algebraMap A L
  let I := (Ideal.span {Z.ξ}).map j
  obtain ⟨e, he⟩ := Z.completion
  let g := e.toRingHom.comp (algebraMap L (AdicCompletion I L))
  have hg (a) : g (j a) = Z.inc a := he a
  have fg : I.FG := by
    rw [show I = Ideal.span {j Z.ξ} by simp only [I, Ideal.map_span, Set.image_singleton]]
    exact Submodule.fg_span_singleton _
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg 1 (e.symm x)
  have hd : x - g y ∈ Ideal.span {Z.inc Z.ξ} := by
    have hm := Ideal.mem_map_of_mem e.toRingHom hy
    simp only [I, pow_one, Ideal.map_span, Set.image_singleton,
      map_sub, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply] at hm
    rw [← hg]
    exact hm
  have hgy : r (g y) = 0 := by
    have hs := RingHom.mem_ker.mp (hle hd)
    rw [map_sub, RingHom.mem_ker.mp hx, zero_sub, neg_eq_zero] at hs
    exact hs
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : A) y
  have heq : g y * g (j p) ^ m = Z.inc a := by
    rw [← map_pow, ← map_mul, ha, hg]
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := L) (p : A)).map g
  have ha' := (hw a).mp (by rw [← heq, map_mul, hgy, zero_mul])
  apply ((Ideal.span {Z.inc Z.ξ}).sub_mem_iff_left ?_).mp hd
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow m), mul_comm, heq, Ideal.mem_span_singleton]
  exact map_dvd _ ha'

private theorem domainOfResidue {R F : Type} [CommRing R] [Field F] (r : R →+* F)
    (t : R) (ht : IsRegular t) (hc : IsAdicComplete (Ideal.span {t}) R)
    (hk : RingHom.ker r = Ideal.span {t}) : IsDomain R := by
  have : Nontrivial R := r.domain_nontrivial
  have hf (x : R) (hx : x ≠ 0) : ∃ (n : ℕ) (u : R), x = t ^ n * u ∧ r u ≠ 0 := by
    have h : FiniteMultiplicity t x := by
      apply FiniteMultiplicity.not_iff_forall.not_right.mpr
      intro he
      exact hx (IsHausdorff.haus (I := Ideal.span {t}) inferInstance x fun n => by
        simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] using he n)
    obtain ⟨u, hu, hnu⟩ := h.exists_eq_pow_mul_and_not_dvd
    refine ⟨_, u, hu, ?_⟩
    rwa [Ne, ← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨⟨fun {x y} h => ?_⟩, inferInstance⟩
  by_contra! h'
  obtain ⟨n, u, rfl, hu⟩ := hf _ h'.1
  obtain ⟨m, v, rfl, hv⟩ := hf _ h'.2
  rw [mul_mul_mul_comm, ← pow_add] at h
  have hz := (ht.pow (n + m)).left (h.trans (mul_zero _).symm)
  exact mul_ne_zero hu hv (by rw [← map_mul, hz, map_zero])

/-- Paper: Complete IV.2.8.1, p. 435. Meromorphic functions on the
geometric test embed in its punctured period ring, which is a domain. -/
public theorem geometricMeromorphicDomain (Y : LegCurve p) (W : LegTest p)
    (hW : W.Geometric) : IsDomain (Y.M W) := by
  have h := hW
  obtain ⟨_, _, _⟩ := h
  let R := FractionRing W.O
  let j := (algebraMap W.O R).comp (WittVector.fontaineTheta W.O p)
  have hp : IsUnit (p : R) := by
    rw [← map_natCast (algebraMap W.O R)]
    exact isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective W.O R).ne W.regular.ne_zero)
  have hc : IsAdicComplete I[(0 : R)] R := by rw [Ideal.span_singleton_zero]; infer_instance
  have ht : j (WittVector.map (PreTilt.map p (RingHom.id W.O)) W.ξ) ∈ I[(0 : R)] := by
    have he : WittVector.fontaineTheta W.O p W.ξ = 0 :=
      RingHom.mem_ker.mp (W.kernel.symm ▸ Ideal.mem_span_singleton_self _)
    rw [RingHom.comp_apply, WittVector.theta_natural, he, map_zero, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨g, hg⟩ := extendPeriod W _ j hp _ hc ht
  have : IsDomain W.R := domainOfResidue g _ W.parameter W.separated
    (residueKernel W g (algebraMap W.O R) (IsFractionRing.injective W.O R) (by
      ext x
      rw [RingHom.comp_apply, hg, PreTilt.map_id, WittVector.map_id, RingHom.id_apply]))
  have : IsDomain W.K := IsLocalization.Away.isDomain W.K W.parameter.ne_zero
  exact Function.Injective.isDomain (Y.expand W) (Y.expand_inj W hW)

private theorem padicSection (Z : LegTest p) (x : ℤ_[p]) :
    Z.inc (WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt Z.O p))
      (WittVector.fromPadicInt p x)) = Z.zp x := by
  let a := (WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt Z.O p))).comp
    (WittVector.fromPadicInt p)
  obtain ⟨t, ht, _, h⟩ := Z.integral x
  suffices a x = t from (congrArg Z.inc this).trans ht
  apply sub_eq_zero.mp
  have : IsAdicComplete I[(p : A[Z.O])] A[Z.O] := WittVector.isAdicCompleteIdealSpanP
  apply IsHausdorff.haus (I := I[(p : A[Z.O])]) inferInstance
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨k, hk, hd⟩ := h n
  have ha := map_dvd a hk
  rw [map_pow, map_natCast, map_sub, map_natCast] at ha
  simpa only [sub_sub_sub_cancel_right] using dvd_sub ha hd

private theorem mapOfPlus {Z T : LegTest p} (f : Z.O →+* T.O)
    (hb : (PreTilt.map p f).comp Z.residue = T.residue) : Nonempty (LegMap T Z) := by
  have he := WittVector.ker_fontaineTheta_eq_span_map f Z.kernel
  rw [T.kernel] at he
  have hi := congrArg (Ideal.map T.inc) he
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at hi
  have hu : IsUnit (p : T.R) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (WittVector.FractionRing.p_ne_zero p κ)).map T.unram
  obtain ⟨g, hg⟩ := extendPeriod Z f T.inc hu _ T.separated
    (hi.symm ▸ Ideal.mem_span_singleton_self _)
  have hd : g (Z.inc Z.ξ) ∣ T.inc T.ξ := by
    rw [hg, ← Ideal.mem_span_singleton, ← hi]
    exact Ideal.mem_span_singleton_self _
  have h : IsUnit (((algebraMap T.R T.K).comp g) (Z.inc Z.ξ)) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap T.R T.K) hd)
      (IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨⟨f, hb, g, RingHom.ext hg, ?_, ?_, IsLocalization.Away.lift _ h,
    RingHom.ext (IsLocalization.Away.lift_eq _ h)⟩⟩
  · apply IsLocalization.ringHom_ext (nonZeroDivisors W₀)
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, Z.unram_witt, hg,
      T.unram_witt, ← hb, WittVector.map_comp, RingHom.comp_apply]
  · apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, ← padicSection, hg, ← padicSection T,
      ← RingHom.comp_apply (WittVector.map (PreTilt.map p f)), ← WittVector.map_comp,
      Subsingleton.elim ((PreTilt.map p f).comp (ZMod.castHom (dvd_refl p) (PreTilt Z.O p)))
        (ZMod.castHom (dvd_refl p) (PreTilt T.O p))]

private theorem cellFractions {V : Type} [CommRing V] [IsDomain V] [IsLocalization.Away (p : V) (FractionRing V)]
    (x : FractionRing V) : ∃ (m : ℕ) (a : V),
      (p : FractionRing V) ^ m * x = algebraMap V (FractionRing V) a := by
  obtain ⟨m, a, h⟩ := IsLocalization.Away.surj (p : V) x
  exact ⟨m, a, by simpa only [map_natCast, mul_comm] using h⟩

variable {V : Type} [CommRing V] [IsCell p V]

private theorem testOfCell (X : LegTest p) (f : X.O →+* V) :
    ∃ T : LegTest p, T.Geometric ∧
      ∀ (Z : LegTest p) (g : Z.O →+* V),
        (PreTilt.map p g).comp Z.residue = (PreTilt.map p f).comp X.residue →
          Nonempty (LegMap T Z) := by
  let : IsDomain V := IsCell.toIsDomain (p := p)
  let : ValuationRing V := IsCell.toValuationRing (p := p)
  let : IsAdicComplete I[(p : V)] V := IsCell.toIsAdicComplete (p := p)
  let : IsAbsolutelyIntegrallyClosed V := IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  let : IsLocalization.Away (p : V) (FractionRing V) :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing (IsCell.p_ne_zero (p := p)) _
  let : IsFractionRing V (Localization.Away (p : V)) :=
    IsLocalization.isLocalization_of_algEquiv _ (IsLocalization.algEquiv (Submonoid.powers (p : V))
      (FractionRing V) (Localization.Away (p : V)))
  let ξ := WittVector.map (PreTilt.map p f) X.ξ
  have hξ : RingHom.ker (WittVector.fontaineTheta V p) = I[ξ] :=
    WittVector.ker_fontaineTheta_eq_span_map f X.kernel
  let J := I[ι[V] ξ]
  let R := B[V,ξ]
  let j : A[V] →+* R := (algebraMap L[V] R).comp ι[V]
  have hreg : IsRegular (ι[V] ξ) := isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : A[V])) L[V]
      (Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ))
  have hc : IsAdicComplete I[j ξ] R := by
    have h : IsAdicComplete (J.map (algebraMap L[V] R)) R :=
      AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)
    simpa only [J, j, RingHom.comp_apply, Ideal.map_span, Set.image_singleton] using h
  have hp : IsUnit (p : R) := by
    simpa only [map_natCast] using
      ((IsLocalization.Away.algebraMap_isUnit (S := L[V]) (p : A[V])).map (algebraMap L[V] R))
  obtain ⟨b, hb⟩ := extendPeriod X f j hp _ hc (Ideal.mem_span_singleton_self _)
  have hcomp : IsPeriodCompletion p I[ξ] j := by
    unfold IsPeriodCompletion
    dsimp only
    rw [Ideal.map_span, Set.image_singleton]
    exact ⟨RingEquiv.refl _, fun _ => rfl⟩
  let T : LegTest p := {
    O := V
    closed := (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp inferInstance
    regular := IsRegular.of_ne_zero (IsCell.p_ne_zero (p := p))
    residue := (PreTilt.map p f).comp X.residue
    ξ := ξ
    kernel := hξ
    R := R
    inc := j
    completion := hcomp
    separated := hc
    parameter := hreg.adicCompletion
    K := Localization.Away (j ξ)
    unram := b.comp X.unram
    unram_witt := fun x => by
      rw [RingHom.comp_apply, X.unram_witt, hb, WittVector.map_comp]
      rfl
    zp := b.comp X.zp
    integral := fun x => by
      obtain ⟨t, ht, hφ, h⟩ := X.integral x
      refine ⟨WittVector.map (PreTilt.map p f) t, (hb t).symm.trans (congrArg b ht),
        (WittVector.map_frobenius _ t).symm.trans (congrArg _ hφ), fun m => ?_⟩
      obtain ⟨a, ha, hd⟩ := h m
      have hd' := map_dvd (WittVector.map (PreTilt.map p f)) hd
      exact ⟨a, ha, by simpa only [map_pow, map_natCast, map_sub] using hd'⟩ }
  refine ⟨T, ⟨‹IsDomain V›, ‹ValuationRing V›,
    IsAbsolutelyIntegrallyClosed.isAlgClosed_fractionRing, cellFractions (p := p) (V := V)⟩,
    fun Z g h => mapOfPlus (T := T) (Z := Z) g h⟩

end Period

/-- Paper: Complete IV.2.9.1, p. 438. A test and a geometric test over the fixed
unramified base admit a common geometric refinement. -/
public theorem commonGeometricLegTest (X Z : LegTest p) (hZ : Z.Geometric) :
    ∃ T : LegTest p, T.Geometric ∧ Nonempty (LegMap T X) ∧ Nonempty (LegMap T Z) := by
  obtain ⟨V, _, _, f, g, h⟩ := jointCell X Z hZ
  obtain ⟨T, hT, lift⟩ := testOfCell X f
  exact ⟨T, hT, lift X f rfl, lift Z g h.symm⟩

section Orders

local notation "Q₀" => FractionRing W₀

variable {Y : LegCurve p} {W : LegTest p}

-- Taking the product over the orbit converts an iterated eigenvector
-- into an eigenvector for a single Frobenius with the same multiplier.
private theorem orbitProduct {R : Type} [CommRing R] [IsDomain R] (φ : R ≃+* R)
    (m : ℕ) (x c : R) (hx : x ≠ 0) (he : (φ ^ m) x = c * x) :
    let z := ∏ k ∈ Finset.range m, (φ ^ k) x
    z ≠ 0 ∧ φ z = c * z := by
  let f (k : ℕ) := (φ ^ k) x
  have hf (k : ℕ) : φ (f k) = f (k + 1) := by
    dsimp only [f]
    rw [pow_succ']
    rfl
  dsimp only
  refine ⟨Finset.prod_ne_zero_iff.mpr fun k _ => (map_ne_zero_iff _ (φ ^ k).injective).mpr hx, ?_⟩
  change φ (∏ k ∈ Finset.range m, f k) = c * ∏ k ∈ Finset.range m, f k
  have h := (Finset.prod_range_succ' f m).symm.trans (Finset.prod_range_succ_comm f m)
  have hzero : f 0 = x := by
    dsimp only [f]
    rw [pow_zero]
    rfl
  rw [hzero, show f m = c * x from he, mul_right_comm] at h
  rw [map_prod]
  simp_rw [hf]
  exact mul_right_cancel₀ hx h

private theorem mapUnitPower {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Rˣ) (y : Sˣ) (he : f x.val = y.val) (a : ℤ) :
    f (x ^ a).val = (y ^ a).val := by
  have h : Units.map f.toMonoidHom x = y := Units.ext he
  rw [← h, ← map_zpow]
  rfl

private theorem untwistFixed (t : (Y.M W)ˣ)
    (ht : Y.φ W t.val = Y.coeff W (p : Q₀) * t.val)
    (a : ℤ) (z : Y.M W) (hz : Y.φ W z = Y.coeff W ((p : Q₀) ^ a) * z) :
    Y.φ W ((t ^ (-a)).val * z) = (t ^ (-a)).val * z := by
  let q : Q₀ˣ := Units.mk0 (p : Q₀) (WittVector.FractionRing.p_ne_zero p κ)
  let u := Units.map (Y.coeff W).toMonoidHom q
  have he : Y.coeff W ((p : Q₀) ^ a) = (u ^ a).val := by
    simpa only [Units.val_zpow_eq_zpow_val, q, Units.val_mk0] using
      mapUnitPower (Y.coeff W) q u rfl a
  have h : Y.φ W (t ^ (-a)).val = ((u * t) ^ (-a)).val :=
    mapUnitPower (Y.φ W).toRingHom t (u * t) ht _
  rw [map_mul, h, hz, he, mul_zpow, Units.val_mul,
    mul_mul_mul_comm, zpow_neg u, Units.inv_mul, one_mul]

private theorem untwistOrder (t : (Y.M W)ˣ) (u : W.Rˣ)
    (ht : Y.expand W t.val = algebraMap W.R W.K (u.val * W.inc W.ξ))
    (a d : ℤ) (hd : a < d) (z : Y.M W) (y : W.R)
    (hz : Y.expand W z = (W.uniformizer ^ d).val * algebraMap W.R W.K y) :
    ∃ v : W.R, Y.expand W ((t ^ (-a)).val * z) = W.uniformizer.val * algebraMap W.R W.K v := by
  let q := algebraMap W.R W.K
  let b := Units.map q.toMonoidHom u
  have he : Y.expand W t.val = (W.uniformizer * b).val := by
    rw [ht, mul_comm, map_mul]
    rfl
  obtain ⟨r, hr⟩ : ∃ r : ℕ, -a + d = 1 + (r : ℤ) :=
    ⟨(-a + d - 1).toNat, by omega⟩
  refine ⟨W.inc W.ξ ^ r * ((u ^ (-a)).val * y), ?_⟩
  have hu := mapUnitPower q u b rfl (-a)
  rw [map_mul, mapUnitPower _ t _ he, hz, mul_zpow, Units.val_mul, mul_mul_mul_comm,
    ← Units.val_mul, ← zpow_add, hr, zpow_add, zpow_one, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val, mul_assoc, ← hu, ← map_mul]
  rw [map_mul (algebraMap W.R W.K) (W.inc W.ξ ^ r), map_pow]
  rfl

/-- Paper: Complete IV.2.9.1, p. 438. Multiply the Frobenius conjugates
of a scalar and divide by the corresponding power of Fontaine's period.
If the order exceeds the weight, the result is an invariant section
vanishing at the leg. -/
public theorem geometricLegWeight (Y : LegCurve p) (W : LegTest p) (hW : W.Geometric)
    (vanish : ∀ z : Y.M W, Y.φ W z = z → ∀ v : W.R,
      Y.expand W z = W.uniformizer.val * algebraMap W.R W.K v → z = 0)
    (x : Y.M W) (hx : x ≠ 0) (m : ℕ) (_ : 0 < m) (a l : ℤ)
    (he : (Y.φ W ^ m) x = Y.coeff W ((p : Q₀) ^ a) * x)
    (ho : ∀ k : ℕ, ∃ y : W.R, Y.expand W ((Y.φ W ^ k) x) =
      (W.uniformizer ^ l).val * algebraMap W.R W.K y) : l * m ≤ a := by
  have := geometricMeromorphicDomain Y W hW
  by_contra! h
  obtain ⟨t, u, ht, hu⟩ := Y.fontaineT W hW
  obtain ⟨hn, hz⟩ := orbitProduct (Y.φ W) m x _ hx he
  let z := ∏ k ∈ Finset.range m, (Y.φ W ^ k) x
  choose y hy using ho
  have ho' : Y.expand W z = (W.uniformizer ^ (l * m)).val *
      algebraMap W.R W.K (∏ k ∈ Finset.range m, y k) := by
    dsimp only [z]
    rw [map_prod]
    simp_rw [hy]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val, map_prod]
  obtain ⟨v, hv⟩ := untwistOrder t u hu a _ h z _ ho'
  exact (mul_ne_zero (t ^ (-a)).ne_zero hn) (vanish _ (untwistFixed t ht a z hz) v hv)

end Orders

end Masullo.PartIV.Shtukas
