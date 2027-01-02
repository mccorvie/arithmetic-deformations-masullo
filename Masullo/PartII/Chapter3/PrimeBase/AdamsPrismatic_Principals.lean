module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import StacksFrontier.RingTheory.Flat.QuotientMap
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Rigidity
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.Pair

/-!
# Flatness and regularity under successive completion

Paper: Complete Theorem II.3.6.4.1, p. 197. General lemmas adapted from the proofs
in Chapter 1, Adams/Divisions. They are independent of any completeness assumption on A.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u

/-- Flatness of the induced map of local rings can be tested before localizing the source. -/
theorem flat_localRingHom_iff {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (q : Ideal T) [q.IsPrime] :
    (Localization.localRingHom _ q f rfl).Flat ↔
      ((algebraMap T (Localization.AtPrime q)).comp f).Flat := by
  let m := q.comap f
  let V := Localization.AtPrime q
  let l := Localization.localRingHom m q f rfl
  let := ((algebraMap T V).comp f).toAlgebra
  let := l.toAlgebra
  have : IsScalarTower S (Localization.AtPrime m) V :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun x =>
      (Localization.localRingHom_to_map m q f rfl x).symm))
  exact Module.flat_iff_of_isLocalization (S := Localization.AtPrime m) (M := V) (p := m.primeCompl)

section

private theorem quotient_flat_of_local {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (I : Ideal S) (h : ∀ (q : PrimeSpectrum T), I ≤ q.asIdeal.comap f →
      ((algebraMap T (Localization.AtPrime q.asIdeal)).comp f).Flat) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat := by
  let J := I.map f
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  apply Module.flat_of_isLocalized_maximal (R := S ⧸ I) (T ⧸ J) (T ⧸ J)
    (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
  intro m hm
  let q := m.comap (Ideal.Quotient.mk J)
  let V := Localization.AtPrime q
  let W := V ⧸ J.map (algebraMap T V)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : J ≤ q := fun a ha => show Ideal.Quotient.mk J a ∈ m from
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha) ▸ m.zero_mem
  have hf := h ⟨q, inferInstance⟩ (Ideal.map_le_iff_le_comap.mp hq)
  let l := (algebraMap T V).comp f
  have he := Ideal.map_map f (algebraMap T V) (I := I)
  let e := Ideal.quotEquivOfEq he.symm
  have : IsLocalization.AtPrime W m := isLocalization_atPrime_quotient q V J m rfl
  let e' := IsLocalization.algEquiv m.primeCompl W (Localization.AtPrime m)
  have hflat := ((RingHom.flat_quotientMap l hf I).comp
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (RingHom.Flat.of_bijective (f := e'.toRingEquiv.toRingHom) e'.bijective)
  apply RingHom.flat_algebraMap_iff.mp
  convert hflat using 1
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ((IsScalarTower.algebraMap_apply (S ⧸ I) (T ⧸ J) (Localization.AtPrime m) _).trans
    (e'.commutes (Ideal.Quotient.mk J (f a))).symm)

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : S)
    [Module.Flat (S ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap S T))] :
    Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap S T))
  apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap S T)
  have he : h • (⊤ : Submodule S T) = J.restrictScalars S :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)

/-- Completion at a regular principal ideal preserves flatness near its closed fibre. -/
theorem flat_principal_completion {S B : Type*} [CommRing S] [CommRing B]
    [IsNoetherianRing S] (f : S →+* B) (I : Ideal S) (hI : I.FG)
    (hpr : I = ⊥ ∨ ∃ h : S, IsLeftRegular (f h) ∧ I = Ideal.span {h})
    (hf : ∀ (q : PrimeSpectrum B), I ≤ q.asIdeal.comap f →
      ((algebraMap B (Localization.AtPrime q.asIdeal)).comp f).Flat) :
    ((algebraMap B (AdicCompletion (I.map f) B)).comp f).Flat := by
  let J := I.map f
  let C := AdicCompletion J B
  let i := algebraMap B C
  let c := i.comp f
  rcases hpr with rfl | ⟨h, hreg, rfl⟩
  · have hflat : f.Flat := by
      let := f.toAlgebra
      apply Module.flat_of_isLocalized_maximal (R := S) B B
        (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
      intro q hq
      exact RingHom.flat_algebraMap_iff.mp (hf ⟨q, inferInstance⟩ bot_le)
    have : IsAdicComplete J B := by
      dsimp only [J]
      rw [Ideal.map_bot]
      infer_instance
    exact hflat.comp (.of_bijective (AdicCompletion.ofAlgEquiv J).bijective)
  let I := Ideal.span {h}
  let := c.toAlgebra
  have hJ : J = Ideal.span {f h} := by simp only [J, Ideal.map_span, Set.image_singleton]
  have hregC : IsSMulRegular C h := by
    change IsLeftRegular (algebraMap B (AdicCompletion J B) (f h))
    rw [hJ]
    exact (isLeftRegular_iff_isRegular.mp hreg).adicCompletion.left
  have hmap : J.map i = I.map c := Ideal.map_map _ _
  have hfg := hI.map f
  have hC : IsAdicComplete (J.map i) C :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete I C := (IsAdicComplete.map_algebraMap_iff _ _).mp (hmap ▸ hC)
  have hb := quotient_flat_of_local f I hf
  let g := Ideal.quotientMap (J.map i) i Ideal.le_comap_map
  have hg : g.Flat := RingHom.Flat.of_bijective (AdicCompletion.quotientMap_algebraMap_bijective_one hfg)
  let e := Ideal.quotEquivOfEq hmap
  have he : Ideal.quotientMap (I.map c) c Ideal.le_comap_map =
      e.toRingHom.comp (g.comp (Ideal.quotientMap J f Ideal.le_comap_map)) := by
    ext x
    rfl
  have hflat : Module.Flat (S ⧸ I) (C ⧸ I.map (algebraMap S C)) :=
    RingHom.flat_algebraMap_iff.mp (show (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat from
      he.symm ▸ (hb.comp hg).comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective))
  have : Module.Flat (S ⧸ I) (QuotSMulTop h C) := flat_quotSMulTop_of_flat_quotient h
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hregC

end

/-- Regularity of the prime persists modulo powers of the principal ideal after flat base change. -/
theorem regular_on_ideal_powers {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (I : Ideal B) [IsAddTorsionFree (B ⧸ I)] (p : Nat.Primes)
    (hp : IsSMulRegular C (p.val : C)) (hI : I = ⊥ ∨ ∃ h : B, IsLeftRegular h ∧ I = Ideal.span {h})
    (m : ℕ) : IsSMulRegular (C ⧸ ((I.map (algebraMap B C)) ^ m • ⊤ : Submodule C C)) (p.val : C) := by
  rcases hI with rfl | ⟨h, hh, rfl⟩
  · cases m with
    | zero =>
      rw [pow_zero, one_smul, isSMulRegular_quotient_iff_mem_of_smul_mem]
      exact fun _ _ => Submodule.mem_top
    | succ n =>
      rw [Ideal.map_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero _), zero_smul]
      exact ((Submodule.quotEquivOfEqBot _ rfl).isSMulRegular_congr _).mpr hp
  have hr : IsSMulRegular (B ⧸ Ideal.span {h}) (p.val : B) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  have hs : RingTheory.Sequence.IsWeaklyRegular B [h, (p.val : B)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hh.isSMulRegular, ((QuotSMulTop.equivQuotSpanSingleton h).isSMulRegular_congr _).mpr hr⟩
  have hs' := hs.of_flat (S := C)
  simp only [List.map_cons, List.map_nil, map_natCast] at hs'
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using hs'.isSMulRegular_quotSMulTop_pow m 1

/-- Completion at a sum with a complete ideal agrees with the principal completion under regularity modulo all powers. -/
theorem principal_sup_equiv {B : Type u} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (h : B)
    (hp : ∀ m : ℕ, IsSMulRegular (B ⧸ (I ^ m • ⊤ : Submodule B B)) h) :
    let J := Ideal.span {h}
    ∃ e : AdicCompletion J B ≃ₗ[B] AdicCompletion (J ⊔ I) B, ∀ x,
      e (AdicCompletion.of J B x) = AdicCompletion.of (J ⊔ I) B x := by
  let J := Ideal.span {h}
  let c := ((AdicCompletion.congr J (AdicCompletion.ofLinearEquiv I B)).restrictScalars B).trans
    (AdicCompletion.iteratedEquivSup B hp)
  refine ⟨c, fun x => ?_⟩
  exact (AdicCompletion.iteratedEquivSup_apply hp
    (AdicCompletion.of J _ (AdicCompletion.of I B x))).trans (AdicCompletion.iteratedToSup_of_of J I B x)

end Masullo.ADIV.AllOrders.AdamsCompletion
