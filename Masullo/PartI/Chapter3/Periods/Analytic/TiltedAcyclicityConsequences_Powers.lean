module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Powers_Imports

/-!
# Affinoid perfectoid terms of the analytic Kummer nerve

Paper: Complete I.3.5.3.1, p. 102, via BMS Lemma 5.5. We use the actual
pro-objects and the completion of their integral presheaf. Relative Frobenius
can be tested before completion, pointwise on locally constant functions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.Perfectoid
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Functions

variable {R : Type} [CommRing R] {T : Type} [TopologicalSpace T]
  {l : ℕ} [hl : Fact l.Prime]

private theorem dvd_functions (a : R) (f : LocallyConstant T R) (h : ∀ t, a ∣ f t) :
    LocallyConstant.const T a ∣ f := by
  classical
  let d : R → R := fun r => if hr : a ∣ r then hr.choose else 0
  refine ⟨f.map d, ?_⟩
  ext t
  change f t = a * d (f t)
  rw [show d (f t) = (h t).choose from dite_eq_left (h t)]
  exact (h t).choose_spec

private theorem functions_regular (T : Type) [TopologicalSpace T] (hr : (l : R) ∈ R⁰) :
    (l : LocallyConstant T R) ∈ (LocallyConstant T R)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro f h
  ext t
  have e := congrArg (LocallyConstant.evalRingHom t) h
  rw [map_mul, map_natCast, map_zero] at e
  exact mem_nonZeroDivisors_iff_left.mp hr _ e

private theorem functions_perfectoid (T : Type) [TopologicalSpace T]
    (hr : (l : R) ∈ R⁰) (a : R) (ha : a ^ l = l)
    (hi : Function.Injective (frobeniusModPow l (dvd_of_eq ha)))
    (hs : Function.Surjective fun x : ModP R l => x ^ l) :
    IsIntegralPerfectoid l PComp(l, LocallyConstant T R) := by
  let b := LocallyConstant.const T a
  have hb : b ^ l = l := by
    ext t
    change LocallyConstant.evalRingHom t (b ^ l) =
      LocallyConstant.evalRingHom t (l : LocallyConstant T R)
    rw [map_pow, map_natCast]
    exact ha
  have hreg : b ∈ (LocallyConstant T R)⁰ := by
    apply (TauCeti.pow_mem_nonZeroDivisors_iff hl.out.ne_zero).mp
    rw [hb]
    exact functions_regular T hr
  have hbij : Function.Bijective (frobeniusModPow l (dvd_of_eq hb)) := by
    constructor
    · apply (frobeniusModPow_injective_iff _).mpr
      intro f hf
      apply dvd_functions a
      intro t
      have ht := map_dvd (LocallyConstant.evalRingHom t) hf
      rw [map_pow, map_pow] at ht
      exact (frobeniusModPow_injective_iff _).mp hi _ ht
    · apply (frobeniusModPow_surjective_iff _).mpr
      intro f
      choose y z hz using (surjective_pow_modP_iff R).mp hs
      refine ⟨f.map y, f.map z, ?_⟩
      ext t
      apply Eq.trans _ (show (LocallyConstant.evalRingHom t) (b ^ l * f.map z) = _ from rfl)
      rw [map_mul, map_pow]
      change (LocallyConstant.evalRingHom t) (f - f.map y ^ l) = a ^ l * z (f t)
      rw [map_sub, map_pow, ha]
      exact hz (f t)
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hreg (dvd_of_eq hb) hbij
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe (I := span {b})
    (J := span {(l : LocallyConstant T R)}) ⟨l, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, hb]
  · rw [pow_one, span_singleton_le_span_singleton]
    exact (dvd_pow_self _ hl.out.ne_zero).trans (dvd_of_eq hb)

end Functions

section Plus

variable {R : Type} [CommRing R] {T : Type} [TopologicalSpace T] (l : ℕ) [Fact l.Prime]
local notation "A" => LocallyConstant T R
local notation "D" => PComp(l, A)
local notation "C" => PComp(l, R)
local notation "ev" t:max => AlgHom.toRingHom (KummerTorus.extend l
  (RingHom.toIntAlgHom (LocallyConstant.evalRingHom (Y := R) t)))

private theorem functions_dvd (n : ℕ) (f : D)
    (h : ∀ t : T, (l : C) ^ n ∣ (ev t) f) : (l : D) ^ n ∣ f := by
  obtain ⟨g,hg⟩ := approx l n f
  have hdvd : (l : A) ^ n ∣ g := by
    have he : (l : A) ^ n = LocallyConstant.const T ((l : R) ^ n) := by
      ext t
      change LocallyConstant.evalRingHom t ((l : A) ^ n) = (l : R) ^ n
      rw [map_pow, map_natCast]
    rw [he]
    apply dvd_functions
    intro t
    have ht := map_dvd (ev t) hg
    rw [map_pow, map_natCast, map_sub] at ht
    apply (KummerTorus.dvd_iff l n (g t)).mp
    have e : (ev t) (algebraMap A D g) = algebraMap R C (g t) := KummerTorus.extend_of l _ g
    rw [← e]
    simpa only [sub_sub_cancel] using dvd_sub (h t) ht
  simpa only [sub_add_cancel] using dvd_add hg ((KummerTorus.dvd_iff l n g).mpr hdvd)

/-- Pointwise tests detect elements of the completed ring of locally
constant functions. This uses all truncations, not just reduction mod p. -/
theorem completedLC_ext {x y : D} (h : ∀ t : T, (ev t) x = (ev t) y) : x = y := by
  have := KummerTorus.complete l A
  refine KummerTorus.eq_of_dvd l fun n => functions_dvd l n _ fun t => ?_
  rw [map_sub, h t, sub_self]
  exact dvd_zero _

/-- Regularity of p passes to completed locally constant functions. -/
theorem completedLC_regular (T : Type) [TopologicalSpace T] (hr : (l : R) ∈ R⁰) :
    (l : PComp(l, LocallyConstant T R)) ∈ PComp(l, LocallyConstant T R)⁰ :=
  completion_regular (functions_regular T hr)

/-- The relative Frobenius criterion for completed locally constant
functions on an arbitrary parameter space. -/
theorem completedLC_perfectoid (T : Type) [TopologicalSpace T]
    (hr : (l : R) ∈ R⁰) (a : R) (ha : a ^ l = l)
    (hi : Function.Injective (frobeniusModPow l (dvd_of_eq ha)))
    (hs : Function.Surjective fun x : ModP R l => x ^ l) :
    IsIntegralPerfectoid l PComp(l, LocallyConstant T R) :=
  functions_perfectoid T hr a ha hi hs

private theorem map_plus {Q V : Type} [CommRing Q] [CommRing V] (u : Q →+* V)
    (x : GenericRing l Q) (hx : x ∈ (GenericRing.pair l Q).plus) :
    localMap l (GenericRing l Q) (GenericRing l V) u x ∈ (GenericRing.pair l V).plus := by
  let v := localMap l (GenericRing l Q) (GenericRing l V) u
  let i := algebraMap Q (GenericRing l Q)
  let j := algebraMap V (GenericRing l V)
  let w := (v.comp i.range.subtype).codRestrict j.range (by
    rintro ⟨_,y,rfl⟩
    exact ⟨u y, (localMap_apply l _ _ u y).symm⟩)
  change IsIntegral (GenericRing.presentation l Q).ringOfDefinition x at hx
  change IsIntegral (GenericRing.presentation l V).ringOfDefinition (v x)
  rw [GenericRing.presentation_ring] at hx ⊢
  exact hx.map_of_comp_eq w v (RingHom.ext fun _ => rfl)

private theorem functions_plus (hr : (l : R) ∈ R⁰)
    (h : (GenericRing.pair l C).plus = (algebraMap C (GenericRing l C)).range) :
    (GenericRing.pair l D).plus = (algebraMap D (GenericRing l D)).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj (l : D) x
    have hdvd : (l : D) ^ n ∣ f := by
      apply functions_dvd
      intro t
      have ht := map_plus l (ev t) x hx
      rw [h] at ht
      obtain ⟨a,ha⟩ := ht
      have e := congrArg (localMap l (GenericRing l D) (GenericRing l C) (ev t)) hf
      rw [map_mul, map_pow, localMap_apply, localMap_apply, ← ha, map_natCast (ev t),
        ← map_pow, ← map_mul, (away_injective _ (completion_regular hr)).eq_iff] at e
      exact e ▸ dvd_mul_left _ _
    obtain ⟨g,hg⟩ := hdvd
    refine ⟨g,
      ((IsLocalization.Away.algebraMap_isUnit (S := GenericRing l D) (l : D)).pow n).mul_left_inj.mp ?_⟩
    rw [hf, hg, map_mul, map_pow, mul_comm]
  · rintro _ ⟨a,rfl⟩
    exact GenericRing.map_mem l D a

end Plus

/-- A model of the completed plus ring. Its localization with its p-adic
Tate topology is perfectoid and the integral elements are exactly the model. -/
@[expose] def PerfectoidPlus (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] : Prop :=
  IsIntegralPerfectoid l R ∧
  ∃ (_ : IsAdicComplete (span {(l : R)}) R) (hr : (l : R) ∈ R⁰),
    (GenericRing.pair l R).plus = (algebraMap R (GenericRing l R)).range ∧
    (letI := completeSpace_of_hasBasis (GenericRing.basis l R) hr
     letI := t2Space_of_hasBasis (GenericRing.basis l R) hr
     IsPerfectoidTateRing l (GenericRing l R))

/-- Paper: BMS Lemma 5.5, p. 46. Affinoid stages presenting the given
pro-object, with a perfectoid model for the completed colimit of plus rings.
The index category need not be the one witnessing membership in the site. -/
@[expose] def AffinoidPerfectoid {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (l : ℕ) [Fact l.Prime] (Y : AnalyticProEtale X hX) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  (∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (W : Stages Y.obj I),
    ∀ i, ∃ A : TateChart.{0}, Nonempty (A.space ≅ (AnalyticEtale.toAdic X).obj (W.F.obj i))) ∧
  ∃ (R : CommRingCat.{0}), Nonempty
    (((completedColimit (analyticData X hX) (analyticPlus X) l).obj (op Y)) ≅ R) ∧
    PerfectoidPlus l R

section

private theorem perfectoidPlus_lc {R : Type} [CommRing R] (l : ℕ) [Fact l.Prime]
    (T : Type) [TopologicalSpace T] (hr : (l : R) ∈ R⁰) (ha : ∃ a : R, a ^ l = l)
    (h : (GenericRing.pair l PComp(l, R)).plus =
      (algebraMap PComp(l, R) (GenericRing l PComp(l, R))).range)
    (hi : IsIntegralPerfectoid l PComp(l, LocallyConstant T R)) :
    PerfectoidPlus l PComp(l, LocallyConstant T R) := by
  have hreg := completion_regular (p := l) (A := LocallyConstant T R)
    (functions_regular (R := R) (l := l) T hr)
  have hc := KummerTorus.complete l (LocallyConstant T R)
  refine ⟨hi, hc, hreg, functions_plus (T := T) (R := R) l hr h, ?_⟩
  obtain ⟨a, ha⟩ := ha
  let d : LocallyConstant T R := LocallyConstant.const _ a
  have hd : d ^ l = l := by
    ext t
    change LocallyConstant.evalRingHom t (d ^ l) =
      LocallyConstant.evalRingHom t (l : LocallyConstant T R)
    rw [map_pow, map_natCast]
    exact ha
  apply generic_perfectoid (p := l) (A := PComp(l, LocallyConstant T R)) hreg
    (algebraMap (LocallyConstant T R) PComp(l, LocallyConstant T R) d)
  rw [← map_pow, hd, map_natCast]

private theorem chart_of_finite {X Y : AdicSpace.{0}} (A : TateChart.{0})
    [IsStronglyNoetherian A.R] (e : A.space ≅ X) (f : Y ⟶ X) (h : AffinoidFiniteEtale f) :
    ∃ B : TateChart.{0}, Nonempty (B.space ≅ Y) := by
  obtain ⟨B, _, u, hu, _⟩ := h A inferInstance e.hom
  have := hu.isIso_snd_of_isIso
  exact ⟨B, ⟨asIso u⟩⟩

end

section Nerve

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "L" => GenericLimit c b U
local notation "H" k:max => (Fin k → gamma q s.val.card 𝒪[Cyclo.C c])
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)
local notation "Z" k:max => periodFibrePowers c F s k
local instance tiltedPowerLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

private theorem plus_regular : (q : P) ∈ (↥P)⁰ := by
  apply mem_nonZeroDivisors_of_injective (f := (P).val.toRingHom) (fun _ _ e => Subtype.ext e)
  rw [map_natCast]
  exact (prime_unit c b U).mem_nonZeroDivisors

private theorem plus_root : ∃ a : P, a ^ q = q := by
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a,ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : 𝒪[c.C]) hp.out.pos
  refine ⟨algebraMap _ P (b a), ?_⟩
  rw [← map_pow, ← map_pow, ha, map_natCast, map_natCast]

/-- Paper: Complete I.3.5.3.1, p. 102. The completed function model of every
term of the nerve is integral perfectoid, including degree zero. -/
theorem periodNerveFunctions_perfectoid (k : ℕ) : IsIntegralPerfectoid q (N k) := by
  obtain ⟨a,ha⟩ := plus_root c F s
  have : IsIntegrallyClosedIn P L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure _ L) L)
  refine functions_perfectoid (H k) (plus_regular c F s) a ha
    (frobeniusModPow_injective («B» := L) _ ?_) (period_closureFrobenius c F s)
  apply (isUnit_pow_iff hp.out.ne_zero).mp
  rw [← map_pow, ha, map_natCast]
  exact prime_unit c b U

/-- Paper: Complete I.3.5.3.1, p. 102. Integral perfectoidness on the
geometric fibre powers, before sheafification. -/
theorem periodNerveCompleted_perfectoid (k : ℕ) :
    IsIntegralPerfectoid q ((completedColimit S (analyticPlus X) q).obj (op (Z k).Z)) := by
  have := periodNerveFunctions_perfectoid c F s k
  exact IsIntegralPerfectoid.of_ringEquiv
    (periodNerveCompleted c F s k).commRingCatIsoToRingEquiv.symm

/-- Paper: Complete I.3.5.3.1, p. 102. The completed locally constant
function model has the indicated plus ring and perfectoid generic fibre. -/
theorem periodNerveFunctions_plus (k : ℕ) : PerfectoidPlus q (N k) := by
  exact perfectoidPlus_lc q (H k) (plus_regular c F s) (plus_root c F s)
    (kummer_plus c b U) (periodNerveFunctions_perfectoid c F s k)

/-- Paper: BMS Lemma 5.5, p. 46. All the geometric powers of the period
cover have affinoid presentations and perfectoid completed Huber pairs. -/
theorem periodFibrePowers_affinoidPerfectoid (k : ℕ) :
    AffinoidPerfectoid hn q (Z k).Z := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, (Z k).W, ?_⟩,
    CommRingCat.of (N k), ⟨periodNerveCompleted c F s k⟩, periodNerveFunctions_plus c F s k⟩
  rintro ⟨n⟩
  let : IsStronglyNoetherian (affineChart c E).R :=
    inferInstanceAs (IsStronglyNoetherian (GenericRing q
      (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E))))
  exact chart_of_finite (affineChart c E) (Iso.refl _) _ (periodPower_finite c F s k n)

/-- Paper: BMS Lemma 5.5, p. 46. The same predicate on the source itself,
independently of the choices in degree zero of the nerve. -/
theorem periodObject_affinoidPerfectoid : AffinoidPerfectoid hn q (periodObject c F s) := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, sequenceStages (periodTower c F s), ?_⟩,
    CommRingCat.of B, ⟨periodCompletedIso c F s⟩, period_isIntegralPerfectoid c F s,
    inferInstanceAs (IsAdicComplete (span {(q : B)}) B), kummer_regular c b U, kummer_plus c b U,
    period_perfectoid c F s⟩
  exact fun i => ⟨(periodModel c F s i.unop).chart, ⟨Iso.refl _⟩⟩

end Nerve

end Masullo.Foundations.PrismaticSite.AOmega
