module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve_Imports

/-!
# The Čech nerve of the fixed Kummer frame

Paper: Complete I.3.5.3.1, p. 102, via BMS §5 and Proposition 9.14.
The slots are the original indexed frame coordinates. No enumeration of
a finite set of completed units or enlargement of the tower is used.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open TauCeti.Perfectoid
open scoped nonZeroDivisors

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

section Transitions

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
  (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  {Y X : C} {f : Y ⟶ X}

/-- Pull back a morphism along a nonempty finite family of legs simultaneously.
The first leg gives an ordinary pullback, then the remaining legs are pulled
back from that object. -/
private theorem simultaneousChange (hf : P f) {k : ℕ} {T W : C}
    (u : T ⟶ W) (r : Fin (k+1) → (T ⟶ Y)) (s : Fin (k+1) → (W ⟶ X))
    (comm : ∀ i, r i ≫ f = u ≫ s i)
    (ext : ∀ {D : C} {a b : D ⟶ T}, a ≫ u = b ≫ u → (∀ i, a ≫ r i = b ≫ r i) → a = b)
    (lift : ∀ {D : C} (a : D ⟶ W) (b : Fin (k+1) → (D ⟶ Y)),
      (∀ i, b i ≫ f = a ≫ s i) → ∃ l, l ≫ u = a ∧ ∀ i, l ≫ r i = b i) : P u := by
  induction k generalizing W with
  | zero =>
    apply MorphismProperty.of_isPullback (g := f) (f := s 0) (f' := r 0) _ hf
    refine IsPullback.mk' (comm 0) (fun _ _ _ h e => ext e (fun i => ?_)) ?_
    · rwa [show i = (0 : Fin (0+1)) from Fin.ext (by omega)]
    · intro D a b h
      obtain ⟨l,hl,hr⟩ := lift b (fun _ => a) (fun i =>
        h.trans (congrArg (fun j => b ≫ s j) (show (0 : Fin (0+1)) = i from Fin.ext (by omega))))
      exact ⟨l,hr 0,hl⟩
  | succ k ih =>
    let a := pullback.lift (r 0) u (comm 0)
    let d := pullback.snd f (s 0)
    have hd : P d := P.pullback_snd _ _ hf
    have ha : a ≫ d = u := pullback.lift_snd _ _ _
    rw [← ha]
    refine P.comp_mem _ _ (ih a (fun i => r i.succ) (fun i => d ≫ s i.succ) ?_ ?_ ?_) hd
    · intro i
      rw [comm, ← Category.assoc, ha]
    · intro D v w h hr
      apply ext
      · rw [← ha, ← Category.assoc, h, Category.assoc]
      intro i
      cases i using Fin.cases with
      | zero =>
        have he := congrArg (fun z => z ≫ pullback.fst f (s 0)) h
        simpa only [a, Category.assoc, pullback.lift_fst] using he
      | succ i => exact hr i
    · intro D v w h
      obtain ⟨l,hl,hr⟩ := lift (v ≫ d)
        (Fin.cons (v ≫ pullback.fst f (s 0)) w) (by
          intro i
          cases i using Fin.cases with
          | zero => rw [Fin.cons_zero, Category.assoc, pullback.condition, Category.assoc]
          | succ i => rw [Fin.cons_succ, h, Category.assoc])
      refine ⟨l, pullback.hom_ext ?_ ?_, fun i => ?_⟩
      · rw [Category.assoc, pullback.lift_fst]
        exact hr 0
      · rw [Category.assoc, pullback.lift_snd, hl]
      · simpa only [Fin.cons_succ] using hr i.succ

private theorem powerChange (hf : P f) {k : ℕ} {T W : C}
    {r : Fin (k+1) → (T ⟶ Y)} {s : Fin (k+1) → (W ⟶ X)}
    (hr : IsPower r) (hs : IsPower s)
    (u : T ⟶ W) (comm : ∀ i, r i ≫ f = u ≫ s i) : P u := by
  refine simultaneousChange P hf u r s comm (fun _ h => hr.ext h) ?_
  intro D a b h
  obtain ⟨l,hl,_⟩ := hr D b
  refine ⟨l,hs.ext ?_,hl⟩
  intro i
  rw [Category.assoc, ← comm, ← Category.assoc, hl, h]

end Transitions

section Normalization

private theorem sendIntegral {R L : Type} [CommRing R] [CommRing L]
    (f : R →+* L) {M : Subring R} (N : Subring L) [IsIntegrallyClosedIn N L]
    (h : ∀ t ∈ M, f t ∈ N) {x : R} (hx : IsIntegral M x) : f x ∈ N := by
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  exact hx.map_of_comp_eq ((f.comp M.subtype).codRestrict N (fun t => h _ t.property)) f
    (RingHom.ext fun _ => rfl)

private theorem reflectIntegral {A R L : Type} [CommRing A] [CommRing R] [CommRing L]
    [Algebra A L] (f : R →+* L) (hf : Function.Injective f)
    (M : Subring R) [IsIntegrallyClosedIn M R]
    (h : ∀ a : A, ∃ t ∈ M, f t = algebraMap A L a)
    {x : R} (hx : IsIntegral A (f x)) : x ∈ M := by
  obtain ⟨n, c, hc⟩ := isIntegral_iff_exists_pow_add_sum_smul_eq_zero.mp hx
  choose g hg he using h
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  refine isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mpr
    ⟨n, fun i => g (c i), fun _ _ => hg _, hf ?_⟩
  simp only [map_add, map_pow, map_sum, map_mul, he, map_zero, ← Algebra.smul_def]
  exact hc

private theorem powerFinite {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    {Y : AnalyticEtale X} {f : Y ⟶ AnalyticEtale.base hX}
    (hf : AffinoidFiniteEtale Y.π) {k : ℕ}
    {Z : AnalyticEtale X} {g : Z ⟶ AnalyticEtale.base hX} (h : IsFibrePower f k g) :
    AffinoidFiniteEtale Z.π := by
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  let F := AnalyticEtale.toAdic X
  have he {W : AnalyticEtale X} (a : W ⟶ AnalyticEtale.base hX) : F.map a = W.π :=
    (Category.comp_id _).symm.trans (AnalyticEtale.w a)
  have h' : AffinoidFiniteEtale (F.map f) := (he f).symm ▸ hf
  induction k generalizing Z with
  | zero =>
    obtain ⟨i,_,_⟩ := h
    rw [← AnalyticEtale.w i]
    apply AffinoidFiniteEtale.comp _ hf
    intro A _ a
    exact ⟨A, 𝟙 _, a ≫ inv (F.map i),
      IsPullback.of_horiz_isIso ⟨by simp [F]⟩, by
        erw [FiniteChart, ofPairHomEquiv_id]
        exact Pair.Hom.isFiniteEtale_id _⟩
  | succ k ih =>
    obtain ⟨W,r,u,v,hr,hs,_⟩ := h
    rw [← AnalyticEtale.w v]
    exact (h'.baseChange (hs.map F).flip).comp (ih hr)

private def genericEquiv (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    GenericRing p A ≃+* GenericRing p B := by
  refine RingEquiv.ofRingHom (localMap p _ _ e.toRingHom) (localMap p _ _ e.symm.toRingHom)
    (generic_ext p fun x => ?_) (generic_ext p fun x => ?_)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap B _) (e.apply_symm_apply x)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap A _) (e.symm_apply_apply x)

end Normalization

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => frameTower c F
local notation "M" n:max => (frameModel c F n)
local notation "K" n:max => Kn(q, c, b, U, n)

local instance fixedPowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => frameFibrePowers c F k

local notation "L" => GenericLimit c b U

/-- Change of scalars on the base of the finite frame coordinates. -/
def frameScalars : (affineChart c E).R ≃+* GenericRing q A :=
  genericEquiv q (EnlargedKummer.formalEquiv c F).symm

private theorem frameScalars_over (n : ℕ) (x : (affineChart c E).R) :
    localMap q (GenericRing q A) (K n) (base c b U n) (frameScalars c E F x) =
      frameMap c F n x := by
  suffices h : (localMap q (GenericRing q A) (K n) (base c b U n)).comp
      (frameScalars c E F).toRingHom = frameMap c F n from DFunLike.congr_fun h x
  apply generic_ext q («B» := Model)
  intro y
  apply ProEtale.intoK_injective c b U n
  change intoK c b U n (localMap q (GenericRing q A) (K n) (base c b U n)
    (localMap q (GenericRing q Model) (GenericRing q A) (EnlargedKummer.formalEquiv c F).symm.toRingHom
      (algebraMap Model _ y))) = _
  rw [localMap_apply, localMap_apply, ← modelToK_apply, modelToK_base]
  exact (frameMap_model c F n y).symm

private theorem framePower_finite (k n : ℕ) :
    AffinoidFiniteEtale ((frameFibrePowers c F k).W.F.obj (op n)).π :=
  powerFinite hn («Y» := (M n).obj) (affinoidFiniteEtale_of_chart (M n).finiteπ)
    ((frameFibrePowers c F k).stage (op n))

/-- The coordinate inclusion of a normalized finite chart. -/
private def frameInclusion (n : ℕ) : (M n).chart.R →+* L :=
  (intoK c b U n).comp (M n).coord.toRingHom

private theorem frameInclusion_apply (n : ℕ) (x : Model) :
    frameInclusion c E F n ((M n).map.toRingHom (algebraMap Model (GenericRing q Model) x)) =
      algebraMap A L ((EnlargedKummer.formalEquiv c F).symm x) := by
  change intoK c b U n ((M n).coord _) = _
  erw [FiniteModel.over, frameMap_model]

/-- The finite analytic plus rings are the pullbacks of the normalized infinite plus ring. -/
private theorem frameInclusion_mem (n : ℕ) (x : (M n).chart.R) :
    frameInclusion c E F n x ∈ plus c b U ↔ x ∈ (M n).chart.pair.plus := by
  have := (M n).chart.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  constructor
  · apply reflectIntegral («A» := A) (frameInclusion c E F n)
      ((intoK_injective c b U n).comp (M n).coord.injective) _
    intro a
    let t := (EnlargedKummer.formalEquiv c F) a
    refine ⟨(M n).map.toRingHom (algebraMap Model (GenericRing q Model) t),
      (M n).map.map_mem_plus _ (GenericRing.map_mem q Model t), ?_⟩
    rw [frameInclusion_apply, RingEquiv.symm_apply_apply]
  · intro hx
    let N := (plus c b U).toSubring
    have : IsIntegrallyClosedIn N L := inferInstanceAs
      (IsIntegrallyClosedIn (integralClosure A L) L)
    have h := (M n).finite.plus_eq
    rw [h] at hx
    refine sendIntegral (frameInclusion c E F n) («M» := (affinePair c E).plus.map
      (M n).map.toRingHom) N ?_ hx
    rintro _ ⟨t, ht, rfl⟩
    rw [affinePair_plus] at ht
    refine sendIntegral ((frameInclusion c E F n).comp (M n).map.toRingHom)
      («M» := (algebraMap Model (GenericRing q Model)).range) N ?_ ht
    rintro _ ⟨a, rfl⟩
    erw [RingHom.comp_apply, frameInclusion_apply]
    exact (plus c b U).algebraMap_mem _

section Integral

local notation "W" k:max => PowerPresentation.W (Z k)
local notation "J" k:max => Functor.rightOp (Stages.F (W k)) ⋙ Γ

local instance baseStrong : IsStronglyNoetherian (affineChart c E).R :=
  inferInstanceAs (IsStronglyNoetherian (GenericRing q Model))

private def powerChart (k n : ℕ) :=
  tensorChart c b U (frameScalars c E F) (M n) (fun t => ((Z k).leg t).app (op n))
    (frameMap_finiteEtale c F n) (frameScalars_over c E F n)
    (frameInclusion_mem c E F n) ((Z k).finitePower (op n)) (framePower_finite c E F k n)

/-- Integral functions on each geometric stage, in edge coordinates. -/
private def finiteSections (k n : ℕ) :
    (J k).obj n ≃+* (tableMap c b U k n).range :=
  chartTables c b U (frameScalars c E F) (M n) (fun t => ((Z k).leg t).app (op n))
    (powerChart c E F k n)

/-- The compatible finite-level inclusion into locally constant functions. -/
private def finiteFunctions (k n : ℕ) : (J k).obj n →+* LC k :=
  (tableMap c b U k n).range.subtype.comp (finiteSections c E F k n).toRingHom

private theorem finiteFunctions_injective (k n : ℕ) : Function.Injective (finiteFunctions c E F k n) :=
  fun _ _ h => (finiteSections c E F k n).injective (Subtype.ext h)

private theorem finiteFunctions_exhaust (k : ℕ) (x : LC k) :
    ∃ n y, finiteFunctions c E F k n y = x := by
  obtain ⟨n,h⟩ := exists_table c b U k x
  obtain ⟨y,hy⟩ := (finiteSections c E F k n).surjective ⟨x,h⟩
  exact ⟨n,y,congrArg Subtype.val hy⟩

variable {k l m n : ℕ}

private theorem finiteFunctions_nat (k : ℕ) (r : m ⟶ n) (x : (J k).obj m) :
    finiteFunctions c E F k n ((J k).map r x) = finiteFunctions c E F k m x := by
  apply LocallyConstant.ext
  intro g
  have h := chartTables_nat c b U (frameScalars c E F) (M n) (M m)
    (fun t => ((Z k).leg t).app (op n)) (fun t => ((Z k).leg t).app (op m))
    (powerChart c E F k m) (powerChart c E F k n) (leOfHom r) id ((W k).F.map r.op)
    (frameMap_transition c F _) (fun t => ((Z k).leg t).naturality r.op)
    ((Z k).finitePower (op m)) x g g 1 (fun i => (one_mul _).symm)
  rw [map_one] at h
  exact h

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9. The integral presheaf on
the actual self-fibre powers of the fixed frame cover. -/
def frameNerveIntegral (k : ℕ) : (I).obj (op (Z k).Z) ≃+* LC k :=
  unionSections («S» := S) («Y» := (Z k).Z) (W k) Γ (finiteFunctions c E F k)
    (fun {_ _} => finiteFunctions_nat c E F k)
    (finiteFunctions_injective c E F k) (finiteFunctions_exhaust c E F k)

private theorem frameNerveIntegral_leg (k n : ℕ) (x : (J k).obj n) :
    frameNerveIntegral c E F k (sectionLeg («S» := S) («Y» := (Z k).Z) (W k) Γ n x) =
      finiteFunctions c E F k n x :=
  unionSections_leg («S» := S) («Y» := (Z k).Z) (W k) Γ (finiteFunctions c E F k)
    (fun {_ _} => finiteFunctions_nat c E F k)
    (finiteFunctions_injective c E F k) (finiteFunctions_exhaust c E F k) n x

/-- The product coordinates for the frame at the specified stage. -/
def frameTensorChart (k n : ℕ) := powerChart c E F k n

/-- Integral sections at a power of the fixed frame come from a finite stage. -/
theorem frameIntegral_surj (k : ℕ) (x : (I).obj (op (Z k).Z)) :
    ∃ n y, sectionLeg («S» := S) («Y» := (Z k).Z) (W k) Γ n y = x := by
  obtain ⟨n, y, hy⟩ := finiteFunctions_exhaust c E F k (frameNerveIntegral c E F k x)
  exact ⟨n, y, (frameNerveIntegral c E F k).injective
    ((frameNerveIntegral_leg c E F k n y).trans hy)⟩

/-- A frame tensor is evaluated on all relative vertices of the given edge tuple. -/
theorem frame_tensor_eval (k n : ℕ) (x : (J k).obj n) (g : H k) :
    (frameNerveIntegral c E F k
      (sectionLeg («S» := S) («Y» := (Z k).Z) (W k) Γ n x) g).val =
      tensorPoint c b U n g ((frameTensorChart c E F k n).sections x).val := by
  rw [frameNerveIntegral_leg]
  exact chartTables_apply c b U (frameScalars c E F) (M n) (fun t => ((Z k).leg t).app (op n))
    (powerChart c E F k n) x g

/-- Read a base function in degree zero on the zeroth finite stage. -/
theorem frameNerveIntegral_base (y : (X).obj.plusSubring ⊤) (g : H 0) :
    (frameNerveIntegral c E F 0
      (sectionLeg («S» := S) («Y» := (Z 0).Z) (W 0) Γ 0
        (adicPlus.map ((W 0).F.obj (op 0)).π.op y)) g).val =
      intoK c b U 0 (frameMap c F 0 ((chartFunctions (affineChart c E)).hom y.val)) := by
  erw [frameNerveIntegral_leg c E F 0 0]
  exact chartTables_base c b U (frameScalars c E F) (M 0)
    (fun t => ((Z 0).leg t).app (op 0)) (powerChart c E F 0 0) y g

/-- Pullback on the actual pro-étale integral presheaf, written in
the locally constant coordinates given by the tensor charts. -/
private def frameSelect (σ : Fin (k+1) → Fin (l+1)) : LC k →+* LC l :=
  (frameNerveIntegral c E F l).toRingHom.comp
    (((I).map ((Z k).select (Z l) σ).op).hom.comp (frameNerveIntegral c E F k).symm.toRingHom)

private theorem frameSelect_apply (σ : Fin (k+1) → Fin (l+1)) (y : (I).obj (op (Z k).Z)) :
    frameSelect c E F σ (frameNerveIntegral c E F k y) =
      frameNerveIntegral c E F l ((I).map ((Z k).select (Z l) σ).op y) := by
  exact congrArg (frameNerveIntegral c E F l) (congrArg ((I).map ((Z k).select (Z l) σ).op).hom
    ((frameNerveIntegral c E F k).symm_apply_apply y))

private theorem frameSelect_finite (σ : Fin (k+1) → Fin (l+1)) (x : (J k).obj n) :
    frameSelect c E F σ (finiteFunctions c E F k n x) =
      finiteFunctions c E F l n ((Γ).map ((Z k).pick (Z l) σ (op n)).op x) := by
  rw [← frameNerveIntegral_leg, ← frameNerveIntegral_leg]
  have h := ConcreteCategory.congr_hom (sectionLeg_nat (W k) (W l) Γ
    ((Z k).select (Z l) σ) _ ((Z k).represents_select (Z l) σ) n) x
  rw [frameSelect_apply]
  exact congrArg (frameNerveIntegral c E F l) h

private theorem frameSelect_point (σ : Fin (k+1) → Fin (l+1)) (x : LC k)
    (g : H k) (y : H l) (a : G) (ha : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    frameSelect c E F σ x y = plusAction c b U a (x g) := by
  obtain ⟨n,z,rfl⟩ := finiteFunctions_exhaust c E F k x
  rw [frameSelect_finite]
  refine chartTables_nat c b U (frameScalars c E F) (M n) (M n)
    (fun t => ((Z l).leg t).app (op n)) (fun t => ((Z k).leg t).app (op n))
    (powerChart c E F k n) (powerChart c E F l n) le_rfl σ ((Z k).pick (Z l) σ (op n))
    (frameMap_transition c F _) ?_ ((Z k).finitePower (op n)) z g y a ha
  intro t
  refine ((Z k).pick_leg (Z l) σ (op n) t).trans ?_
  refine (Category.comp_id _).symm.trans ?_
  exact congrArg (fun u => ((Z l).leg (σ t)).app (op n) ≫ u) ((V).map_id (op n)).symm

/-- Pullback along a vertex selection, computed at a tuple in the
fibre powers of the coordinate tower. -/
theorem frameNerveIntegral_select (σ : Fin (k+1) → Fin (l+1))
    (x : (I).obj (op (Z k).Z)) (g : H k) (y : H l) (a : G)
    (ha : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    frameNerveIntegral c E F l ((I).map ((Z k).select (Z l) σ).op x) y =
      plusAction c b U a (frameNerveIntegral c E F k x g) := by
  rw [← frameSelect_apply]
  exact frameSelect_point c E F σ _ g y a ha

private theorem frameSelect_first (k : ℕ) :
    frameSelect c E F (Fin.succ : Fin (k+1) → Fin (k+2)) =
      integralReparam c b U (k := k) (l := k+1)
        ⟨fun g => g 0, continuous_apply _⟩ ⟨Fin.tail, by fun_prop⟩ := by
  apply RingHom.ext
  intro x
  apply LocallyConstant.ext
  intro g
  rw [integralReparam_apply]
  exact frameSelect_point c E F Fin.succ x (Fin.tail g) g (g 0) (Fin.partialProd_succ' g)

private theorem frameSelect_later (j : Fin (k+1)) :
    frameSelect c E F j.succ.succAbove =
      integralReparam c b U (k := k) (l := k+1) (ContinuousMap.const _ 1)
        (contractEdges j) := by
  apply RingHom.ext
  intro x
  apply LocallyConstant.ext
  intro g
  rw [integralReparam_apply, ContinuousMap.const_apply, contractEdges_apply]
  exact frameSelect_point c E F _ x _ g 1 (fun i => by
    rw [one_mul, Fin.partialProd_contractNth]
    rfl)

end Integral

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "N" k:max => PComp(q, LC k)

private def nerveIso (k : ℕ) : (Dₖ k) ≅ CommRingCat.of (LC k) :=
  (frameNerveIntegral c E F k).toCommRingCatIso

/-- Completion of the computed integral Čech presheaf, in all degrees. -/
def frameNerveCompleted (k : ℕ) : Cₖ k ≅ CommRingCat.of (N k) :=
  (completeRing q).mapIso (nerveIso c E F k)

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
private theorem frameNerveFunctions_perfectoid (k : ℕ) : IsIntegralPerfectoid q (N k) := by
  obtain ⟨a,ha⟩ := plus_root c E F
  have : IsIntegrallyClosedIn P L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure _ L) L)
  refine functions_perfectoid (H k) (plus_regular c E F) a ha
    (frobeniusModPow_injective («B» := L) _ ?_) (frameFrobenius c F)
  apply (isUnit_pow_iff hp.out.ne_zero).mp
  rw [← map_pow, ha, map_natCast]
  exact prime_unit c b U

/-- Paper: Complete I.3.5.3.1, p. 102. The completed locally constant
function model has the indicated plus ring and perfectoid generic fibre. -/
private theorem frameNerveFunctions_plus (k : ℕ) : PerfectoidPlus q (N k) := by
  exact perfectoidPlus_lc q (H k) (plus_regular c E F) (plus_root c E F)
    (kummer_plus c b U) (frameNerveFunctions_perfectoid c E F k)

/-- The completed fibre powers of the frame are integral perfectoid. -/
theorem framePower_perfectoid (k : ℕ) : IsIntegralPerfectoid q (Cₖ k : CommRingCat) := by
  have := frameNerveFunctions_perfectoid c E F k
  exact IsIntegralPerfectoid.of_ringEquiv
    (frameNerveCompleted c E F k).commRingCatIsoToRingEquiv.symm

/-- Multiplication by p on the completed integral sections is injective. -/
theorem framePower_regular (k : ℕ) : (q : (Cₖ k : CommRingCat)) ∈ (Cₖ k : CommRingCat)⁰ := by
  let e := (frameNerveCompleted c E F k).commRingCatIsoToRingEquiv
  apply mem_nonZeroDivisors_of_injective (f := e.toRingHom) e.injective
  rw [map_natCast]
  exact (frameNerveFunctions_plus c E F k).2.choose_spec.choose

/-- The same presentation that computes the integral sections consists of
affinoids and has finite étale surjective transitions. -/
theorem frameFibrePowers_admissible (k : ℕ) :
    AdmissibleAffinoidPerfectoid hn q (Z k).Z := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, (Z k).W, ?_, ?_⟩,
    CommRingCat.of (N k), ⟨frameNerveCompleted c E F k⟩, frameNerveFunctions_plus c E F k⟩
  · intro i j f
    have := analyticTransitionChange X hn
    exact powerChange (S).transition (sequence_transitions S V (frameStep c F) f)
      ((Z k).finitePower i) ((Z k).finitePower j) _ (fun t => (((Z k).leg t).naturality f).symm)
  · rintro ⟨n⟩
    let := baseStrong c E
    exact chart_of_finite (affineChart c E) (Iso.refl _) _ (framePower_finite c E F k n)

/-- The base map on the affine generic fibre transported from its smooth formal model. -/
@[expose] def affineGenericBase : X ⟶ (Analytification.ground c.C).space :=
  (smoothModelRigidIso c E).inv ≫ Specialization.rigidBase (smoothModel c E)

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

attribute [local instance] nerve_nonunit

/-- Noninvertibility of p passes from the completed frame ring to each power. -/
theorem frameNerve_nonunit (k : ℕ) : Fact ¬IsUnit (q : (Cₖ k : CommRingCat)) :=
  completion_nonunit q (nerveIso c E F k) (nerve_nonunit c b U k)

attribute [local instance] frameNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "Lₖ" k:max => WittVector q (PreTilt (N k) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakCochain : TopologicalSpace W := weakTopology c b U
local instance ringCochain : IsTopologicalRing W := topologicalWitt c b U

private def wittIso (k : ℕ) : Tₖ k ≃+* Lₖ k :=
  @transportWitt q hp (Dₖ k) (CommRingCat.of (LC k))
    (frameNerve_nonunit c E F k) (nerve_nonunit c b U k) (nerveIso c E F k)

/-- Witt coefficients on the actual geometric fibre power, before sheafification. -/
def frameNerveWitt (k : ℕ) : Tₖ k ≃+* C(H k, W) :=
  (wittIso c E F k).trans (nerveWittEquiv c b U k)

/-- Evaluate the fixed-frame Witt trivialization before sheafification. -/
theorem frameNerveWitt_apply (k : ℕ) (x : Tₖ k) :
    frameNerveWitt c E F k x =
      nerveWittEquiv c b U k (@transportWitt q hp (Dₖ k) (CommRingCat.of (LC k))
        (frameNerve_nonunit c E F k) (nerve_nonunit c b U k)
        (frameNerveIntegral c E F k).toCommRingCatIso x) := by rfl

variable {k l : ℕ}

/-- A pullback on Witt coefficients induced by a map of the geometric powers. -/
@[expose] def frameWittSelect (σ : Fin (k+1) → Fin (l+1)) : Tₖ k →+* Tₖ l :=
  @pullWitt q hp (Dₖ k) (Dₖ l) (frameNerve_nonunit c E F k) (frameNerve_nonunit c E F l) ((I).map ((Z k).select (Z l) σ).op)

private theorem wittIso_select (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    wittIso c E F l (frameWittSelect c E F σ x) =
      @pullWitt q hp (CommRingCat.of (LC k)) (CommRingCat.of (LC l))
        (nerve_nonunit c b U k) (nerve_nonunit c b U l) (CommRingCat.ofHom (frameSelect c E F σ)) (wittIso c E F k x) := by
  refine @transportWitt_naturality q hp (Dₖ k) (CommRingCat.of (LC k))
    (Dₖ l) (CommRingCat.of (LC l)) (frameNerve_nonunit c E F k) (nerve_nonunit c b U k)
    (frameNerve_nonunit c E F l) (nerve_nonunit c b U l) (nerveIso c E F k) (nerveIso c E F l)
    ((I).map ((Z k).select (Z l) σ).op) _ ?_ x
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  exact frameSelect_apply c E F σ y

private theorem witt_first (x : Tₖ k) :
    wittIso c E F (k+1) (frameWittSelect c E F Fin.succ x) =
      firstFace c b U k (wittIso c E F k x) := by
  rw [wittIso_select, frameSelect_first]
  rfl

private theorem witt_later (j : Fin (k+1)) (x : Tₖ k) :
    wittIso c E F (k+1) (frameWittSelect c E F j.succ.succAbove x) =
      laterFace c b U j (wittIso c E F k x) := by
  rw [wittIso_select, frameSelect_later]
  rfl

/-- Forgetting a vertex other than the first acts on functions by contracting
the adjacent edges. In particular it preserves all constant functions. -/
theorem frameNerveWitt_later (j : Fin (k+1)) (x : Tₖ k) (g : H (k+1)) :
    frameNerveWitt c E F (k+1) (frameWittSelect c E F j.succ.succAbove x) g =
      frameNerveWitt c E F k x (Fin.contractNth j (· * ·) g) := by
  change nerveWittEquiv c b U _ (wittIso c E F _ _) g = _
  rw [witt_later]
  exact laterFace_apply c b U j (wittIso c E F k x) g

/-- The alternating sum of the actual pullbacks omitting one vertex. -/
@[expose] def frameCechBoundary (k : ℕ) (x : Tₖ k) : Tₖ (k+1) :=
  frameWittSelect c E F Fin.succ x +
    ∑ j : Fin (k+1), (-1 : ℤ) ^ (j.val+1) • frameWittSelect c E F j.succ.succAbove x

private theorem transportBoundary (x : Tₖ k) :
    wittIso c E F (k+1) (frameCechBoundary c E F k x) =
      nerveBoundary c b U k (wittIso c E F k x) := by
  delta frameCechBoundary nerveBoundary
  simp only [map_add, map_sum, map_zsmul, witt_first, witt_later]

local instance cochainScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥
local notation "Rep" => kummerRepresentation c b U

/-- Paper: Complete I.3.5.3.1, p. 102. The geometric alternating Čech
differential on the completed, tilted Witt presheaf becomes exactly the
continuous inhomogeneous differential, including the initial action. -/
theorem frameCechBoundary_apply (k : ℕ) (x : Tₖ k) (g : H (k+1)) :
    frameNerveWitt c E F (k+1) (frameCechBoundary c E F k x) g =
      (show C(H (k+1), (Rep).V) from ((continuousCochains c b U).d k (k+1)).hom
        (frameNerveWitt c E F k x)) g := by
  change nerveWittEquiv c b U _ (wittIso c E F _ _) g = _
  rw [transportBoundary]
  exact nerveBoundary_apply c b U k (wittIso c E F k x) g

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
