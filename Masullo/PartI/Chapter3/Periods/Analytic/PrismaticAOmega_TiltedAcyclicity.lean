module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Lifts
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Imports

/-!
# Tilted acyclicity on affinoid perfectoid objects

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.5 and Lemma 5.6.

`AdmissibleTiltedAcyclicity` is reduced to one statement on the presheaf of
integral functions modulo p: every covering of an affinoid perfectoid object is
reached by successive coverings by affinoid perfectoid objects whose Čech complex
modulo p is exact up to nonunits. The passage to the sheaf, to the tilt and to
derived cohomology is proved here. No theorem of the literature is used.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti Stacks.CechSite
open TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}} (u : X ⟶ (Analytification.ground c.C).space)

section Scalars

include u in
/-- The prime p is regular on integral functions over the ground field. -/
theorem analytic_regular (i : (AnalyticEtale X)ᵒᵖ) :
    (p.val : (analyticPlus X).obj i) ∈ ((analyticPlus X).obj i)⁰ :=
  adicPlus_regular p.val (op ((AnalyticEtale.toAdic X).obj i.unop))
    (Specialization.scalar_unit (K := c.C) (i.unop.π ≫ u) p.val (prime_field_ne_zero c))

include c u in
/-- Divisibility of integral functions by p is local for the pro-étale topology. -/
theorem testable_prime (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    Testable (ProEtale.analyticData X hX) (analyticPlus X)
      (p.val : (analyticPlus X).obj (op (⊤_ (AnalyticEtale X)))) := by
  let := AnalyticEtale.finiteLimits hX
  intro U R hR f h
  exact dvd_of_cover hX hR _
    (Specialization.scalar_unit (K := c.C) ((⊤_ (AnalyticEtale X)).π ≫ u) p.val
      (prime_field_ne_zero c)) f h

/-- Divisibility of integral functions by a square root of p is local for the
pro-étale topology. -/
theorem testable_sqrt (hX : X.IsLocallyNoetherianAnalytic) {m : 𝒪[c.C]}
    (hm : m ^ 2 = (p.val : 𝒪[c.C])) :
    letI := AnalyticEtale.finiteLimits hX
    Testable (ProEtale.analyticData X hX) (analyticPlus X)
      (analyticScalars c (geometricScalars c u) hX m) := by
  let := AnalyticEtale.finiteLimits hX
  intro U R hR f h
  refine dvd_of_cover hX hR _ ?_ f h
  let A := ((AnalyticEtale.toAdic X).obj (⊤_ (AnalyticEtale X))).obj.plusSubring ⊤
  let r : 𝒪[c.C] →+* A := analyticScalars c (geometricScalars c u) hX
  have hs : (r m).val ^ 2 = (p.val : ((AnalyticEtale.toAdic X).obj
      (⊤_ (AnalyticEtale X))).obj.toRingPresheafedSpace.presheaf.obj (op ⊤)) := by
    have := congrArg A.subtype
        ((map_pow r m 2).symm.trans ((congrArg r hm).trans (map_natCast r _)))
    rwa [map_pow, map_natCast] at this
  have hu := Specialization.scalar_unit (K := c.C) ((⊤_ (AnalyticEtale X)).π ≫ u) p.val
    (prime_field_ne_zero c)
  exact isUnit_of_mul_isUnit_left ((sq _).symm.trans hs ▸ hu)

end Scalars

section Obligation

/-- The coverings by a collection of objects whose Čech complex of integral functions
modulo p is exact up to every nonunit of the integers of the field. -/
@[expose] def exactCovers (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (B : Set (AnalyticProEtale X hX))
        (U : AnalyticProEtale X hX) :
    Set (CartanCover (ProEtale.analyticTopology X hX) B U) :=
  letI := AnalyticEtale.finiteLimits hX
  {E | ∀ x : 𝒪[c.C], ¬ IsUnit x →
    @ModExact _ _ _ (ProEtale.analyticData X hX) (analyticPlus X) p hp c
      (analyticScalars c (geometricScalars c u) hX) U E.family E.products x}

/-- A collection of objects with perfectoid completed rings of integral functions, on
which every covering sieve is reached by successive coverings from the collection which
are almost exact modulo p. -/
structure PerfectoidCechData (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (B : Set (AnalyticProEtale X hX)) : Prop where
  /-- The completed ring of integral functions is perfectoid. -/
  perfectoid : ∀ Y ∈ B, IsIntegralPerfectoid p.val (analyticPlusRing hX p.val Y)
  /-- Coverings are reached by almost exact ones. -/
  reached : ∀ Y ∈ B, ∀ R ∈ ProEtale.analyticTopology X hX Y,
    Reached (exactCovers c hX u B) Y R

/-- Paper: BMS, Lemma 5.6, p. 47, with Scholze, p-adic Hodge theory, Lemma 4.10. The
statement on integral functions modulo p which implies tilted acyclicity: the affinoid
perfectoid objects lie in a collection as in `PerfectoidCechData`. -/
@[expose] def PerfectoidCechObligation (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : Prop :=
  ∃ B : Set (AnalyticProEtale X hX),
    (∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y → Y ∈ B) ∧ PerfectoidCechData c hX u B

variable {c u}

/-- The completed ring of integral functions on an affinoid perfectoid object is perfectoid. -/
theorem admissible_perfectoid {hX : X.IsLocallyNoetherianAnalytic}
    {Y : AnalyticProEtale X hX}
    (hY : AdmissibleAffinoidPerfectoid hX p.val Y) :
    IsIntegralPerfectoid p.val (analyticPlusRing hX p.val Y) := by
  obtain ⟨-, R, ⟨e⟩, hR, -⟩ := hY
  exact IsIntegralPerfectoid.of_ringEquiv e.symm.commRingCatIsoToRingEquiv

/-- The zero ring is perfectoid. -/
theorem zero_perfectoid {A : Type} [CommRing A] (h : Subsingleton A) :
    IsIntegralPerfectoid p.val A where
  exists_adic_element := ⟨0, ⟨0, h.elim _ _⟩, inferInstance⟩
  frobenius_surjective := by
    have : Subsingleton (ModP A p.val) := Function.Surjective.subsingleton
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p.val : A)}))
    exact fun x => ⟨x, this.elim _ _⟩
  theta_kernel_principal := fun hp => (hp ⟨⟨0, 0, h.elim _ _, h.elim _ _⟩, h.elim _ _⟩).elim

/-- The obligation only concerns coverings, for collections made of all affinoid perfectoid
objects and of objects whose completed ring of integral functions is zero. -/
theorem obligation_of_reached {hX : X.IsLocallyNoetherianAnalytic}
    (B : Set (AnalyticProEtale X hX))
    (hB : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y → Y ∈ B)
    (hz : ∀ Y ∈ B, AdmissibleAffinoidPerfectoid hX p.val Y ∨
      Subsingleton (analyticPlusRing hX p.val Y))
    (h : ∀ Y ∈ B, ∀ R ∈ ProEtale.analyticTopology X hX Y,
      Reached (exactCovers c hX u B) Y R) : PerfectoidCechObligation c hX u :=
  ⟨B, hB, fun Y hY => (hz Y hY).elim admissible_perfectoid zero_perfectoid, h⟩

/-- The defining equation of `specialMap`, whose body is not exposed. It holds by `rfl`
in the module where `specialMap` is defined. -/
@[expose] def SpecialMapUnfolded (hX : X.IsLocallyNoetherianAnalytic)
    (Y : AnalyticProEtale X hX) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  ∀ (x : ModP ((completedColimit S (analyticPlus X) p.val).obj (op Y)) p.val),
    specialMap (p := p) S (analyticPlus X) (op Y)
        (completionMod p.val ((integralPresheaf S (analyticPlus X)).obj (op Y))) x =
      residueMap S (analyticPlus X) (op Y)
        (completionMod p.val ((integralPresheaf S (analyticPlus X)).obj (op Y))) x

end Obligation

section Consequences

variable {c u}

include c u in
/-- Integral functions modulo p embed in sections of the sheaf modulo p. -/
theorem analytic_toMod_injective {hX : X.IsLocallyNoetherianAnalytic}
    (Y : (AnalyticProEtale X hX)ᵒᵖ) :
    letI := AnalyticEtale.finiteLimits hX
    Function.Injective ((toMod (ProEtale.analyticData X hX) (analyticPlus X) p.val).app Y) := by
  let := AnalyticEtale.finiteLimits hX
  exact toMod_injective _ _ p.val (testable_prime c u hX) Y

/-- Sections of the sheaf modulo p have p-th powers in integral functions modulo p. -/
theorem PerfectoidCechData.powers {hX : X.IsLocallyNoetherianAnalytic}
    {B : Set (AnalyticProEtale X hX)}
    (H : PerfectoidCechData c hX u B) {Y : AnalyticProEtale X hX}
    (hY : Y ∈ B) :
    letI := AnalyticEtale.finiteLimits hX
    ∀ y : (modSheaf (ProEtale.analyticData X hX) (analyticPlus X) p.val).obj.obj (op Y),
      ∃ x, (toMod (ProEtale.analyticData X hX) (analyticPlus X) p.val).app (op Y) x =
        y ^ p.val := by
  let := AnalyticEtale.finiteLimits hX
  obtain ⟨m, hm, hu⟩ := integers_sqrt c
  exact power_lifts _ _ c (analyticScalars c (geometricScalars c u) hX) (testable_prime c u hX)
    hm hu (testable_sqrt c u hX hm) (analytic_regular c u)
    (almostLifts _ _ c _ (analytic_toMod_injective (c := c) (u := u))
      (P := exactCovers c hX u B) (fun _ _ _ hE => hE) H.reached hY)

/-- Paper: BMS, Lemma 5.5(ii), p. 46. Nonunits of the tilted integers kill the higher
cohomology of the tilted sheaf on all objects of the collection. -/
theorem PerfectoidCechData.higher {hX : X.IsLocallyNoetherianAnalytic}
    {B : Set (AnalyticProEtale X hX)}
    (H : PerfectoidCechData c hX u B) {Y : AnalyticProEtale X hX}
    (hY : Y ∈ B) (i : ℕ) (hi : 0 < i) (a : PreTilt 𝒪[Cyclo.C c] p.val) (ha : ¬ IsUnit a) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map
      (scalarAction (F := analyticTilted hX p.val)
        (analyticTiltScalars c (geometricScalars c u) hX) a) = 0 := by
  let := AnalyticEtale.finiteLimits hX
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  refine almost_cartan {a : PreTilt 𝒪[Cyclo.C c] p.val | ¬ IsUnit a}
    (fun a ha => let ⟨y, z, h, hy, hz⟩ := tilted_nonunit_factors p.val a ha
      ⟨y, hy, z, hz, h⟩) B (exactCovers c hX u B) H.reached i
    (additiveSheaf (analyticTilted hX p.val))
    (fun a => scalarAction (F := analyticTilted hX p.val)
      (analyticTiltScalars c (geometricScalars c u) hX) a) ?_ ?_ Y hY a ha
  · intro a b
    exact Sheaf.hom_ext (presheafAction_mul (analyticTiltScalars c (geometricScalars c u) hX) a b)
  · intro U _ E hE a ha
    exact @tilted_cechKills _ _ _ (ProEtale.analyticData X hX) (analyticPlus X) p hp c
      (analyticScalars c (geometricScalars c u) hX) (analytic_regular c u) U E.family E.products
      (analytic_toMod_injective (c := c) (u := u)) (fun n k => H.powers (E.mem n k))
      (fun n k => H.perfectoid _ (E.mem n k)) (fun x hx => (hE x hx).1) a ha

private theorem bijective_of_witt {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (h : Function.Bijective (WittVector.map (p := p.val) f)) : Function.Bijective f := by
  constructor
  · intro x y e
    refine WittVector.teichmuller_injective p.val (h.1 ?_)
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller, e]
  · intro y
    obtain ⟨w, hw⟩ := h.2 (WittVector.teichmuller p.val y)
    refine ⟨w.coeff 0, ?_⟩
    rw [← WittVector.map_coeff, hw, WittVector.teichmuller_coeff_zero]

/-- Paper: BMS, Lemma 5.5(i), p. 46. Sections of the tilted sheaf on objects of the
collection are the tilt of the completed ring of integral functions, through the canonical
evaluation map. The premise on `specialMap` is its definition. -/
theorem PerfectoidCechData.evaluation {hX : X.IsLocallyNoetherianAnalytic}
    {B : Set (AnalyticProEtale X hX)}
    (H : PerfectoidCechData c hX u B)
    {Y : AnalyticProEtale X hX} (hY : Y ∈ B) (hs : SpecialMapUnfolded (p := p) hX Y)
    [hN : Fact (¬ IsUnit (p.val : analyticPlusRing hX p.val Y))] :
    Function.Bijective (analyticTiltEvaluation hX p Y) := by
  let := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  let E := completionMod p.val ((integralPresheaf S (analyticPlus X)).obj (op Y))
  have hw := @wittEvaluation_bijective _ _ _ S p hp (analyticPlus X) (op Y)
    (analyticPlusRing hX p.val Y) _ hN E (by
      intro x y h
      exact E.injective (congrArg ULift.down (analytic_toMod_injective (c := c) (u := u) (op Y)
        ((hs x).symm.trans (h.trans (hs y))))))
    (by
      intro y
      obtain ⟨x, hx⟩ := H.powers hY y
      refine ⟨E.symm x.down, (hs _).trans ?_⟩
      refine Eq.trans ?_ (transition_pow S (analyticPlus X) c
        (analyticScalars c (geometricScalars c u) hX) (op Y) y).symm
      refine Eq.trans ?_ hx
      exact congrArg (fun t => (toMod S (analyticPlus X) p.val).app (op Y) (ULift.up t))
        (E.apply_symm_apply x.down))
  rw [@wittEvaluation_eq _ _ _ S p hp (analyticPlus X) (op Y)
    (analyticPlusRing hX p.val Y) _ hN E] at hw
  exact bijective_of_witt _ hw

/-- Paper: BMS, Lemma 5.5, p. 46. Tilted acyclicity on affinoid perfectoid objects follows
from almost exactness modulo p of coverings by affinoid perfectoid objects. -/
theorem admissible_of_obligation {hX : X.IsLocallyNoetherianAnalytic}
    (h : PerfectoidCechObligation c hX u)
    (hs : ∀ Y, SpecialMapUnfolded (p := p) hX Y) : AdmissibleTiltedAcyclicity c hX u := by
  obtain ⟨B, hB, H⟩ := h
  exact ⟨fun Y hY hN => H.evaluation (hB Y hY) (hs Y) (hN := ⟨hN⟩),
    fun Y hY i hi a ha => H.higher (hB Y hY) i hi a ha⟩

/-- Paper: BMS, Lemma 5.5(ii), p. 46. The clause on higher cohomology does not use the
definition of the evaluation map. -/
theorem higher_of_obligation {hX : X.IsLocallyNoetherianAnalytic}
    (h : PerfectoidCechObligation c hX u) (Y : AnalyticProEtale X hX)
    (hY : AdmissibleAffinoidPerfectoid hX p.val Y) (i : ℕ) (hi : 0 < i)
    (a : PreTilt 𝒪[Cyclo.C c] p.val) (ha : ¬ IsUnit a) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map
      (scalarAction (F := analyticTilted hX p.val)
        (analyticTiltScalars c (geometricScalars c u) hX) a) = 0 := by
  obtain ⟨B, hB, H⟩ := h
  exact H.higher (hB Y hY) i hi a ha

end Consequences

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
