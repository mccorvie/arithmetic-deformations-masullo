module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentStages
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentDetection
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceCompletedSquare
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# The mixed chart of a perfectoid integral colimit

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Definition 4.3 and
Lemma 4.5. In one direction the detector can be the completed ring
itself. In the other direction divisibility reflection and approximation
identify the completion with the given mixed plus ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue KummerTorus AnalyticSite TowerGeometry
open LaurentDetection
open scoped NormedField Valued Topology nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime]
  {I : Type} [SmallCategory I] [IsCofiltered I]

section

private theorem plusClosure {A : Type} [CommRing A] (D : MixedPair.{0} p.val)
    (v : PComp(p.val, A) ≃+* D.pair.plus) :
    ((D.pair.plus.subtype.comp (v.toRingHom.comp (algebraMap A PComp(p.val, A)))).range.topologicalClosure
      : Set D.carrier) ∈ 𝓝 0 := by
  have h := D.pair.isRingOfIntegralElements
  refine Filter.mem_of_superset (h.isOpen.mem_nhds D.pair.plus.zero_mem) ?_
  intro z hz
  apply mem_closure_iff.mpr
  intro O ho hzO
  have h0 : (fun t ↦ z - t) ⁻¹' O ∈ 𝓝 (0 : D.carrier) :=
    (ho.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hzO)
  obtain ⟨n, hn⟩ := h.isBounded.exists_pow_mul_subset D.nil.out h0
  obtain ⟨y, w, hw⟩ := KummerTorus.approx p.val n (v.symm ⟨z, hz⟩)
  have he := congrArg (D.pair.plus.subtype.comp v.toRingHom) hw
  rw [map_sub, map_mul, map_pow, map_natCast, RingHom.comp_apply,
    show v.toRingHom (v.symm ⟨z, hz⟩) = _ from v.apply_symm_apply _] at he
  refine ⟨_, ?_, y, rfl⟩
  have hg := hn ⟨_, rfl, _, (v w).property, rfl⟩
  change z - (p.val : D.carrier) ^ n * (D.pair.plus.subtype.comp v.toRingHom) w ∈ O at hg
  rw [← he] at hg
  change z - (z - _) ∈ O at hg
  rw [sub_sub_cancel] at hg
  exact hg

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {V : (objects S).FullSubcategory}

local notation "A" => CommRingCat.carrier (Functor.obj (integralPresheaf S Γ) (op V))

private theorem ofCompletion (J : Stages V.obj I) (hr : (p.val : A) ∈ (A)⁰)
    [IsIntegralPerfectoid p.val PComp(p.val, A)]
    [IsIntegrallyClosedIn PComp(p.val, A) (GenericRing p.val PComp(p.val, A))]
    (r : PComp(p.val, A)) (h : r ^ p.val = p.val) :
    Nonempty (StageChart S Γ p.val J) := by
  have := KummerTorus.complete p.val A
  let E : Detector p.val PComp(p.val, A) :=
    { carrier := PComp(p.val, A)
      regular := EtaleKummerTower.completion_regular hr
      root := r
      root_pow := h
      map := RingHom.id _
      reflects := fun _ _ ↦ id }
  let f := E.plusEquiv.toRingHom.comp (algebraMap A PComp(p.val, A))
  refine ⟨⟨E.mixed, f, plusClosure E.mixed E.plusEquiv, ?_⟩⟩
  exact E.detectsPowers_of_hom J E.mixed f (Pair.Hom.id _) (fun _ _ ↦ by rw [Pair.Hom.toRingHom_id]; rfl)

/-- The mixed plus ring is the p-adic completion through the actual
comparison on integral sections. -/
theorem StageChart.completionEquiv {J : Stages V.obj I} (O : StageChart S Γ p.val J) :
    ∃ e : PComp(p.val, A) ≃+* O.mixed.pair.plus,
      ∀ x, e (algebraMap A _ x) = O.toPlus x := by
  have := O.mixed.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val O.mixed.nil.out
  apply completionComparison p.val O.toPlus (detectsColimit S Γ J _ _ _ O.detects)
  intro y
  obtain ⟨x, hx⟩ := modClass_surjective S Γ p.val (op V) (O.reduce y)
  exact ⟨x, (O.reduce_eq y _).mp (hx.symm.trans (O.reduce_apply _).symm)⟩

/-- The completed integral presheaf of any stage chart is integral perfectoid. -/
theorem StageChart.perfectoid {J : Stages V.obj I} (O : StageChart S Γ p.val J) :
    IsIntegralPerfectoid p.val ((completedColimit S Γ p.val).obj (op V)) := by
  obtain ⟨e, _⟩ := O.completionEquiv
  exact IsIntegralPerfectoid.of_ringEquiv e.symm

end

section

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Definition 4.3.
The mixed chart may be taken on any presentation of the same pro-object. -/
theorem exists_stageChart (c : Cyclo p) {X : AdicSpace.{0}}
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {V : AnalyticProEtale X hX} (hv : V ∈ perfectoidCharts hX p.val)
    (J : Stages V.obj I) :
    letI := AnalyticEtale.finiteLimits hX
    Nonempty (StageChart (ProEtale.analyticData X hX) (analyticPlus X) p.val J) := by
  let := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  let R := (integralPresheaf S (analyticPlus X)).obj (op V)
  let b := analyticScalars c (geometricScalars c u) hX
  let k := completedScalars S (analyticPlus X) c b (op V)
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p.val : 𝒪[c.C]) hp.out.pos
  have hr := (TowerTrace.chart_integral_closed c u hX V hv.1).1
  have hc : IsIntegrallyClosedIn PComp(p.val, R) (GenericRing p.val PComp(p.val, R)) :=
    TowerTrace.chart_completed_closed c u hX V hv.1
  have hpR : IsIntegralPerfectoid p.val PComp(p.val, R) := hv.2
  refine ofCompletion J hr (k π) ?_
  exact (map_pow k π p.val).symm.trans ((congrArg k hπ).trans (map_natCast k p.val))

end

section

variable {q : ℕ} (B D : MixedPair.{0} q)

/-- Inverting the specified prime recovers the generic fibre. -/
theorem mixedAway : IsLocalization.Away (q : B.pair.plus) B.carrier :=
  B.pair.plus.isLocalizationAway_of_isOpen B.pair.isRingOfIntegralElements.isOpen _
    (by rw [SubringClass.coe_natCast]; exact B.nil.out)
    (by rw [SubringClass.coe_natCast]; exact B.unit)

private theorem mixedContinuous (f : B.carrier →+* D.carrier)
    (hf : ∀ x ∈ B.pair.plus, f x ∈ D.pair.plus) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨n, hn⟩ := D.pair.isRingOfIntegralElements.isBounded.exists_pow_mul_subset D.nil.out hU
  let v := (B.unit.pow n).unit
  let g : B.carrier → B.carrier := fun t ↦ ↑v⁻¹ * t
  have hg : Continuous g := continuous_const.mul continuous_id
  refine Filter.mem_of_superset
    ((B.pair.isRingOfIntegralElements.isOpen.preimage hg).mem_nhds
      (show (0 : B.carrier) ∈ g ⁻¹' (B.pair.plus : Set B.carrier) by
        change ↑v⁻¹ * (0 : B.carrier) ∈ B.pair.plus
        rw [mul_zero]
        exact B.pair.plus.zero_mem)) ?_
  intro x hx
  change f x ∈ U
  have he : (q : B.carrier) ^ n * g x = x := v.mul_inv_cancel_left _
  rw [← he, map_mul, map_pow, map_natCast]
  exact hn ⟨_, rfl, _, hf _ hx, rfl⟩

private theorem mixedLift (f : B.pair.plus →+* D.pair.plus) :
    ∃ v : Pair.Hom B.pair D.pair, ∀ x : B.pair.plus, v.toRingHom x = f x := by
  have := mixedAway B
  have hu : IsUnit ((D.pair.plus.subtype.comp f) (q : B.pair.plus)) := by
    rw [map_natCast]
    exact D.unit
  let g := IsLocalization.Away.lift (S := B.carrier) _ hu
  have h (x : B.pair.plus) : g x = f x := IsLocalization.Away.lift_eq _ hu _
  have hg (x) (hx : x ∈ B.pair.plus) : g x ∈ D.pair.plus :=
    (show g x = f ⟨x, hx⟩ from h ⟨x, hx⟩).symm ▸ (f ⟨x, hx⟩).property
  exact ⟨⟨g, mixedContinuous B D g hg, fun _ hx ↦ hg _ hx⟩, h⟩

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {V : (objects S).FullSubcategory}

/-- Maps on integral sections extend across completion and inversion of p. -/
theorem StageChart.extendMixed {J : Stages V.obj I} (O : StageChart S Γ p.val J)
    (T : MixedPair.{0} p.val) (f : (integralPresheaf S Γ).obj (op V) →+* T.pair.plus) :
    ∃ v : Pair.Hom O.mixed.pair T.pair, ∀ x, v.toRingHom (O.toPlus x) = f x := by
  have := T.pair.isRingOfIntegralElements.isAdicComplete_span_natCast p.val T.nil.out
  obtain ⟨e, he⟩ := O.completionEquiv
  obtain ⟨v, hv⟩ := mixedLift O.mixed T ((EtaleKummerTower.extendTo p.val f).comp e.symm.toRingHom)
  refine ⟨v, fun x ↦ ?_⟩
  rw [← he, hv]
  exact congrArg Subtype.val ((congrArg (EtaleKummerTower.extendTo p.val f)
    (e.symm_apply_apply _)).trans (EtaleKummerTower.extendTo_apply _ _ _))

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
