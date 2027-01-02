module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceCompletion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceGeneric
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceDual
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceLattice
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed

/-!
# The completed square of a single tower transition

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10, pp. 36–37
and SchPS Theorem 7.9(iii), p. 42. The finite trace dual system controls
completion of the integral extension and base change on its generic fibre.
No perfectoidness assumption on the upper object enters this comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry
open TauCeti AnalyticSite Analytification KummerTorus
open scoped NormedField Valued nonZeroDivisors

section Rings

variable (p : ℕ) {A S : Type} [CommRing A] [CommRing S]

local notation "R" => GenericRing p A
local notation "B" => GenericRing p S

/-- The geometric and trace conclusions for the specified restriction and
additive trace. Both generic algebra structures are induced by restriction. -/
structure CompletedSquare (f : A →+* S) (t : S →+ A) : Prop where
  base_regular : (p : A) ∈ A⁰
  source_regular : (p : S) ∈ S⁰
  integral : f.IsIntegral
  base_closed : IsIntegrallyClosedIn A R
  source_closed : IsIntegrallyClosedIn S B
  closure : letI := ((algebraMap S B).comp f).toAlgebra
            IsIntegralClosure S A B
  finite : letI := (localMap p R B f).toAlgebra
           Module.Finite R B
  etale : letI := (localMap p R B f).toAlgebra
          Algebra.Etale R B
  faithfullyFlat : letI := (localMap p R B f).toAlgebra
                   Module.FaithfullyFlat R B
  faithful : letI := (localMap p R B f).toAlgebra
             FaithfulSMul R B
  trace_eq : letI := (localMap p R B f).toAlgebra
             letI := finite
             letI := etale
             ∀ w : S, algebraMap A R (t w) = finiteTrace R B (algebraMap S B w)

variable (f : A →+* S) (t : S →+ A)

private theorem map_eq :
    (genericMap p f : R →+* B) = localMap p R B f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : A))
  exact RingHom.ext fun x => (genericMap_apply p f x).trans (localMap_apply p R B f x).symm

private theorem closed_of_closure
    (h : letI := ((algebraMap S B).comp f).toAlgebra
         IsIntegralClosure S A B) :
    IsIntegrallyClosedIn S B ∧ f.IsIntegral := by
  let := f.toAlgebra
  let := ((algebraMap S B).comp f).toAlgebra
  have : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegralClosure S A B := h
  exact ⟨IsIntegrallyClosedIn.of_isIntegralClosure A,
    (IsIntegralClosure.isIntegral_algebra A B).isIntegral⟩

private theorem closure_of_closed (hi : f.IsIntegral) (hc : IsIntegrallyClosedIn S B) :
    letI := ((algebraMap S B).comp f).toAlgebra
    IsIntegralClosure S A B := by
  let := f.toAlgebra
  let := ((algebraMap S B).comp f).toAlgebra
  have : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A S := ⟨hi⟩
  exact IsIntegralClosure.of_isIntegrallyClosedIn

local notation "Â" => PComp(p, A)
local notation "Ŝ" => PComp(p, S)

private theorem completedMap_eq :
    Lattice.completedMap p f = (extend p f.toIntAlgHom).toRingHom := by
  have := KummerTorus.complete p S
  exact EtaleKummerTower.completion_ext p fun x =>
    (Lattice.completedMap_of p f x).trans (extend_of p f.toIntAlgHom x).symm

private theorem completedAdd_eq (g : Ŝ →+ Â)
    (hg : ∀ x : S, g (algebraMap S Ŝ x) = algebraMap A Â (t x)) :
    extendAdd p t = g := by
  apply AddMonoidHom.ext
  intro x
  rw [← sub_eq_zero]
  refine (KummerTorus.complete p A).toIsHausdorff.haus _ fun k => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨s, y, hy⟩ := approx p k x
  have he := congrArg (extendAdd p t - g) hy
  rw [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hg, extendAdd_of,
    sub_self, sub_zero, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
    Nat.cast_pow] at he
  exact ⟨_, he⟩

local notation "T" => GenericRing p Â
local notation "D" => GenericRing p Ŝ

private theorem complete_of_generic [Fact p.Prime]
    (ha : (p : A) ∈ A⁰) (hs : (p : S) ∈ S⁰)
    (ca : IsIntegrallyClosedIn A R)
    (cl : letI := ((algebraMap S B).comp f).toAlgebra
          IsIntegralClosure S A B)
    (ht : ∀ a b, t (f a * b) = a * t b)
    (gen : letI : Algebra R B := (genericMap p f : R →+* B).toAlgebra
           ∃ (_ : Module.Finite R B) (_ : Algebra.Etale R B),
             FaithfulSMul R B ∧ ∀ z : S, algebraMap A R (t z) = finiteTrace R B (algebraMap S B z)) :
    CompletedSquare p (Lattice.completedMap p f) (extendAdd p t) := by
  rw [map_eq] at gen
  let := (localMap p R B f).toAlgebra
  let := (localMap p T D (Lattice.completedMap p f)).toAlgebra
  obtain ⟨fin, et, faithful, htr⟩ := gen
  obtain ⟨cs, hi⟩ := closed_of_closure p f cl
  have dual := @trace_dual_lattice p _ _ _ _ _ ha hs f t ht fin et htr
  have int := Lattice.completed_integral p f t hi dual
  have closed := LocalizedTower.closed_completion p hs
  obtain ⟨finD, etD, faithfulD⟩ := Lattice.completed_finite_etale p f t ha hs ht dual fin et
  have faithfulTD := faithfulD faithful
  have flat : Module.FaithfullyFlat T D :=
    Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective T D)
  refine ⟨Lattice.completed_regular p ha, Lattice.completed_regular p hs, int,
    LocalizedTower.closed_completion p ha, closed, closure_of_closed p _ int closed,
    finD, etD, flat, faithfulTD, fun w => ?_⟩
  rw [← Lattice.traceLinear_completed p f t ha hs ht,
    @Lattice.traceLinear_eq_finiteTrace p _ _ _ _ f t ha hs ht dual fin et finD etD htr]

end Rings

section Analytic

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}
  (u : X ⟶ (Analytification.ground c.C).space)

local notation "DataX" h:max => ProEtale.analyticData X h
local notation "Plus" h:max => integralPresheaf (DataX h) (analyticPlus X)
local notation "Ints" h:max W:max => CommRingCat.carrier (CategoryTheory.Functor.obj (Plus h) (op W))

include c u in
/-- The integral colimit of any chart is p-regular and integrally closed
after inverting p. Use the identity transition at one stage of the chart. -/
theorem chart_integral_closed (hX : X.IsLocallyNoetherianAnalytic) (U : AnalyticProEtale X hX)
    (hu : U ∈ charts (DataX hX) (affinoids X)) :
    letI := AnalyticEtale.finiteLimits hX
    (p.val : Ints hX U) ∈ (Ints hX U)⁰ ∧
      IsIntegrallyClosedIn (Ints hX U) (GenericRing p.val (Ints hX U)) := by
  let := AnalyticEtale.finiteLimits hX
  have ⟨I, _, _, F, _, _⟩ := hu
  let i : I := Classical.choice IsCofiltered.nonempty
  let b := leg (DataX hX) (U := U) F i
  have sq : Square (DataX hX) (affinoids X) (𝟙 (F.F.obj i)) b (𝟙 U) b := by
    refine ⟨(DataX hX).transition.id_mem _, hu, ?_⟩
    erw [(constPro _).map_id]
    exact IsPullback.of_id_snd
  obtain ⟨_, _, _, _, ha, _, cl, _⟩ := genericFibre c u sq
  exact ⟨ha, (closed_of_closure p.val ((Plus hX).map (𝟙 U).op).hom cl).1⟩

include c u in
/-- Closedness of the completed plus ring of a chart in its generic fibre. -/
theorem chart_completed_closed (hX : X.IsLocallyNoetherianAnalytic) (U : AnalyticProEtale X hX)
    (hu : U ∈ charts (DataX hX) (affinoids X)) :
    IsIntegrallyClosedIn (analyticPlusRing hX p.val U)
      (GenericRing p.val (analyticPlusRing hX p.val U)) := by
  let := AnalyticEtale.finiteLimits hX
  obtain ⟨ha, ca⟩ := chart_integral_closed c u hX U hu
  exact @LocalizedTower.closed_completion p.val _ _ _ ha ca

include c u in
/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10.
The completed restriction is integral, its generic fibre is faithfully
flat finite étale, and its finite trace agrees with the completed transfer
on every element of the upper plus ring. -/
theorem completedSquare (hX : X.IsLocallyNoetherianAnalytic) (U : AnalyticProEtale X hX)
    (hu : U ∈ perfectoidCharts hX p.val) {V : AnalyticProEtale X hX} {Y Z : AnalyticEtale X}
    {d : Y ⟶ Z} {a : V ⟶ (ν (DataX hX)).obj Y} {q : V ⟶ U} {b : U ⟶ (ν (DataX hX)).obj Z}
    (s : Square (DataX hX) (affinoids X) d a q b) :
    letI := AnalyticEtale.finiteLimits hX
    CompletedSquare p.val ((completedColimit (DataX hX) (analyticPlus X) p.val).map q.op).hom
      (completedTrace p.val (analyticGeometry X hX) (ordinary hX) s) := by
  let := AnalyticEtale.finiteLimits hX
  let f : Ints hX U →+* Ints hX V := ((Plus hX).map q.op).hom
  let t : Ints hX V →+ Ints hX U := trace (analyticGeometry X hX) (ordinary hX) s
  obtain ⟨fin, et, _, faithful, ha, hs, cl, _⟩ := genericFibre c u s
  have ht (x : Ints hX U) (y : Ints hX V) : t (f x * y) = x * t y := by
    rw [mul_comm _ y, mul_comm x]
    exact projection (analyticGeometry X hX) (ordinary hX) s y x
  have sq := complete_of_generic p.val f t ha hs (chart_integral_closed c u hX U hu.1).2
    cl ht ⟨fin, et, faithful, trace_generic c u s⟩
  erw [completedMap_eq, completedAdd_eq p.val t _ (completedTrace_of p.val
    (analyticGeometry X hX) (ordinary hX) s)] at sq
  exact sq

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10 and
SchPS Theorem 7.9(iii). Only existence of an integral preimage of each
nonunit constant under the finite trace remains to prove step exactness. -/
theorem stepExact_of_traceWeight (hX : X.IsLocallyNoetherianAnalytic)
    (weight : letI := AnalyticEtale.finiteLimits hX
              let S := DataX hX
              let k := analyticScalars c (geometricScalars c u) hX
              ∀ (U : AnalyticProEtale X hX) (hu : U ∈ perfectoidCharts hX p.val),
                ∀ {V : AnalyticProEtale X hX} {Y Z : AnalyticEtale X}
                {d : Y ⟶ Z} {a : V ⟶ (ν S).obj Y} {q : V ⟶ U} {b : U ⟶ (ν S).obj Z}
                (s : Square S (affinoids X) d a q b),
                let A := analyticPlusRing hX p.val U
                let C := analyticPlusRing hX p.val V
                let R := GenericRing p.val A
                let B := GenericRing p.val C
                let f : A →+* C := ((completedColimit S (analyticPlus X) p.val).map q.op).hom
                letI := (localMap p.val R B f).toAlgebra
                let sq := completedSquare c u hX U hu s
                letI : Module.Finite R B := sq.finite
                letI : Algebra.Etale R B := sq.etale
                ∀ x : 𝒪[c.C], ¬ IsUnit x → ∃ y : B, (∃ w : C, algebraMap C B w = y) ∧
                  finiteTrace R B y =
                    ((algebraMap A R).comp (completedScalars S (analyticPlus X) c k (op U))) x) :
    StepExact c hX u := by
  let := AnalyticEtale.finiteLimits hX
  apply stepExact_of_finiteTrace c hX u
  intro S k U hu V Y Z d a q b s
  have sq := completedSquare c u hX U hu s
  exact ⟨sq.finite, sq.etale, sq.trace_eq, weight U hu s⟩

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
