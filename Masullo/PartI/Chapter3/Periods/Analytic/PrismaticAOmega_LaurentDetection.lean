module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentDetection_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalResidue
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTraceCompletedSquare

/-!
# Detecting prime powers on ordinary Laurent stages

Paper: Complete I.3.5.3.1, pp. 102–103, and Sch1 Lemma 4.5(i), pp. 32–33.
Use the actual completion of the integral colimit. A map out of the mixed
chart agreeing on ordinary sections lets the perfectoid extension test
divisibility. The quotient then exists at a later ordinary stage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentDetection

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber SharpResidue KummerTorus

section Analytic

open AnalyticSite Analytification
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Every chart by affinoids has
a detecting perfectoid extension of its completed integral colimit. The
root of p comes from the given map to the ground field. -/
theorem chart_detector {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {X : AdicSpace.{0}} (u : X ⟶ (Analytification.ground c.C).space)
    (hX : X.IsLocallyNoetherianAnalytic) (V : AnalyticProEtale X hX)
    (hv : V ∈ charts (ProEtale.analyticData X hX) (affinoids X)) :
    Nonempty (Detector p.val (analyticPlusRing hX p.val V)) := by
  let := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  let A := (integralPresheaf S (analyticPlus X)).obj (op V)
  let b := analyticScalars c (geometricScalars c u) hX
  let k := completedScalars S (analyticPlus X) c b (op V)
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p.val : 𝒪[c.C]) hp.out.pos
  have hr := (TowerTrace.chart_integral_closed c u hX V hv).1
  have hc := TowerTrace.chart_completed_closed c u hX V hv
  have : IsAdicComplete (Ideal.span {(p.val : analyticPlusRing hX p.val V)})
      (analyticPlusRing hX p.val V) := KummerTorus.complete p.val A
  refine exists_detector (EtaleKummerTower.completion_regular hr) (k π) ?_
  exact (map_pow k π p.val).symm.trans ((congrArg k hπ).trans (map_natCast k p.val))

end Analytic

namespace Detector

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {V : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {p : ℕ} [Fact p.Prime]

local notation "R" => CommRingCat.carrier (Functor.obj (integralPresheaf S Γ) (op V))
local notation "ι" => algebraMap R PComp(p, R)

variable (E : Detector p ((completedColimit S Γ p).obj (op V))) (J : Stages V.obj I)
  (D : MixedPair p) (e₀ : (integralPresheaf S Γ).obj (op V) →+* D.pair.plus)

/-- Paper: Sch1 Lemma 4.5(i), p. 33. Divisibility of the image in the
mixed chart descends through the detector and completion. The colimit
relation giving the quotient holds at a later ordinary stage. -/
theorem detectsPowers (v : D.pair.plus →+* E.carrier)
    (agree : ∀ i x, v (e₀ (stageMap S Γ (leg S J i) x)) =
      E.map (ι (stageMap S Γ (leg S J i) x))) :
    DetectsPowers S Γ J p D.pair.plus e₀ := by
  intro i x n hx
  have h := map_dvd v hx
  rw [map_pow, map_natCast, agree i x] at h
  have hd := (KummerTorus.dvd_iff p n (stageMap S Γ (leg S J i) x)).mp (E.reflects n _ h)
  obtain ⟨j, r, hr⟩ := stage_divides S Γ J ((p : Γ.obj (op (J.F.obj i))) ^ n) x
    (by rw [map_pow, map_natCast]; exact hd)
  rw [map_pow, map_natCast] at hr
  exact ⟨j, r, hr⟩

/-- The same test for a morphism of mixed pairs. Its compatibility is
checked in the ambient generic ring, on ordinary representatives only. -/
theorem detectsPowers_of_hom (v : Huber.Pair.Hom D.pair E.mixed.pair)
    (agree : ∀ i x, v.toRingHom (e₀ (stageMap S Γ (leg S J i) x)) =
      (E.toPlus (ι (stageMap S Γ (leg S J i) x)) : E.mixed.carrier)) :
    DetectsPowers S Γ J p D.pair.plus e₀ := by
  let w := v.toRingHom.restrict _ _ v.map_mem_plus
  refine E.detectsPowers J D e₀ (E.plusEquiv.symm.toRingHom.comp w) ?_
  intro i x
  apply E.plusEquiv.injective
  change E.plusEquiv (E.plusEquiv.symm (w _)) = _
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (agree i x)

end Detector

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentDetection
