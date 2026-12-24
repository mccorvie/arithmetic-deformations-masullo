module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Powers
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period

/-!
# Tilted acyclicity on the analytic pro-étale site

Paper: Complete I.3.5.3.1, p. 102, via BMS Lemma 5.5. Only the tilted
comparison and its positive-degree annihilation enter the hypothesis.
All evaluations use the completed colimit before sheafification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Zero

variable {D : Type 1} [Category.{0} D] [HasFiniteLimits D] (S : Data D)
  (Γ : Dᵒᵖ ⥤ CommRingCat.{0}) (l : ℕ) [Fact l.Prime] (Y : (objects S).FullSubcategoryᵒᵖ)

private theorem zero_target {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (h : Subsingleton A) : Subsingleton B :=
  subsingleton_of_zero_eq_one ((map_zero f).symm.trans
    ((congrArg f (h.elim 0 1)).trans (map_one f)))

/-- If the completion is zero, so is the tilted sheaf on this object.
The argument only uses the reduction map to the sheaf and the limit projections. -/
theorem tiltedSheaf_subsingleton (h : Subsingleton ((completedColimit S Γ l).obj Y)) :
    Subsingleton ((tiltedSheaf S Γ l).obj.obj Y) := by
  let I := integralPresheaf S Γ
  let P := (I ⋙ reduction l) ⋙ liftRing
  let m := ((toSheafify (ProEtaleSite S) P).app Y).hom.comp
    (ULift.ringEquiv.symm.toRingHom.comp (completionMod l (I.obj Y)).toRingHom)
  have hz := zero_target (m.comp (Ideal.Quotient.mk _)) h
  refine ⟨fun x y => ?_⟩
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj Y)
    (limit.isLimit (tiltTower S Γ l)))
  rintro ⟨n⟩
  exact hz.elim _ _

end Zero

section Analytic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

local notation "q" => (p : ℕ)
local notation "T" => PreTilt 𝒪[Cyclo.C c] q

/-- The completed integral colimit at an analytic pro-étale object. -/
@[expose] def analyticPlusRing (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ)
    (Y : AnalyticProEtale X hX) : CommRingCat.{0} :=
  letI := AnalyticEtale.finiteLimits hX
  (completedColimit (ProEtale.analyticData X hX) (analyticPlus X) l).obj (op Y)

/-- The canonical map of BMS Lemma 5.5 on the tilted coefficients. -/
@[expose] def analyticTiltEvaluation (hX : X.IsLocallyNoetherianAnalytic) (p : Nat.Primes)
    [Fact p.val.Prime] (Y : AnalyticProEtale X hX)
    [Fact (¬IsUnit (p.val : analyticPlusRing hX p.val Y))] :
    PreTilt (analyticPlusRing hX p.val Y) p.val →+* (analyticTilted hX p.val).obj.obj (op Y) :=
  letI := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  tiltEvaluation (p := p) S (analyticPlus X) (op Y)
    (completionMod p.val ((integralPresheaf S (analyticPlus X)).obj (op Y)))

/-- Scalar map on the tilted sheaf, with the same integral base map used
for the period complex. -/
@[expose] def analyticTiltScalars (hX : X.IsLocallyNoetherianAnalytic) :
    (Functor.const (AnalyticProEtale X hX)ᵒᵖ).obj (CommRingCat.of (ULift.{1} T)) ⟶
      (analyticTilted hX q).obj :=
  letI := AnalyticEtale.finiteLimits hX
  tiltBase (ProEtale.analyticData X hX) (analyticPlus X) c (analyticScalars c b hX)

/-- Paper: BMS Lemma 5.5, p. 46. The two assertions about the tilted
structure sheaf. Membership in the maximal ideal of the tilted integers is
written as noninvertibility. On the zero ring the first assertion follows
from `tiltedSheaf_subsingleton`, without forming Mathlib's `PreTilt` there. -/
structure TiltedAcyclicity (hX : X.IsLocallyNoetherianAnalytic) : Prop where
  evaluation (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y)
      (h : ¬IsUnit (q : analyticPlusRing hX q Y)) :
    letI : Fact (¬IsUnit (q : analyticPlusRing hX q Y)) := ⟨h⟩
    Function.Bijective (analyticTiltEvaluation hX p Y)
  higher (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y)
      (i : ℕ) (hi : 0 < i) (a : T) (ha : ¬ IsUnit a) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map
      (scalarAction (F := analyticTilted hX q) (analyticTiltScalars c b hX) a) = 0

variable {c b}

/-- Paper: BMS Lemma 5.5, p. 46. The Teichmüller lifts of the maximal
ideal kill positive-degree cohomology at every finite Witt length. -/
theorem TiltedAcyclicity.finite_higher {hX : X.IsLocallyNoetherianAnalytic}
    (H : TiltedAcyclicity c b hX)
    (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y) (n i : ℕ) (hi : 0 < i)
    (a : T) (ha : ¬ IsUnit a) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map
      (finiteTeichAction (F := analyticTilted hX q) (analyticTiltScalars c b hX) q n a) = 0 :=
  finiteWitt_annihilation (F := analyticTilted hX q) (analyticTiltScalars c b hX) q Y i
    (H.higher Y hY i hi) n a ha

/-- The nonzero case supplies its own nonunit proof by completeness. -/
theorem completed_nonunit {hX : X.IsLocallyNoetherianAnalytic} (l : ℕ)
    (Y : AnalyticProEtale X hX) [Nontrivial (analyticPlusRing hX l Y)] :
    Fact (¬IsUnit (l : analyticPlusRing hX l Y)) := by
  let := AnalyticEtale.finiteLimits hX
  have : IsAdicComplete (Ideal.span {(l : analyticPlusRing hX l Y)}) (analyticPlusRing hX l Y) :=
    KummerTorus.complete l
      ((integralPresheaf (ProEtale.analyticData X hX) (analyticPlus X)).obj (op Y))
  exact ⟨IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)⟩

/-- The zeroth cohomology of each finite Witt sheaf vanishes when the
completed plus ring is zero. -/
theorem finiteWitt_zero_of_subsingleton {hX : X.IsLocallyNoetherianAnalytic}
    (Y : AnalyticProEtale X hX) (h : Subsingleton (analyticPlusRing hX q Y)) (n : ℕ) :
    Subsingleton ((objectCohomology (ProEtale.analyticTopology X hX) Y 0).obj
      (additiveSheaf (finiteWitt q n (analyticTilted hX q)))) := by
  let := AnalyticEtale.finiteLimits hX
  have hz : Subsingleton ((analyticTilted hX q).obj.obj (op Y)) :=
    tiltedSheaf_subsingleton (ProEtale.analyticData X hX) (analyticPlus X) q (op Y) h
  let f := ((objectCohomologyZero (ProEtale.analyticTopology X hX) Y).app
    (additiveSheaf (finiteWitt q n (analyticTilted hX q)))).addCommGroupIsoToAddEquiv
  refine ⟨fun x y => f.injective ?_⟩
  exact TruncatedWittVector.ext (p := q) (n := n) (R := (analyticTilted hX q).obj.obj (op Y))
    fun _ => hz.elim _ _

/-- Canonical comparison of the completed tilt with analytic tilted sections. -/
def TiltedAcyclicity.tiltEquiv {hX : X.IsLocallyNoetherianAnalytic}
    (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [hB : Fact (¬ IsUnit (q : analyticPlusRing hX q Y))]
    (hY : AffinoidPerfectoid hX q Y) :
    PreTilt (analyticPlusRing hX q Y) q ≃+* (analyticTilted hX q).obj.obj (op Y) :=
  RingEquiv.ofBijective (analyticTiltEvaluation hX p Y) (H.evaluation Y hY hB.out)

/-- The underlying map is the tilted evaluation, also after importing this module. -/
theorem TiltedAcyclicity.tiltEquiv_hom {hX : X.IsLocallyNoetherianAnalytic}
    (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y) :
    (H.tiltEquiv Y hY).toRingHom = analyticTiltEvaluation hX p Y := by rfl

/-- The ordinary Witt comparison on sections is bijective by functoriality
alone. No assertion concerning image or kernel before taking the tilt enters. -/
theorem TiltedAcyclicity.witt_bijective {hX : X.IsLocallyNoetherianAnalytic}
    (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [hB : Fact (¬ IsUnit (q : analyticPlusRing hX q Y))]
    (hY : AffinoidPerfectoid hX q Y) :
    Function.Bijective (WittVector.map (p := q) (analyticTiltEvaluation hX p Y) :
      WittVector q (PreTilt (analyticPlusRing hX q Y) q) →+* (analyticWitt hX q).obj.obj (op Y)) :=
  ⟨WittVector.map_injective _ (H.evaluation Y hY hB.out).1,
   WittVector.map_surjective _ (H.evaluation Y hY hB.out).2⟩

/-- Paper: BMS Lemma 5.5, p. 46. Exact degree-zero comparison at length n. -/
def TiltedAcyclicity.finiteH0 {hX : X.IsLocallyNoetherianAnalytic}
    (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [hB : Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y)
    (n : ℕ) : ((objectCohomology (ProEtale.analyticTopology X hX) Y 0).obj
      (additiveSheaf (finiteWitt q n (analyticTilted hX q)))) ≃+
      TruncatedWittVector q n (PreTilt (analyticPlusRing hX q Y) q) :=
  ((objectCohomologyZero (ProEtale.analyticTopology X hX) Y).app
    (additiveSheaf (finiteWitt q n (analyticTilted hX q)))).addCommGroupIsoToAddEquiv.trans
    (TruncatedWittVector.mapEquiv (p := q) n (H.tiltEquiv Y hY).symm).toAddEquiv

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega
