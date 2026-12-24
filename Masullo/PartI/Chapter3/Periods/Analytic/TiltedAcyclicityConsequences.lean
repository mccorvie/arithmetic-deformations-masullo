module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Resolution
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Imports

/-!
# Consequences of tilted acyclicity

Paper: Complete I.3.5.3.1, p. 102, via BMS Lemma 5.5 and its remark.
These results use the derived functors of the inverse limit of sections
of the finite Witt tower. We also compute ordinary period sections and
their reductions on the geometric Kummer nerve.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Reduction

variable {R S : Type*} [CommRing R] [CommRing S] (l : ℕ) [Fact l.Prime]

private def reduceEquiv (e : R ≃+* S) (n : ℕ) :
    R ⧸ span {(l : R) ^ n} ≃+* S ⧸ span {(l : S) ^ n} :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast])

private def reduceWitt [CharP R l] [PerfectRing R l] (e : S ≃+* WittVector l R) :
    S ⧸ span {(l : S)} ≃+* R :=
  (Ideal.quotientEquiv _ (span {(l : WittVector l R)}) e
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans WittVector.quotientPEquiv

private theorem reduceWitt_apply [CharP R l] [PerfectRing R l]
    (e : S ≃+* WittVector l R) (x : S) :
    reduceWitt l e (Ideal.Quotient.mk _ x) = WittVector.constantCoeff (e x) := by
  exact WittVector.quotientPEquiv_mk (e x)

end Reduction

section Analytic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
  {X : AdicSpace.{0}} {b : 𝒪[c.C] →+* adicPlus.obj (op X)}

local notation "q" => (p : ℕ)
local notation "T" => PreTilt 𝒪[Cyclo.C c] q

/-- Paper: BMS Lemma 5.5. Higher derived sections of the analytic Witt
tower are annihilated by Teichmüller lifts of the maximal ideal. -/
theorem TiltedAcyclicity.tower_teich {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX)
    (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y) (i : ℕ) (hi : 0 < i)
    (a : T) (ha : ¬ IsUnit a) :
    (objectTowerCohomology (ProEtale.analyticTopology X hX) Y i).map
      (towerWittAction (F := analyticTilted hX q) q (analyticTiltScalars c b hX) (WittVector.teichmuller q a)) = 0 :=
  finiteWittTower_teich (F := analyticTilted hX q) q (analyticTiltScalars c b hX) Y i hi (H.higher Y hY) a ha

/-- Paper: BMS remark following Lemma 5.5. Annihilation by the full Witt
ideal, described by noninvertibility of every Witt coordinate. -/
theorem TiltedAcyclicity.tower_higher {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX)
    (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y) (i : ℕ) (hi : 0 < i)
    (w : WittVector q T) (hw : ∀ n, ¬ IsUnit (w.coeff n)) :
    (objectTowerCohomology (ProEtale.analyticTopology X hX) Y i).map
      (towerWittAction (F := analyticTilted hX q) q (analyticTiltScalars c b hX) w) = 0 :=
  finiteWittTower_annihilation (F := analyticTilted hX q) q (analyticTiltScalars c b hX) Y i hi (H.higher Y hY) w hw

/-- The infinite tower in degree zero over an object with zero completed ring. -/
theorem wittTower_zero_of_subsingleton {hX : X.IsLocallyNoetherianAnalytic} (Y : AnalyticProEtale X hX)
    (h : Subsingleton (analyticPlusRing hX q Y)) :
    Subsingleton ((objectTowerCohomology (ProEtale.analyticTopology X hX) Y 0).obj (finiteWittTower q (analyticTilted hX q))) := by
  let := AnalyticEtale.finiteLimits hX
  have hz : Subsingleton ((analyticTilted hX q).obj.obj (op Y)) :=
    tiltedSheaf_subsingleton (ProEtale.analyticData X hX) (analyticPlus X) q (op Y) h
  refine ⟨fun x y => (finiteWittTowerH0 q (analyticTilted hX q) Y).injective ?_⟩
  exact WittVector.ext fun _ => hz.elim _ _


/-- The comparison of ordinary analytic Witt sections via the tilted evaluation. -/
def TiltedAcyclicity.wittEquiv {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y) :
    WittVector q (PreTilt (analyticPlusRing hX q Y) q) ≃+* (analyticWitt hX q).obj.obj (op Y) :=
  RingEquiv.ofBijective _ (H.witt_bijective Y hY)

/-- Paper: BMS Lemma 5.5. The derived inverse limit of sections in degree
zero recovers the full Witt ring of the completed tilt. -/
def TiltedAcyclicity.towerH0 {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y) :
    ((objectTowerCohomology (ProEtale.analyticTopology X hX) Y 0).obj (finiteWittTower q (analyticTilted hX q))) ≃+ WittVector q (PreTilt (analyticPlusRing hX q Y) q) :=
  (finiteWittTowerH0 q (analyticTilted hX q) Y).trans (H.wittEquiv Y hY).symm.toAddEquiv

/-- Ordinary sections of the period module agree with degree zero of
the derived tower, including on the empty object. -/
def periodModuleToTowerH0 (c : Cyclo p) (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (hX : X.IsLocallyNoetherianAnalytic) (U : AnalyticProEtale X hX) :
    (analyticPeriodModule c b hX).obj.obj (op U) ≃+
      ((objectTowerCohomology (ProEtale.analyticTopology X hX) U 0).obj
        (finiteWittTower q (analyticTilted hX q))) :=
  (finiteWittTowerH0 q (analyticTilted hX q) U).symm

/-- On an affinoid perfectoid, ordinary Witt sections modulo p^n
are the sections of the length n Witt sheaf. -/
def TiltedAcyclicity.wittModPow {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y) (n : ℕ) :
    (analyticWitt hX q).obj.obj (op Y) ⧸ span {(q : (analyticWitt hX q).obj.obj (op Y)) ^ n}
      ≃+* (finiteWitt q n (analyticTilted hX q)).obj.obj (op Y) :=
  (reduceEquiv q (H.wittEquiv Y hY).symm n).trans
    ((WittVector.quotientPPowEquiv n).trans
      (TruncatedWittVector.mapEquiv n (H.tiltEquiv Y hY)))

/-- The comparison modulo p^n is induced by ordinary truncation. -/
theorem TiltedAcyclicity.wittModPow_apply {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX) (Y : AnalyticProEtale X hX)
    [Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y)
    (n : ℕ) (x : (analyticWitt hX q).obj.obj (op Y)) :
    H.wittModPow Y hY n (Ideal.Quotient.mk _ x) =
      WittVector.truncate n (show WittVector q ((analyticTilted hX q).obj.obj (op Y)) from x) := by
  let e := H.wittEquiv Y hY
  obtain ⟨z, rfl⟩ := e.surjective x
  change TruncatedWittVector.mapEquiv n (H.tiltEquiv Y hY)
      (WittVector.quotientPPowEquiv n (Ideal.Quotient.mk _ (e.symm (e z)))) =
    WittVector.truncate n (WittVector.map (analyticTiltEvaluation hX p Y) z)
  rw [RingEquiv.symm_apply_apply, WittVector.quotientPPowEquiv_mk,
    TruncatedWittVector.mapEquiv_apply, TruncatedWittVector.map_wittVector_truncate]
  exact congrArg (fun f => WittVector.truncate n (WittVector.map f z)) (H.tiltEquiv_hom Y hY)

/-- Ordinary period sections have no p-torsion on an affinoid perfectoid. -/
theorem TiltedAcyclicity.periodModule_regular {hX : X.IsLocallyNoetherianAnalytic} (H : TiltedAcyclicity c b hX)
    (Y : AnalyticProEtale X hX) (hY : AffinoidPerfectoid hX q Y) :
    Function.Injective (fun x : (analyticPeriodModule c b hX).obj.obj (op Y) => q • x) := by
  let := AnalyticEtale.finiteLimits hX
  rcases subsingleton_or_nontrivial (analyticPlusRing hX q Y) with hz | hn
  · have he : Subsingleton ((analyticTilted hX q).obj.obj (op Y)) :=
      tiltedSheaf_subsingleton (ProEtale.analyticData X hX) (analyticPlus X) q (op Y) hz
    exact fun _ _ _ => WittVector.ext fun _ => he.elim _ _
  · have := completed_nonunit q Y
    let e := (H.wittEquiv Y hY).symm
    intro x y h
    apply e.injective
    have hr : (q : WittVector q (PreTilt (analyticPlusRing hX q Y) q)) ∈
        (WittVector q (PreTilt (analyticPlusRing hX q Y) q))⁰ :=
      WittVector.p_mem_nonZeroDivisors
    apply (mul_cancel_left_mem_nonZeroDivisors hr).mp
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    exact (map_nsmul e q _).symm.trans ((congrArg e h).trans (map_nsmul e q _))

/-- Pair the base map with its acyclicity proof when specializing to the
affine generic fibre. This avoids unfolding the structure ring of the chart
during elaboration. -/
structure AcyclicTilt (c : Cyclo p) {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic) where
  base : 𝒪[c.C] →+* adicPlus.obj (op X)
  acyclic : TiltedAcyclicity c base hX

/-- The scalars of a tilted site with its base map specified. -/
def AcyclicTilt.scalars {hX : X.IsLocallyNoetherianAnalytic} (h : AcyclicTilt c hX) :
    (Functor.const (AnalyticProEtale X hX)ᵒᵖ).obj (CommRingCat.of (ULift.{1} T)) ⟶ (analyticTilted hX q).obj :=
  analyticTiltScalars c h.base hX

/-- Evaluation on an affinoid perfectoid object with its base map specified. -/
def AcyclicTilt.evaluation {hX : X.IsLocallyNoetherianAnalytic} (h : AcyclicTilt c hX) (Y : AnalyticProEtale X hX)
    [hB : Fact (¬ IsUnit (q : analyticPlusRing hX q Y))] (hY : AffinoidPerfectoid hX q Y) :
    (PreTilt (analyticPlusRing hX q Y) q) ≃+* (analyticTilted hX q).obj.obj (op Y) :=
  RingEquiv.ofBijective (analyticTiltEvaluation hX p Y) (h.acyclic.evaluation Y hY hB.out)

/-- Tilted acyclicity acts through the scalar map of the same site. -/
theorem AcyclicTilt.higher {hX : X.IsLocallyNoetherianAnalytic} (h : AcyclicTilt c hX) (Y : AnalyticProEtale X hX)
    (hY : AffinoidPerfectoid hX q Y) (i : ℕ) (hi : 0 < i) (x : T) (hx : ¬ IsUnit x) :
    (objectCohomology (ProEtale.analyticTopology X hX) Y i).map (scalarAction (F := analyticTilted hX q) h.scalars x) = 0 :=
  h.acyclic.higher Y hY i hi x hx

end Analytic

section Nerve

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Z" k:max => periodFibrePowers c F s k
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Cₖ" k:max => analyticPlusRing hn q (PowerPresentation.Z (Z k))
local notation "T" k:max => PreTilt (Cₖ k : CommRingCat) q
local notation "Y" k:max => op (PowerPresentation.Z (Z k))
local notation "A" => analyticTilted hn q

local instance tiltedCochainLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

/-- The higher tilted cohomology of every term of the actual Čech nerve
is annihilated by every element of the maximal ideal. -/
theorem periodFibrePowers_higher (h : AcyclicTilt c hn)
    (k i : ℕ) (hi : 0 < i) (x : PreTilt 𝒪[c.C] q) (hx : ¬ IsUnit x) :
    (objectCohomology (ProEtale.analyticTopology X hn) (Z k).Z i).map
      (scalarAction (F := A) h.scalars x) = 0 :=
  h.higher (Z k).Z (periodFibrePowers_affinoidPerfectoid c F s k) i hi x hx

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local instance tiltedCochainNonunit (k : ℕ) : Fact ¬IsUnit (q : (Cₖ k : CommRingCat)) :=
  periodNerve_nonunit c F s k

attribute [local instance] periodNerve_nonunit

local notation "W" => WittVector q (PreTilt B q)
local instance tiltedWeakCochain : TopologicalSpace W := weakTopology c b U
local instance tiltedRingCochain : IsTopologicalRing W := topologicalWitt c b U
local notation "L" k:max => C(H k, W)

/-- In every degree, ordinary Witt sections agree with the continuous
cochains via the completed integral presheaf and the tilted evaluation. -/
def tiltedCochainWitt (h : AcyclicTilt c hn) (k : ℕ) :
    L k ≃+* (analyticWitt hn q).obj.obj (Y k) :=
  (periodNerveWitt c F s k).symm.trans
    (WittVector.mapEquiv (h.evaluation (Z k).Z (periodFibrePowers_affinoidPerfectoid c F s k)))

/-- Reduction of continuous cochains modulo p, computed on the corresponding
geometric power by the zeroth Witt coordinate. -/
def tiltedCochainModP (h : AcyclicTilt c hn) (k : ℕ) :
    (L k) ⧸ span {(q : L k)} ≃+* (A).obj.obj (Y k) :=
  (reduceWitt q (periodNerveWitt c F s k).symm).trans
    (h.evaluation (Z k).Z (periodFibrePowers_affinoidPerfectoid c F s k))

/-- On representatives the reduction takes the zeroth coefficient before
applying the comparison to the sheaf. -/
theorem tiltedCochainModP_apply (h : AcyclicTilt c hn) (k : ℕ)
    (x : WittVector q (T k)) :
    tiltedCochainModP c F s h k (Ideal.Quotient.mk _ (periodNerveWitt c F s k x)) =
      analyticTiltEvaluation hn p (Z k).Z (WittVector.constantCoeff x) := by
  let e := periodNerveWitt c F s k
  exact congrArg (analyticTiltEvaluation hn p (Z k).Z)
    ((reduceWitt_apply q e.symm (e x)).trans
      (congrArg WittVector.constantCoeff (e.symm_apply_apply x)))

local instance tiltedCochainScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥

/-- The mod p image of the continuous differential is the tilted evaluation
of the zeroth coefficient of the actual alternating presheaf boundary. -/
theorem tiltedCochainModP_boundary (h : AcyclicTilt c hn) (k : ℕ)
    (x : WittVector q (T k)) :
    tiltedCochainModP c F s h (k+1) (Ideal.Quotient.mk _
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom (periodNerveWitt c F s k x))) =
    analyticTiltEvaluation hn p (Z (k+1)).Z
      (WittVector.constantCoeff (periodCechBoundary c F s k x)) := by
  have e : periodNerveWitt c F s (k+1) (periodCechBoundary c F s k x) =
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom (periodNerveWitt c F s k x)) :=
    ContinuousMap.ext (periodCechBoundary_apply c F s k x)
  exact (congrArg (fun z => tiltedCochainModP c F s h (k+1) (Ideal.Quotient.mk _ z)) e.symm).trans
    (tiltedCochainModP_apply c F s h (k+1) _)

open HomologicalComplex

local instance tiltedCochainGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

local notation "Γ" k:max =>
  (sheafToPresheaf (ProEtale.analyticTopology X hn) AddCommGrpCat ⋙
    Functor.obj (evaluation _ _) (Y k))
local notation "M" k:max => (L k) ⧸ span {(q : L k)}

/-- Comparison of the mod p term in degree k with derived tilted sections
of the corresponding geometric power, using a common injective resolution. -/
def tiltedCochainToResolution (h : AcyclicTilt c hn)
    (I : InjectiveResolution (additiveSheaf A)) (k : ℕ) :
    (CochainComplex.single₀ _).obj (AddCommGrpCat.of (ULift.{1} (M k))) ⟶
      ((Γ k).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  resolutionComparison (Γ k) I (tiltedCochainModP c F s h k).toAddEquiv

/-- Exact H⁰ comparison for every column of the Čech double complex. -/
theorem tiltedCochainToResolution_zero (h : AcyclicTilt c hn)
    (I : InjectiveResolution (additiveSheaf A)) (k : ℕ) :
    QuasiIsoAt (tiltedCochainToResolution c F s h I k) 0 :=
  resolutionComparison_zero (Γ k) I (tiltedCochainModP c F s h k).toAddEquiv

/-- Columnwise almost comparison. The map on cohomology is injective,
and every nonunit of the tilted integers kills the cokernel. -/
theorem tiltedCochainToResolution_almost (h : AcyclicTilt c hn)
    (I : InjectiveResolution (additiveSheaf A)) (k i : ℕ)
    (x : PreTilt 𝒪[c.C] q) (hx : ¬ IsUnit x) :
    Mono (homologyMap (tiltedCochainToResolution c F s h I k) i) ∧
    homologyMap (((Γ k).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (scalarAction (F := A) h.scalars x) I I)) i ≫
        cokernel.π (homologyMap (tiltedCochainToResolution c F s h I k) i) = 0 := by
  let e := (tiltedCochainModP c F s h k).toAddEquiv
  refine ⟨resolutionComparison_mono (Γ k) I e i, ?_⟩
  exact resolutionComparison_cokernel (Γ k) I e (scalarAction (F := A) h.scalars x)
    (fun j hj => periodFibrePowers_higher c F s h k j hj x hx) i

end Nerve

end Masullo.Foundations.PrismaticSite.AOmega
