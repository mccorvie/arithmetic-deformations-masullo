module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Naturality
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Columns_Imports

/-!
# Comparison on admissible powers

Paper: Complete I.3.5.3.1, p. 102, via BMS §5 and §9. The admissible
hypothesis suffices for the common resolution on the entire nerve.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Reduction

private theorem bijective_of_evaluation {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]
    (l : ℕ) [Fact l.Prime] [CharP R l] [PerfectRing R l] (e : WittVector l R ≃+* B)
    (a : R →+* S) (ha : Function.Bijective a) (r : B ⧸ span {(l : B)} →+* S)
    (hr : ∀ x, r (Ideal.Quotient.mk _ (e x)) = a (WittVector.constantCoeff x)) :
    Function.Bijective r := by
  let u := Ideal.quotientEquiv (span {(l : B)}) (span {(l : WittVector l R)}) e.symm
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  let v := (u.trans WittVector.quotientPEquiv).trans (RingEquiv.ofBijective a ha)
  suffices h : r = v.toRingHom by rw [h]; exact v.bijective
  apply Ideal.Quotient.ringHom_ext
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (hr x).trans (congrArg a ((WittVector.quotientPEquiv_mk (e.symm (e x))).trans
    (congrArg WittVector.constantCoeff (e.symm_apply_apply x))).symm)

end Reduction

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
local instance columnsLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local instance columnsNonunit (k : ℕ) : Fact ¬IsUnit (q : (Cₖ k : CommRingCat)) :=
  periodNerve_nonunit c F s k

attribute [local instance] periodNerve_nonunit

local notation "W" => WittVector q (PreTilt B q)
local instance columnsWeak : TopologicalSpace W := weakTopology c b U
local instance columnsRing : IsTopologicalRing W := topologicalWitt c b U
local notation "L" k:max => C(H k, W)

local notation "M" k:max => (L k) ⧸ span {(q : L k)}
local notation "π₀" k:max => Ideal.Quotient.mk (span {(q : L k)})
local notation "u" => affineGenericBase c E
local notation "β" => analyticTiltScalars c (geometricScalars c u) hn
local notation "Γ" k:max =>
  (sheafToPresheaf (ProEtale.analyticTopology X hn) AddCommGrpCat ⋙
    Functor.obj (evaluation _ _) (Y k))

local instance columnsGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

open HomologicalComplex

/-- The canonical reduction map is bijective on the actual powers. -/
theorem reductionMap_bijective (h : AdmissibleTiltedAcyclicity c hn u) (k : ℕ) :
    Function.Bijective (reductionMap c F s k) :=
  bijective_of_evaluation q (periodNerveWitt c F s k) (analyticTiltEvaluation hn p (Z k).Z)
    (h.evaluation _ (periodFibrePowers_admissible c F s k) (periodNerve_nonunit c F s k).out)
    _ fun x => (reductionMap_apply c F s k x).trans (reduceSections_apply c F s k x)

/-- Termwise comparison using the admissible acyclicity theorem. -/
@[expose] def admissibleModP (h : AdmissibleTiltedAcyclicity c hn u) (k : ℕ) :
    M k ≃+* (A).obj.obj (Y k) :=
  RingEquiv.ofBijective _ (reductionMap_bijective c F s h k)

/-- The augmentation into sections of the same resolution on every power. -/
@[expose] def column (h : AdmissibleTiltedAcyclicity c hn u)
    (I : InjectiveResolution (additiveSheaf A)) (k : ℕ) :
    (CochainComplex.single₀ _).obj (AddCommGrpCat.of (ULift.{1} (M k))) ⟶
      ((Γ k).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  resolutionComparison (Γ k) I (admissibleModP c F s h k).toAddEquiv

/-- The comparison is exact in degree zero and almost exact in all degrees. -/
theorem column_comparison (h : AdmissibleTiltedAcyclicity c hn u)
    (I : InjectiveResolution (additiveSheaf A)) (k : ℕ) :
    QuasiIsoAt (column c F s h I k) 0 ∧
    ∀ (i : ℕ) (x : PreTilt 𝒪[c.C] q), ¬IsUnit x →
      Mono (homologyMap (column c F s h I k) i) ∧
      homologyMap (((Γ k).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (scalarAction (F := A) β x) I I)) i ≫
        cokernel.π (homologyMap (column c F s h I k) i) = 0 := by
  let e := (admissibleModP c F s h k).toAddEquiv
  refine ⟨resolutionComparison_zero (Γ k) I e, fun i x hx =>
    ⟨resolutionComparison_mono (Γ k) I e i, ?_⟩⟩
  exact resolutionComparison_cokernel (Γ k) I e (scalarAction (F := A) β x)
    (fun j hj => h.higher _ (periodFibrePowers_admissible c F s k) j hj x hx) i

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
