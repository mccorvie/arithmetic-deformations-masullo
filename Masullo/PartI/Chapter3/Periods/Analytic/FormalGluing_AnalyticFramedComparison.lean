module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Marked
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedHigh
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedLow
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedSurjection
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticPrimePowers

/-!
# Finite comparison on framed charts and the proper model

Paper: Complete I.3.5.3.1–3, pp. 102–104. The same perfectoid Čech condition as
for the marked period comparison suffices for the finite comparison on a framed
chart. The comparison on the proper model also requires formal descent.
-/

public section

namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedComparison

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega AOmega.AlmostCech AOmega.GlobalComparison AOmega.IntegralQPeriod
open ProperBeta IntegralEtale AnalyticFramedDescent

attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime]

section Charts

variable (c : Cyclo p) [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E

section Scalars

private theorem change_base {X : TauCeti.AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    {u v : X ⟶ (Analytification.ground c.C).space}
    (e : geometricScalars c u = geometricScalars c v)
    (h : PerfectoidCechObligation c hX u) : PerfectoidCechObligation c hX v := by
  obtain ⟨B, hB, H⟩ := h
  have he : exactCovers c hX u B = exactCovers c hX v B := by
    funext Y
    unfold exactCovers
    rw [e]
  refine ⟨B, hB, H.perfectoid, ?_⟩
  rw [← he]
  exact H.reached

end Scalars

/-- The fixed model and the coordinate projection give the same Čech condition.
Only the induced maps on integral scalars enter the exactness test. -/
theorem fixedCech_iff_tiltedCech (E : smoothZ.FullSubcategory) :
    PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E) ↔
    PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (TiltedCech.affineGenericBase c E) := by
  have e : geometricScalars c (FixedCech.affineGenericBase c E) =
      geometricScalars c (TiltedCech.affineGenericBase c E) :=
    (affineGenericScalars_eq c E).symm.trans (affineGenericScalars_coordinate c E)
  exact ⟨change_base c _ e, change_base c _ e.symm⟩

/-- Paper: Complete I.3.5.3.2, p. 103. Modulo p the comparison at the limit of
the Kummer tower is an isomorphism in every degree on a nonempty generic fibre. -/
theorem frameAlpha_isIso_all [Nontrivial (fibreTest c E).R]
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c E)) (n : ℕ) :
    let : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (frameAlpha c F p.val n) := by
  let : NeZero p.val := ⟨hp.out.ne_zero⟩
  match n with
  | 0 => exact frameAlpha_zero_isIso c F p.val
  | 1 =>
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(AddCommGrpCat.mono_iff_injective _).mp (frameAlpha_one_mono c F p.val),
        AnalyticFramedSurjection.frameAlpha_one_surjective_of_obligation c F h⟩
  | n + 2 =>
    exact AnalyticFramedHigh.frameAlpha_isIso_of_fixedCech c F h (n + 2) (Nat.le_add_left 2 n)

include F in
/-- Paper: Complete I.3.5.3.2, p. 103. The comparison modulo p descends to the
affinoid. The tower argument is needed only when the generic fibre is nonempty. -/
theorem frameFibre_isIso_modP
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c E)) (n : ℕ) :
    IsIso ((fibreComparison c E n).app (AddCommGrpCat.of (ULift (ZMod p.val)))) := by
  let : NeZero p.val := ⟨hp.out.ne_zero⟩
  exact frameFibre_isIso c F p.val (fun _ => frameAlpha_isIso_all c F h) n

include F in
/-- Paper: Complete I.3.5.3.2, pp. 103–104. The actual comparison with coefficients
ℤ/pᵏ on every framed chart, including disconnected fibres and level zero. -/
theorem frameFibre_isIso_primePowers
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c E)) (k n : ℕ) :
    IsIso ((fibreComparison c E n).app (coefficients p k)) :=
  AnalyticPrimePowers.verySmallFibre_isIso_primePowers c
    (fun A G hA => frameFibre_isIso_modP c G ((fixedCech_iff_tiltedCech c A).mpr hA))
    F ((fixedCech_iff_tiltedCech c E).mp h) k n

end Charts

section Markings

variable (c : Cyclo p)

/-- Paper: Complete I.3.5.3.2, p. 103. A single marked chart needs only its own
covering criterion, independently of the list of extra completed units. -/
theorem fibreComparison_isIso_of_cover (X : Marked c) (h : Marked.CoverCriterion c X) (k n : ℕ) :
    IsIso ((fibreComparison c X.base n).app (coefficients p k)) :=
  frameFibre_isIso_primePowers c X.frame h k n

/-- Paper: Complete I.3.5.3.2, p. 103. The marked covering criteria suffice on
all framed opens. Only a nonempty generic fibre needs a marking. -/
theorem fibreComparison_isIso_of_covers (h : ∀ X, Marked.CoverCriterion c X)
    (A : smoothZ.FullSubcategory) (G : VerySmallFrame A.obj) (k n : ℕ) :
    IsIso ((fibreComparison c A n).app (coefficients p k)) := by
  obtain h₀ | h₀ := subsingleton_or_nontrivial (fibreTest c A).R
  · have := emptyFibre_isIso c A h₀ n
    infer_instance
  · let R := CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
    have : Nontrivial (GenericRing p.val R) := h₀
    have : Nontrivial R := (algebraMap R (GenericRing p.val R)).domain_nontrivial
    exact fibreComparison_isIso_of_cover c (Marked.initialList c G) (h _) k n

end Markings

section Proper

open AOmega.InvertMu ProperBetaBMS57 AnalyticModel

variable {N : ℕ+} {Z : Scheme.{0}}
  (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) (d : PeriodData N p)

local notation "c" => cyclo d

/-- Paper: Complete I.3.5.3.2, p. 103. On an individual marked open the
comparison is invertible and commutes with restriction from the proper model
at the given precision. This square is available before formal descent. -/
theorem completed_square_of_cover (s : Smooth g) [IsProper g]
    (X : Marked c) (j : Spec X.base.obj ⟶ Z) (h : Marked.CoverCriterion c X) (k n : ℕ) :
    IsIso ((fibreComparison c X.base n).app (coefficients p k)) ∧
    (finiteEtaleMap (genericChart g d j) n).app (coefficients p k) ≫
      (finiteEtaleMap (sp (fibrePoint c X.base)) n).app (coefficients p k) ≫
      (fibreComparison c X.base n).app (coefficients p k) =
    (algToAn (model d g s).genericCover n).app (coefficients p k) ≫
      (analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c X.base)
        (completedChart g d j s ≫ (realization (model d g s)).hom) n).app (coefficients p k) :=
  ⟨fibreComparison_isIso_of_cover c X h k n,
    NatTrans.congr_app (completed_square g d j s n) (coefficients p k)⟩

/-- Paper: Complete I.3.5.3.2, p. 103. Formal descent at this precision and
the marked covering criteria imply invertibility of the proper model map. -/
theorem finiteMap_iso_of_covers (s : Smooth g) (h : IsProper g) (k : ℕ)
    (glue : FormalDescent g d s k) (covers : ∀ X, Marked.CoverCriterion c X) (n : ℕ) :
    IsIso (finiteMap d g s k n) :=
  finiteMap_iso g d s h k glue (fun A F => fibreComparison_isIso_of_covers c covers A F k) n

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Transport the proper model map
at each prime power to any presentation of the geometric generic fibre. -/
theorem finiteComparison_of_covers (s : Smooth g) (h : IsProper g)
    (D : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N)))
    (glue : ∀ k, FormalDescent g d s k) (covers : ∀ X, Marked.CoverCriterion c X) (n : ℕ) :
    ProperBetaMaster.FiniteComparison p g D n :=
  fun k => (finiteMap_iff g d s D k n).mp (finiteMap_iso_of_covers g d s h k (glue k) covers n)

end Proper

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedComparison
