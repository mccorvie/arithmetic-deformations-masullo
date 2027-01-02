module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeKummer
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePointIso

/-!
# Evaluation of the integral comparison on all factors

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the value of the comparison of divided
cochains, including transport from the small model of the category of factors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "B" => QBase.period c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "QF" => qLowerComplex B

namespace Tuple
open OperatorEmpty.Boundary AtlasOpens
attribute [local instance] Factor.essentiallySmall

local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))
local notation "src" => Factor.charts c ⋙ Marked.Boundary.source c ⋙ Ev
local notation "KF" => kummerOnFactors c
local notation "W" => Factor.charts c
local notation "E" => equivSmallModel Factor

/-- The four paths in the arity-one comparison. -/
@[expose] def pointDivided :
    ((src) ⋙ T) ⋙ Q ≅ (KF) ⋙ Q :=
  (liftedPointIso c (integralLeft c) (integralLeft_quasi c)).symm ≪≫
    liftedPointIso c (integralRight c) (integralRight_quasi c) ≪≫
    Functor.isoWhiskerLeft W (liftedPointIso c (Marked.allToBar c) (Marked.allToBar_quasi c)) ≪≫
    (Functor.isoWhiskerLeft W (liftedPointIso c (pad (Marked.pairsToBar c))
      (Marked.allPairs_quasi c))).symm

/-- The pointwise map including small-envelope restriction. -/
@[expose] def pointKummer :
    (Factor.rings ⋙ QF) ⋙ Q ≅ (KF) ⋙ Q :=
  Factor.allFrames.pointMap c ≪≫ liftedPointIso c (Factor.toFactors c) (Factor.toFactors_quasiIso c) ≪≫
    pointDivided c

variable {I : Type} [SmallCategory I] (s : I ⥤ Factor)

theorem divided_evaluates :
    Evaluates (dividedIso c s).hom (Functor.whiskerLeft s (pointDivided c).hom) :=
  (pointIso_inv_evaluates s (Functor.whiskerRight (integralLeft c) T)
      (liftedPointIso c (integralLeft c) (integralLeft_quasi c)) (fun _ => rfl)
      (@asIso _ _ _ _ _ (Frames.realize_inverts c (Functor.whiskerLeft s (integralLeft c))
        (fun i => integralLeft_quasi c (s.obj i)))) rfl).comp
    ((pointIso_evaluates s (Functor.whiskerRight (integralRight c) T)
      (liftedPointIso c (integralRight c) (integralRight_quasi c)) (fun _ => rfl)).comp
      ((pointIso_evaluates (s ⋙ W) (Functor.whiskerRight (Marked.allToBar c) T)
      (liftedPointIso c (Marked.allToBar c) (Marked.allToBar_quasi c)) (fun _ => rfl)).comp
        (pointIso_inv_evaluates (s ⋙ W) (Functor.whiskerRight (pad (Marked.pairsToBar c)) T)
      (liftedPointIso c (pad (Marked.pairsToBar c)) (Marked.allPairs_quasi c)) (fun _ => rfl)
      (@asIso _ _ _ _ _ (Frames.realize_inverts c (Functor.whiskerLeft (s ⋙ W) (pad (Marked.pairsToBar c)))
        (fun i => Marked.allPairs_quasi c ((s ⋙ W).obj i)))) rfl)))

theorem qDivided_evaluates :
    Evaluates (qDividedIso c s).hom (Functor.whiskerLeft s (pointKummer c).hom) :=
  ((Frames.selected s).coherentPoint_evaluates c).comp
    ((pointIso_evaluates s (Functor.whiskerRight (Factor.toFactors c) T)
      (liftedPointIso c (Factor.toFactors c) (Factor.toFactors_quasiIso c)) (fun _ => rfl)).comp
      (divided_evaluates c s))

theorem qKummer_evaluates :
    Evaluates (qKummer c s).hom (Functor.whiskerLeft s (pointKummer c).hom) := by
  refine Evaluates.extend (E) (factorFraction c) (pointKummer c).hom ?_ s
  rw [factorFraction_iso]
  exact qDivided_evaluates c _

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
