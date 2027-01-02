module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affinoid
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Domain
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Point
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic
import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Period

/-!
# The comparison for the closed disc and the circle

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The rings
`𝒪⟨T⟩[1/p]` and `𝒪⟨T, T⁻¹⟩[1/p]` over the ring of integers of a complete algebraically closed
field have the closed unit disc and the circle as adic spectra. We construct the comparison map
from the étale cohomology of the spectrum of the ring to the cohomology of `AnalyticEtale` of the
adic spectrum, for every smooth integral algebra, and prove that it is an isomorphism in degree
zero for the disc and the circle. For the ground field it is an isomorphism in every degree.

The files imported here also identify the torsion étale cochains `ArcSupport.etale m` of a ring
with the étale cohomology of its spectrum, with a shift by one (`bigSmallIso`).

For the disc and the circle the comparison in positive degrees is not proved. Neither the
analytic comparison theorem nor arc descent is used.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale
open AlgebraicGeometry (Scheme Spec)
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (A : smoothZ.FullSubcategory)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The affinoid given by the completed scalar
extension of an integral smooth algebra, with `p` inverted. -/
@[expose] def fibreTest : Test := Test.ofStrong (affinePair c A)

theorem fibreTest_space : (fibreTest c A).space = affineGeneric c A := rfl

instance fibreTest_tate : IsTateRing (fibreTest c A).R :=
  inferInstanceAs (IsTateRing
    (GenericRing p.val (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A))))

instance fibreTest_noetherian : IsStronglyNoetherian (fibreTest c A).R :=
  instAffineGenericStronglyNoetherian c A

theorem fibreTest_uniformizer : IsPseudoUniformizer (p.val : (fibreTest c A).R) :=
  affinePair_pseudoUniformizer c A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map from the
étale cohomology of the spectrum of the ring of the affine generic fibre to the cohomology of
the site `AnalyticEtale` of its adic spectrum, natural in the coefficients. -/
def fibreComparison (n : ℕ) :
    etaleFunctor (Spec (CommRingCat.of (fibreTest c A).R)) n ⟶
      siteH (AnalyticEtale.topology (affineGeneric c A)) n :=
  affinoidComparison (fibreTest c A) (fibreTest_uniformizer c A) n

theorem fibreComparison_def (n : ℕ) : fibreComparison c A n =
    affinoidComparison (fibreTest c A) (fibreTest_uniformizer c A) n := by
  rfl

/-- The comparison is an isomorphism in degree zero when the ring is a domain. -/
theorem fibreComparison_zero (h : IsDomain (fibreTest c A).R) :
    IsIso (fibreComparison c A 0) :=
  affinoidComparison_zero_isIso (fibreTest c A)
    (fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he) (fibreTest_uniformizer c A)

/-- Paper: Sch1 Theorem 9.3 in degree zero; Complete Theorem I.3.5.3.2, p. 103. For the closed
unit disc, with ring `𝒪⟨T⟩[1/p]`, the comparison is an isomorphism in degree zero. -/
theorem disc_comparison_zero : IsIso (fibreComparison c discRing 0) :=
  fibreComparison_zero c discRing (disc_isDomain c)

/-- Paper: Sch1 Theorem 9.3 in degree zero; Complete Theorem I.3.5.3.2, p. 103. For the circle,
with ring `𝒪⟨T, T⁻¹⟩[1/p]`, the comparison is an isomorphism in degree zero. -/
theorem circle_comparison_zero : IsIso (fibreComparison c circleRing 0) :=
  fibreComparison_zero c circleRing (circle_isDomain c)

/-- Paper: Sch1 Theorem 9.3; Complete Theorem I.3.5.3.2, p. 103. For the ground field the
comparison is an isomorphism in every degree. -/
theorem point_comparison (hp : IsPseudoUniformizer (p.val : (ground c.C).R)) (n : ℕ) :
    IsIso (affinoidComparison (ground c.C) hp n) :=
  (affinoidComparison_isIso_iff (ground c.C) hp n).mpr (ground_comparison_bijective c hp n)

theorem ground_uniformizer : IsPseudoUniformizer (p.val : (ground c.C).R) := Period.pseudo c

section Cochains
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
variable (m : ℕ) [NeZero m]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion étale cochains of the ring of the
affine generic fibre map to the cohomology of `AnalyticEtale`, with the degree lowered by one. -/
def cochainComparison (n : ℕ) :
    ((ArcSupport.etale.{0} m).obj (CommRingCat.of (fibreTest c A).R)).homology (n + 1) →+
      (siteH (AnalyticEtale.topology (affineGeneric c A)) n).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod m))) :=
  ((fibreComparison c A n).app (AddCommGrpCat.of (ULift.{1} (ZMod m)))).hom.comp
    (etaleEquiv.{2} m (CommRingCat.of (fibreTest c A).R) n).toAddMonoidHom

/-- The torsion étale cochains compute the analytic cohomology exactly in those degrees in which
the comparison of étale and analytic cohomology is bijective. -/
theorem cochainComparison_bijective_iff (n : ℕ) :
    Function.Bijective (cochainComparison c A m n) ↔
      IsIso ((fibreComparison c A n).app (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact Function.Bijective.of_comp_iff _
    (etaleEquiv.{2} m (CommRingCat.of (fibreTest c A).R) n).bijective

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The first cohomology of the torsion étale cochains
of `𝒪⟨T, T⁻¹⟩[1/p]` is the analytic cohomology of the circle in degree zero. -/
theorem circle_cochains : Function.Bijective (cochainComparison c circleRing m 0) :=
  (cochainComparison_bijective_iff c circleRing m 0).mpr
    ((NatTrans.isIso_iff_isIso_app _).mp (circle_comparison_zero c) _)

end Cochains

end Masullo.Complete.BettiLattices.FormalGluing
