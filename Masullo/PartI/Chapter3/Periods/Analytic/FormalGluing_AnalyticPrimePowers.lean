module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticPrimePowers_Devissage
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Descent

/-!
# The comparison isomorphism with coefficients `ℤ/p^k`

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. The comparison map `fibreComparison c A`
goes from the étale cohomology of the spectrum of the ring of the affine generic fibre of `A` to the cohomology of its
analytic étale site.

* `affinoidMap_delta`, `fibreComparison_delta`: the comparison map commutes with the connecting maps of short exact
  sequences of coefficient groups.
* `fibreComparison_isIso_primePowers`: for every smooth `ℤ`-algebra `A`, if the comparison map is an isomorphism in all
  degrees for `ℤ/p`, it is one in all degrees for all `ℤ/p^k`.
* `circleFibre_isIso_primePowers`: for the circle the only hypothesis is `PerfectoidCechObligation`.
* `verySmallFibre_isIso_primePowers`: the implication for the family of algebras with a very small frame.

Scope: the mod `p` statement for algebras other than the circle is a hypothesis here. `PerfectoidCechObligation` is not
proved here.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison (affineGenericScalars)
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Affinoid
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {q : ℕ}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map of an affinoid commutes with the
connecting maps on the étale site of the spectrum and on the analytic étale site. -/
theorem affinoidMap_delta (hq : IsPseudoUniformizer (q : D.R)) {S : ShortComplex Ab₁} (h : S.ShortExact) (n : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of D.R)))
      AddCommGrpCat.{1}).obj S.X₃) n) :
    affinoidMap D hq (n + 1) S.X₁ (constantDelta.{2} _ h n x) =
      constantDelta.{2} (AnalyticEtale.topology D.space) h n (affinoidMap D hq n S.X₃ x) := by
  obtain ⟨y, rfl⟩ := (affinoid_second_bijective D hq n S.X₃).2 x
  rw [← restrictH_delta, affinoidMap_restrict, affinoidMap_restrict, restrictH_delta]

/-- The comparison maps of an affinoid in all degrees are compatible with connecting maps. -/
theorem affinoidComparison_deltaCompatible (hq : IsPseudoUniformizer (q : D.R)) :
    DeltaCompatible (affinoidComparison D hq) := fun _ h n x ↦
  (affinoidComparison_apply D hq (n + 1) _ _).trans ((affinoidMap_delta D hq h n x).trans
    (congrArg (constantDelta.{2} (AnalyticEtale.topology D.space) h n)
      (affinoidComparison_apply D hq n _ x).symm))

end Affinoid

section Fibre
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic

local notation "Zp" => (AddCommGrpCat.of (ULift (ZMod (Subtype.val p))) : (AddCommGrpCat : Type 2))

section General
variable (A : smoothZ.FullSubcategory)

/-- The comparison maps of the affine generic fibre of `A` in all degrees are compatible with connecting maps. -/
theorem fibreComparison_deltaCompatible : DeltaCompatible (fibreComparison c A) := by
  have e : fibreComparison c A = affinoidComparison (fibreTest c A) (fibreTest_uniformizer c A) :=
    funext (fibreComparison_def c A)
  rw [e]
  exact affinoidComparison_deltaCompatible (fibreTest c A) (fibreTest_uniformizer c A)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map of the affine generic fibre of `A`
commutes with the connecting maps on the étale site of the spectrum and on the analytic étale site. -/
theorem fibreComparison_delta {S : ShortComplex Ab₁} (h : S.ShortExact) (n : ℕ)
    (x : (etaleFunctor (Spec (CommRingCat.of (fibreTest c A).R)) n).obj S.X₃) :
    (fibreComparison c A (n + 1)).app S.X₁ (constantDelta.{2} _ h n x) =
      constantDelta.{2} (AnalyticEtale.topology (affineGeneric c A)) h n ((fibreComparison c A n).app S.X₃ x) :=
  fibreComparison_deltaCompatible c A h n x

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **From `ℤ/p` to `ℤ/p^k`.** For every smooth
`ℤ`-algebra `A`, if the comparison map of its affine generic fibre is an isomorphism in every degree for the coefficients
at level one, it is an isomorphism in every degree for the coefficients at every level `k`. -/
theorem fibreComparison_isIso_of_level_one (h : ∀ n, IsIso ((fibreComparison c A n).app (coefficients p 1)))
    (k n : ℕ) : IsIso ((fibreComparison c A n).app (coefficients p k)) :=
  isIso_primePowers p (fibreComparison_deltaCompatible c A) h k n

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. `fibreComparison_isIso_of_level_one` with the
hypothesis stated for the group `ℤ/p`. -/
theorem fibreComparison_isIso_primePowers (h : ∀ n, IsIso ((fibreComparison c A n).app Zp)) (k n : ℕ) :
    IsIso ((fibreComparison c A n).app (coefficients p k)) :=
  fibreComparison_isIso_of_level_one c A (fun n ↦ (coefficients_one p).symm ▸ h n) k n

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The comparison isomorphism with coefficients
`ℤ/p^k`, given the isomorphism in every degree for `ℤ/p`. -/
def fibrePrimePowerIso (h : ∀ n, IsIso ((fibreComparison c A n).app Zp)) (k n : ℕ) :
    (etaleFunctor (Spec (CommRingCat.of (fibreTest c A).R)) n).obj (coefficients p k) ≅
      (siteH (AnalyticEtale.topology (affineGeneric c A)) n).obj (coefficients p k) :=
  have := fibreComparison_isIso_primePowers c A h k n
  asIso ((fibreComparison c A n).app (coefficients p k))

/-- The isomorphism is the comparison map itself. -/
theorem fibrePrimePowerIso_hom (h : ∀ n, IsIso ((fibreComparison c A n).app Zp)) (k n : ℕ) :
    (fibrePrimePowerIso c A h k n).hom = (fibreComparison c A n).app (coefficients p k) := by
  rfl

/-- The isomorphisms commute with the reduction of coefficients from level `k + 1` to level `k`. -/
theorem fibrePrimePowerIso_reduce (h : ∀ n, IsIso ((fibreComparison c A n).app Zp)) (k n : ℕ) :
    (etaleFunctor (Spec (CommRingCat.of (fibreTest c A).R)) n).map (reduce p k) ≫ (fibrePrimePowerIso c A h k n).hom =
      (fibrePrimePowerIso c A h (k + 1) n).hom ≫
        (siteH (AnalyticEtale.topology (affineGeneric c A)) n).map (reduce p k) :=
  (fibreComparison c A n).naturality (reduce p k)

end General

section Circle

variable {c}

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3. **The comparison
map of the circle `H^n(Spec C⟨T^{±1}⟩, ℤ/p^k) ⟶ H^n(𝕋, ℤ/p^k)` is an isomorphism for all `k` and `n`**, under
`PerfectoidCechObligation` for a structure map which induces the integral scalars. -/
theorem circleFibre_isIso_primePowers
    {u : Test.space (fibreTest c circleRing) ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c circleRing)) u) (k n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (coefficients p k)) :=
  fibreComparison_isIso_primePowers c circleRing (AnalyticCircleIso.circleFibre_isIso_of_obligation hu h) k n

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3. The isomorphism
`H^n(Spec C⟨T^{±1}⟩, ℤ/p^k) ≅ H^n(𝕋, ℤ/p^k)` under `PerfectoidCechObligation`. -/
def circlePrimePowerIso {u : Test.space (fibreTest c circleRing) ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c circleRing)) u) (k n : ℕ) :
    (etaleFunctor (Spec (CommRingCat.of (fibreTest c circleRing).R)) n).obj (coefficients p k) ≅
      (siteH (AnalyticEtale.topology (affineGeneric c circleRing)) n).obj (coefficients p k) :=
  fibrePrimePowerIso c circleRing (AnalyticCircleIso.circleFibre_isIso_of_obligation hu h) k n

/-- The isomorphism for the circle is the comparison map itself. -/
theorem circlePrimePowerIso_hom {u : Test.space (fibreTest c circleRing) ⟶ (Analytification.ground c.C).space}
    (hu : geometricScalars c u = affineGenericScalars c circleRing)
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c circleRing)) u) (k n : ℕ) :
    (circlePrimePowerIso hu h k n).hom = (fibreComparison c circleRing n).app (coefficients p k) := by
  rfl

variable (c)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3.
`circleFibre_isIso_primePowers` for the structure map of the tilted Čech comparison. -/
theorem circleFibre_isIso_primePowers_of_tiltedCech
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c circleRing))
      (TiltedCech.affineGenericBase c circleRing)) (k n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (coefficients p k)) :=
  fibreComparison_isIso_primePowers c circleRing (AnalyticCircleIso.circleFibre_isIso_of_tiltedCech c h) k n

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemmas 5.5 and 5.6; Sch1 §3 and Theorem 9.3.
`circleFibre_isIso_primePowers` for the structure map of the fixed frame Čech comparison. -/
theorem circleFibre_isIso_primePowers_of_fixedCech
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c circleRing))
      (FixedCech.affineGenericBase c circleRing)) (k n : ℕ) :
    IsIso ((fibreComparison c circleRing n).app (coefficients p k)) :=
  fibreComparison_isIso_primePowers c circleRing (AnalyticCircleIso.circleFibre_isIso_of_fixedCech c h) k n

end Circle

section VerySmall

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 §3 and Theorem 9.3. The family of smooth `ℤ`-algebras
with a very small frame. Suppose that for each of them `PerfectoidCechObligation` implies the comparison isomorphism in
every degree with coefficients `ℤ/p`. Then for each of them it implies the comparison isomorphism in every degree with
coefficients `ℤ/p^k`, for all `k`. -/
theorem verySmallFibre_isIso_primePowers
    (hmod : ∀ (A : smoothZ.FullSubcategory), VerySmallFrame A.obj →
      PerfectoidCechObligation c (test_noetherian (fibreTest c A)) (TiltedCech.affineGenericBase c A) →
        ∀ n, IsIso ((fibreComparison c A n).app Zp))
    {A : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj)
    (h : PerfectoidCechObligation c (test_noetherian (fibreTest c A)) (TiltedCech.affineGenericBase c A)) (k n : ℕ) :
    IsIso ((fibreComparison c A n).app (coefficients p k)) :=
  fibreComparison_isIso_primePowers c A (hmod A F h) k n

end VerySmall

end Fibre

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
