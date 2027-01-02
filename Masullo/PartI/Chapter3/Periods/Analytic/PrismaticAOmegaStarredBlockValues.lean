module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodMap
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodSpecialization

/-!
# Evaluating an ordinary period block at a tuple of edges

Paper: Complete, I.3.5.3.1, p. 102. The operation on the period blocks
respects the parameter and carries every variable to the translate by
the partial product of the specified edges.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod IntegralSource Selection
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
attribute [local instance] labelledLimits
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "π" => fromSmall c F
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "sc₁" k:max => RingHom.comp (FrameNerve.model c F k)
  (algebraMap (QBase.V (QBase.period c)) Model)

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve
open Masullo.ADII.Scholze.PeriodEnvelope
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped TensorProduct Simplicial
attribute [local instance] blockValuationNonunit blockValuationComplete periodEnvelopes
variable (D : Stabilized F) {n : ℕ}
local notation "rF" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "iso₀" => periodBlockNerveIso c D.q E φ
local notation "Dₙ" => Functor.obj (cech D.q) (SimplexCategory.mk n)
local notation "W₀" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "W" => WittVector q (PreTilt T q)
local notation "Aₙ" => periodObj p c.C c.ε c.roots Dₙ
local notation "S₀" => Polynomial ℤ

private def ringOf {R : Type} [CommRing R] {M L : CommAlgCat.{0} R} (a : M ⟶ L) :
    M →+* L := a.hom.toRingHom

private theorem ringOf_algebra {R : Type} [CommRing R] {M L : CommAlgCat.{0} R}
    (a : M ⟶ L) (z : R) :
    ringOf a (algebraMap R M z) = algebraMap R L z :=
  a.hom.commutes z

def blockHom : Aₙ →+* YV n :=
  let u := ringOf ((iso₀).hom.app ⦋n⦌)
  let v := ringOf ((comparison c F D).app ⦋n⦌)
  v.comp u

/-- The point of the actual period envelope at a tuple of edges. -/
def sample (g : Hₛ n) : Aₙ →+* W :=
  (periodMap q (Starred.point c b V g)).comp (blockHom c F D)

theorem sample_apply (g : Hₛ n) (x : Aₙ) :
    sample c F D g x = EtaleKummerTower.periodMap q (Starred.point c b V g)
      (show YV n from ((comparison c F D).app ⦋n⦌).hom (((iso₀).hom.app ⦋n⦌).hom x)) := by
  exact Eq.refl _

theorem sample_scalar (g : Hₛ n) (z : W₀) :
    sample c F D g (algebraMap W₀ Aₙ z) = towerScalars c b V z := by
  let f : O →+* N n := sc n
  have e : blockHom c F D (n := n) (algebraMap W₀ Aₙ z) = EtaleKummerTower.periodMap q f z :=
    (congrArg (ringOf ((comparison c F D).app ⦋n⦌))
      (ringOf_algebra ((iso₀).hom.app ⦋n⦌) z)).trans
        (ringOf_algebra ((comparison c F D).app ⦋n⦌) z)
  refine (congrArg (periodMap q (Starred.point c b V g)) e).trans ?_
  rw [towerScalars_eq]
  exact period_comp (r := q) f _ _ (scalars c F n g) z

private theorem poly_parameter (Y₀ : Chart) :
    periodPolynomial c Y₀
        (algebraMap S₀ (MvPolynomial (Fin Y₀.vars) S₀) Polynomial.X) =
      algebraMap W₀ (periodObj p c.C c.ε c.roots Y₀) (Qb).q := by
  have hh : periodPolynomial c Y₀
      (algebraMap S₀ (MvPolynomial (Fin Y₀.vars) S₀) (Polynomial.X - 1)) =
      algebraMap W₀ (periodObj p c.C c.ε c.roots Y₀) ((WittVector.teichmuller p.val c.ε : W₀) - 1) :=
    (period_scalars p c.C c.ε Y₀.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

theorem sample_parameter (g : Hₛ n) :
    sample c F D g (periodPolynomial c Dₙ (MvPolynomial.C Polynomial.X)) =
      wittScalar c (towerBase c b V) Polynomial.X := by
  refine (congrArg (sample c F D g) (poly_parameter c Dₙ)).trans ?_
  erw [sample_scalar c F D g, towerScalars_eq, wittScalar_X]

theorem sample_X (g : Hₛ n) (i : Fin (n+1)) (j : Fin ((rF) + D.e)) :
    sample c F D g (periodPolynomial c Dₙ (MvPolynomial.X (finProdFinEquiv (i,j)))) =
      AOmega.wittAction c b V (Fin.partialProd g i) (D.value c j) := by
  let x := periodPolynomial c Dₙ (MvPolynomial.X (finProdFinEquiv (i,j)))
  have e : ((iso₀).hom.app ⦋n⦌).hom x = x :=
    (congrArg (fun z => z.hom x) (periodBlockNerveIso_hom_app c D.q E φ ⦋n⦌)).trans
      (periodBlockAlgebraIso_hom_apply c D.q E φ ⦋n⦌ x)
  have h : blockHom c F D (n := n) x = generator c F D i j :=
    (congrArg ((comparison c F D).app ⦋n⦌).hom e).trans
      (evaluate_X c F D (periodEnvelope c D.q E φ ⦋n⦌) i j)
  refine (congrArg (periodMap q (Starred.point c b V g)) h).trans ?_
  exact generator_point c F D i j g

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
