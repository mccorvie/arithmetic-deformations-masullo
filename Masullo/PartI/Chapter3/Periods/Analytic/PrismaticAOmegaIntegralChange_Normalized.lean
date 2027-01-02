module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Values
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Undivided
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ChartCochains

/-!
# Change of the normalized comparison

Paper: Complete I.3.5.3.1–2, pp. 102–104. The square holds for the actual maps on continuous cochains, before passing to a derived category or inverting any period.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


local notation "P₁" => framePolynomial Qb G
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
open scoped Simplicial
variable {m n : SimplexCategory}

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

local notation "N" => smallNerve Qb E P₀
local notation "N'" => smallNerve Qb E' P₁
local notation "T" => SmallEnvelopes.tests Qb E P₀
local notation "T'" => SmallEnvelopes.tests Qb E' P₁

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
attribute [local instance] periodNerve_nonunit
local notation "Chg" h:max => chartChange c f F G s t h
local notation "Proj" h:max => project c (Change.index (Chg h))
local notation "src" => (d.env m)
local notation "tgt" => (d'.env m)

open AlgebraicTopology NormalizedLimit Masullo.ADI.Scholze
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "M₀" => levelModules (N)
local notation "M₁" => levelModules (N')
local notation "e" => ComplexShape.embeddingUpNat
local notation "entry" i:max => nerveModulesMap (envelopeMap c f F G i)
local notation "CCmap" h:max => chartCochains c f F G s t h

attribute [local instance] scalarTopology scalarDiscrete

theorem evaluation_square_strict (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    (Alt).map (entry i) ≫ evaluationComplex c G t =
      evaluationComplex c F s ≫ CCmap h := by
  rw [chartCochains_eq]
  ext k : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => ?_)
  let a : (M₀).obj ⦋k⦌ := x
  let z : (M₁).obj ⦋k⦌ := ((envelopeMap c f F G i).app ⦋k⦌).hom a
  symm
  refine (Change.cochains_apply (Chg h) k (((evaluationComplex c F s).f k).hom a) g).trans ?_
  change (Chg h).witt ((show C(Fin k → Gₛ, (kummerRepresentation c b U).V) from
      ((evaluationComplex c F s).f k).hom a) ((Proj h) ∘ g)) =
    (show C(Fin k → Gₜ, (kummerRepresentation c b' V).V) from
      ((evaluationComplex c G t).f k).hom z) g
  erw [QInterval.evaluation_apply c F s k a, QInterval.evaluation_apply c G t k z]
  exact values_square c f F G s t (m := ⦋k⦌) i h x g

theorem normalized_square (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    normMap (entry i) ≫ inclusion (M₁) ≫ evaluationComplex c G t =
      (inclusion (M₀) ≫ evaluationComplex c F s) ≫ CCmap h := by
  erw [← Category.assoc, inclusion_natural, Category.assoc, evaluation_square_strict c f F G s t i h,
    Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
