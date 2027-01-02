module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Division
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Pairs

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Formal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameChange_Normalized

/-!
# Naturality in the derived category

Paper: Complete I.3.5.3.1–2, pp. 102–104. The same comparison, now viewed in derived modules in the universe of the q-site.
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

open DerivedCategory GlobalComparison
local notation "L" => liftComplex W₀
local notation "H" => largeModuleLEta W₀ μ
local notation "K" => continuousCochains c b U
local notation "K'" => continuousCochains c b' V

private theorem push_square {A B : Type*} [Category* A] [Category* B] (J : A ⥤ B)
    {X Y X' Y' : A} {a : X ⟶ Y} {b₀ : X' ⟶ Y'} {v : X ⟶ X'} {w : Y ⟶ Y'}
    (r : v ≫ b₀ = a ≫ w) : J.map v ≫ J.map b₀ = J.map a ≫ J.map w := by
  rw [← J.map_comp, r, J.map_comp]

private theorem vertical {D : Type*} [Category* D] {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : D}
    {v₁ : A₁ ⟶ B₁} {v₂ : B₁ ⟶ C₁} {v₃ : C₁ ⟶ D₁}
    {w₁ : A₂ ⟶ B₂} {w₂ : B₂ ⟶ C₂} {w₃ : C₂ ⟶ D₂}
    {a₀ : A₁ ⟶ A₂} {b₀ : B₁ ⟶ B₂} {g₀ : C₁ ⟶ C₂} {d₀ : D₁ ⟶ D₂}
    (ha : a₀ ≫ w₁ = v₁ ≫ b₀) (hb : b₀ ≫ w₂ = v₂ ≫ g₀)
    (hc : g₀ ≫ w₃ = v₃ ≫ d₀) :
    a₀ ≫ w₁ ≫ w₂ ≫ w₃ = (v₁ ≫ v₂ ≫ v₃) ≫ d₀ := by
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc b₀, hb,
    Category.assoc, hc, Category.assoc, Category.assoc]

theorem continuous_square (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    (qSections Qb).map f ≫ toContinuousEta c G t =
      toContinuousEta c F s ≫ (H).map ((L).map (CCmap h)) := by
  let J := (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory
  let a := HomologicalComplex.extendMap (CCmap h) e
  have g : liftNormalizedMap (envelopeMap c f F G i) ≫ J.map (Q.map (kummer c G t)) =
      J.map (Q.map (kummer c F s)) ≫ J.map (Q.map ((etaComplex μ).map a)) :=
    push_square J (push_square Q (kummer_square c f F G s t i h))
  exact vertical (source_square c f F G i) g (raisePair_natural μ a)

open DirectComparison PullbackClosure FormalLeg.PushComposition
local notation "D" => smoothModel c E
local notation "D'" => smoothModel c E'
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "basePull" => formalSections_pullback c (D') (D)
  (smoothModelMap c f) (smoothModelMap_over c f)

/-- Integral naturality for changes of coordinates that carry the generators.
The source and target use the actual formal pullback and the actual q-site map. -/
theorem integral_change (i : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    (qSections Qb).map f ≫ toFormal c G t = toFormal c F s ≫ basePull :=
  vertical (continuous_square c f F G s t i h)
    (push_square (η) (periodCechToModel_change c f F G s t h)) (FrameMap.formal_change c f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
