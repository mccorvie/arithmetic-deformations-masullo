module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriod_Coordinates
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Period

/-!
# Change of charts in the algebra-valued period family

Paper: Complete I.3.5.3.1, pp. 102–103. An integral morphism respecting the generator and unit lists acts on both sides of the period family before localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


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

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]


open DirectComparison.Refinement DirectComparison.Starred.Selection

local notation "Xₛ" => affineGeneric c E
local notation "Xₜ" => affineGeneric c E'
local notation "Sₛ" => analyticData Xₛ (affineGeneric_isLocallyNoetherianAnalytic c E)
local notation "Sₜ" => analyticData Xₜ (affineGeneric_isLocallyNoetherianAnalytic c E')
local notation "Iₛ" => integralPresheaf Sₛ (analyticPlus Xₛ)
local notation "Iₜ" => integralPresheaf Sₜ (analyticPlus Xₜ)
local notation "Zₛ" k:max => periodFibrePowers c F s k
local notation "Zₜ" k:max => periodFibrePowers c G t k
attribute [local instance] fibreSource fibreTarget
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Zₛ k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Zₜ k)))
local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ (analyticPlus Xₛ) q)
  (op (PowerPresentation.Z (Zₛ k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ (analyticPlus Xₜ) q)
  (op (PowerPresentation.Z (Zₜ k)))


attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₛ" k:max => WittVector q (PreTilt (Bₛ k : CommRingCat) q)
local notation "Tₜ" k:max => WittVector q (PreTilt (Bₜ k : CommRingCat) q)
local notation "μₛ" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V Qb) Mod₀)
local notation "μₜ" k:max => RingHom.comp (toPower c G t k) (algebraMap (QBase.V Qb) Mod₁)
local notation "xₜ" k:max => RingHom.comp (toPower c G t k)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


open Masullo.ADII.Scholze

local notation "j₀" => integralSlot (QBase.period c) F s
local notation "X₀" => normalizedTeich c b U
local notation "X₁" => normalizedTeich c b' V

local notation "P₁" => framePolynomial Qb G
local notation "π₀" => Functor.Elements.π (CategoryTheory.Functor.obj (qPoints Qb) (op E)) ⋙
  QTest.forget Qb ⋙ underAlgebras (QBase.P Qb)
variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
variable [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]
open IntegralLift

open Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "N₀" => smallNerve Qb E P₀
local notation "N₁" => smallNerve Qb E' P₁
local notation "PC₀" => coefficients (tests c F s)
local notation "PC₁" => coefficients (tests c G t)
local notation "μ" => BEPeriods.parameter c
local notation "Opr" => OperatorSingleton.realize (RW)

theorem weighted_square (r : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    (Rel).map (IntegralLift.envelopeMap c f F G r) ≫ Levels.evaluation c G t =
      Levels.evaluation c F s ≫ (Rel).map (nerveChange c f F G s t h) := by
  erw [Levels.evaluation, Levels.evaluation, ← Functor.map_comp, ← Functor.map_comp,
    period_algebra_square c f F G s t r h]
  rfl

/-- The commuting square is an actual morphism in the index category of the
algebra-valued transformation on positive diagrams. -/
@[expose] def inputMap (r : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    Levels.periodInput c F s ⟶ Levels.periodInput c G t :=
  ObjectProperty.homMk (Arrow.homMk ((Rel).map (IntegralLift.envelopeMap c f F G r))
    ((Rel).map (nerveChange c f F G s t h)) (weighted_square c f F G s t r h))

/-- The map of divided Witt algebras, independent of a change on the envelopes. -/
@[expose] def dividedMap (h : Carries c f F G s t) :
    Levels.codomain c F s ⟶ Levels.codomain c G t :=
  Levels.etaMap («R» := RW) μ (Levels.power_ready c F s) (Levels.power_ready c G t)
    ((Rel).map (nerveChange c f F G s t h))

theorem periodEdge_natural (r : PreservesGenerators c f F G) (h : Carries c f F G s t) :
    (Opr).map ((Rel).map (IntegralLift.envelopeMap c f F G r)) ≫ homMk (Levels.periodEdge c G t) =
      homMk (Levels.periodEdge c F s) ≫ (Opr).map (dividedMap c f F G s t h) := by
  erw [Levels.periodEdge_class, Levels.periodEdge_class]
  exact AlgebraRoof.natural_integral («R» := RW) μ (Levels.evaluation c F s) (Levels.evaluation c G t)
    _ _ (weighted_square c f F G s t r h).symm (Levels.power_positive c F s)
    (Levels.power_positive c G t) (Levels.power_ready c F s) (Levels.power_ready c G t)
    (Levels.toEnvelope_quasiIso c F s (FintypeCat.of (Fin 1)) ⟨0⟩)
    (Levels.toEnvelope_quasiIso c G t (FintypeCat.of (Fin 1)) ⟨0⟩)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
