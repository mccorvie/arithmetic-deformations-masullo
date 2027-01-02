module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Substitution

/-!
# Composition of the actual input squares

Paper: Complete I.3.5.3.1, pp. 102–103. Identity and composite laws for the diagram of evaluations before localization.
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

variable [d'' : SmallEnvelopes (.period c) E'' (framePolynomial (.period c) H)]
  [Fact ¬IsUnit (p.val : Completed c (coeff c H) (periodUnits c H v))]

theorem slotInputMap_id :
    slotInputMap c (𝟙 E) F F s s (IntegralImages.ident F) (Carries.refl c F s) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Arrow.hom_ext
  · exact (congrArg (Rel).map (slotMap_id c F)).trans ((Rel).map_id _)
  · exact (congrArg (Rel).map (nerveChange_id c F s)).trans ((Rel).map_id _)

theorem slotInputMap_comp (r : IntegralImages f F G) (r' : IntegralImages g G H)
    (h : Carries c f F G s t) (k : Carries c g G H t v) :
    slotInputMap c f F G s t r h ≫ slotInputMap c g G H t v r' k =
      slotInputMap c (f ≫ g) F H s v (IntegralImages.comp f g F G H r r')
        (Carries.trans c f g F G H s t v h k) := by
  apply ObjectProperty.hom_ext
  apply Arrow.hom_ext
  · exact ((Rel).map_comp (slotMap c f F G r) (slotMap c g G H r')).symm.trans
      (congrArg (Rel).map (slotMap_comp c f g F G H r r'))
  · exact ((Rel).map_comp (nerveChange c f F G s t h) (nerveChange c g G H t v k)).symm.trans
      (congrArg (Rel).map (nerveChange_comp c f g F G H s t v h k))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
