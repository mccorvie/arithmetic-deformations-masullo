module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriod_Vertical
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Legs

/-!
# Changing both underlying presentations

Paper: Complete I.3.5.3.1, pp. 102–103. The identification of both commutative algebra vertices with the chosen complexes respects the actual geometric pullbacks.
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


private theorem transport_square {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A B U V : C} {x : A ⟶ B} {y : U ⟶ V} {f : A ⟶ U} {g : B ⟶ V}
    (h : x ≫ g = f ≫ y) : L.map x ≫ L.map g = L.map f ≫ L.map y := by
  rw [← L.map_comp, h, L.map_comp]

private theorem commute_marks {C : Type*} [Category* C]
    {U U' V V' A A' B B' : C} {p : U ⟶ V} {p' : U' ⟶ V'}
    {j : V ⟶ B} {j' : V' ⟶ B'} {k : A ⟶ B} {k' : A' ⟶ B'} [IsIso k] [IsIso k']
    {a : U ⟶ U'} {b : V ⟶ V'} {d : B ⟶ B'} {g : A ⟶ A'}
    (hp : a ≫ p' = p ≫ b) (hj : b ≫ j' = j ≫ d) (hk : k ≫ d = g ≫ k') :
    a ≫ p' ≫ j' ≫ inv k' = (p ≫ j ≫ inv k) ≫ g := by
  apply (cancel_mono k').mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hk,
    IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, hp, Category.assoc, hj]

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

open DerivedCategory NormalizedLimit Masullo.ADI.Scholze
open HomologicalComplex BEPeriods Levels BEDecalage.Residue
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ₀" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "e" => ComplexShape.embeddingUpNat
local notation "cmap" h:max => HomologicalComplex.extendMap (chartCochains c f F G s t h) e
local notation "ymap" h:max => CategoryTheory.Functor.map (etaComplex («R» := W₀) μ₀) (cmap h)
local notation "ϵ" => OperatorSingleton.forgetIso (RW)
local notation "forget₀" => AlgebraRoof.forget (RW)
local notation "pt" => FintypeCat.of (Fin 1)

local notation "nmap" r:max => HomologicalComplex.extendMap
  (normMap (nerveModulesMap (IntegralLift.envelopeMap c f F G r))) e

theorem sourceMark_natural (r : PreservesGenerators c f F G) :
    Q.map (nmap r) ≫ (sourceMark c G).hom = (sourceMark c F).hom ≫
      (forget₀).map ((Opr).map ((Rel).map (IntegralLift.envelopeMap c f F G r))) :=
  (OperatorOrdinal.cochainMark (Ainf c)).hom.naturality (IntegralLift.envelopeMap c f F G r)

theorem targetMark_natural (h : Carries c f F G s t) :
    (forget₀).map ((Opr).map (dividedMap c f F G s t h)) ≫ (targetMark c G t).hom =
      (targetMark c F s).hom ≫ Q.map (ymap h) := by
  have h₀ := (isIso_Q_map_iff_quasiIso _ _).mpr (powerPath_eta_quasiIso c F s)
  have h₁ := (isIso_Q_map_iff_quasiIso _ _).mpr (powerPath_eta_quasiIso c G t)
  have hd := transport_square Q (dividedPath_change c f F G s t h)
  have hk := transport_square Q (transport_square (etaComplex («R» := W₀) μ₀)
    (powerPath_change c f F G s t h))
  exact @commute_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ _ _ _ _ ((ϵ).hom.naturality (dividedMap c f F G s t h)) hd hk

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
