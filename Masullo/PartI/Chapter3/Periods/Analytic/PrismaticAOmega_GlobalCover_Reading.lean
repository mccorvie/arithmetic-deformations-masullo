module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Tuples
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePresentation

/-!
# From the actual formal complex to its presentation

Paper: Complete I.3.5.3.2, pp. 103–104. Relate the presentation by décalage to the
prescribed formal complex on the diagram of supports, including compatibility with pullback.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "ind" z:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ V) z)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "y" => Charts.opens B E

local notation "P" W:max => Functor.obj (RνFormal R₀ (QIntegralModel.atlas W))
  (formalPeriodComplex c (QIntegralModel.atlas W))
local notation "Z" W:max => formalZariski (QIntegralModel.a W)
local notation "O" W:max => AΩ_formal c (QIntegralModel.atlas W)

/-- Sections on the formal opens, before scalar restriction. -/
@[expose] def atRows : DerivedCategory (I ⥤ V) :=
  (sectionsOn R₀ (Z D) x).obj (O D)

/-- The specified coefficient presentation applied on all opens. -/
@[expose] def reading : atRows A D ≅ Ambient.etaRows c D.atlas x :=
  (sectionsOn R₀ (Z D) x).mapIso ((LηIso R₀ μ (Z D)).app (P D))

variable (k : J ⥤ I) (v : E.Z ⟶ D.Z)

/-- The map that occurs in the definition of the prescribed formal pullback. -/
@[expose] def rowsAcross (ha : v ≫ D.a = E.a) (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    (ind k).obj (atRows A D) ⟶ atRows B E :=
  refineRows R₀ (Z D) k x (k ⋙ x) (𝟙 _) (O D) ≫
    PointwiseEta.sectionsAcross (Z D) (Z E) (formalOpenMap v ha) (k ⋙ x) y l
      (((formalPullAdjunction R₀ v ha).homEquiv _ _) (AΩ_formal_pullback c E.atlas D.atlas v ha))

theorem reading_change (ha : v ≫ D.a = E.a) (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    rowsAcross A D B E k v ha l ≫ (reading B E).hom =
      (ind k).map (reading A D).hom ≫ etaChange A D B E k v ha l := by
  have g := decalage_rows (Z D) (Z E) R₀ μ (formalOpenMap v ha) k x y l
    (formalBeforeEta c E.atlas D.atlas v ha)
  have r := formalBeforeEta_adj c E.atlas D.atlas v ha
  unfold rowsAcross
  erw [formalPullAdjunction_eq] at r ⊢
  erw [r] at g
  exact g

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
