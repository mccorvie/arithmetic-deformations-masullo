module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Tuples
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAnalyticTop

/-!
# The analytic comparison at a whole chart

Paper: Complete I.3.5.3.2, pp. 103–104. Compose the analytic Čech augmentation with pullback
to the smooth affine model. The resulting map includes the completion of Witt coefficients.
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
local notation "x" => Charts.opens A D
local notation "R" => rigid c (QIntegralModel.atlas D)
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "e" => ComplexShape.embeddingUpNat
local notation "F" => family A D
local notation "H" => resolve c R
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory
local notation "a" => bases A D

variable (i : I)
local notation "d" => Opposite.unop (Functor.obj (Family.choose I) i)
local notation "Col" => Family.column F i
local notation "cv" => Prod.snd (Family.cover F t a)
local notation "proj" => CechCovering.proj cv d
local notation "L" => Factor.rings.obj (Functor.obj s i)
local notation "Fr" => Factor.frames (Functor.obj s i)
local notation "W" => PrincipalCech.wittModule c L

private theorem transport_paste {C : Type*} [Category* C]
    {b₀ b₁ b₂ b₃ b₄ b₅ b₆ : C} {u₁ : b₀ ⟶ b₁} {u₂ : b₁ ⟶ b₂}
    {u₃ : b₂ ⟶ b₆} {v₁ : b₀ ⟶ b₃} {v₂ : b₃ ⟶ b₄} {v₃ : b₄ ⟶ b₂}
    {w₁ : b₄ ⟶ b₅} {w₂ : b₅ ⟶ b₆}
    (h : u₁ ≫ u₂ = v₁ ≫ v₂ ≫ v₃) (g : v₃ ≫ u₃ = w₁ ≫ w₂) :
    (v₁ ≫ v₂ ≫ w₁) ≫ w₂ = u₁ ≫ u₂ ≫ u₃ := by
  rw [Category.assoc, Category.assoc, ← g, ← Category.assoc u₁, h, Category.assoc, Category.assoc]

/-- The augmented map at a terminal column, transported to the smooth model
by the restriction of the given integral model. -/
theorem augmentation_point (ht : IsTerminal ((t).obj i).unop) :
    Family.topAugmentation F t a H i ht ≫ (A.chart i).periodChange D =
      Q.map (HomologicalComplex.extendMap (Col).toWitt e) ≫
        PeriodCech.cechToSections c Fr ⊥ R₀ W ≫ completeToModel c L := by
  have h := Column.ordinary_change Col H proj ((cv).nerve d).power
    (Ordinary.cover_faces d cv) (Ordinary.covers_top d cv ht)
  exact transport_paste h ((A.chart i).change_completion D)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
