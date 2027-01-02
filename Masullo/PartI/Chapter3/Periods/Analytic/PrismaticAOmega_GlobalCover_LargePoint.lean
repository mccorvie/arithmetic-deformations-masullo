module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_RaisedPoint
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeEtaColumn
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTransferTop

/-!
# The top component over the enlarged scalar ring

Paper: Complete I.3.5.3.2, pp. 103–104. Compute the terminal component of the comparison
over the enlarged coefficient ring, before restriction of scalars.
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
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "N" => ν_formal (QIntegralModel.atlas D)

open CoverRows DerivedCech FixedCech AtlasOpens
local notation "F" => family A D
local notation "t" => (x ⋙ Functor.op N)
attribute [local instance] uliftCategory
local notation "a" => bases A D
local notation "J₀" => ProEtale.analyticTopology (ModelCover.rigid (QIntegralModel.atlas D))
  (rigid_analytic (QIntegralModel.atlas D))

variable (i : I)

local notation "T₀" => (s ⋙ raisedFactors c)
local notation "ev" => Functor.obj (CategoryTheory.evaluation I V) i
local notation "E₀" => Functor.mapDerivedCategory ev
local notation "h₀" => Marked.coverCriterion c

open Masullo.ADI.Scholze
local notation "Z" => formalZariski (QIntegralModel.a D)
local notation "P" => formalPeriodComplex c (QIntegralModel.atlas D)
local notation "O" => AΩ_formal c (QIntegralModel.atlas D)
local notation "C₀" => (T₀ ⋙ etaComplex μ)
local notation "ν" => moduleLEta μ
local notation "η" => derived μ I
local notation "U" => Functor.obj (RνFormal R₀ (QIntegralModel.atlas D)) P

private theorem mapAssembly {B C : Type*} [Category* B] [Category* C] (G : B ⥤ C)
    {b₀ b₁ b₂ : B} {c₀ c₁ c₂ : C} (f₀ : c₀ ⟶ G.obj b₀) (m : b₀ ⟶ b₁) (n : b₁ ⟶ b₂)
    (f₁ : G.obj b₂ ⟶ c₁) (f₂ : c₁ ⟶ c₂) :
    (f₀ ≫ G.map m ≫ G.map n ≫ f₁) ≫ f₂ = f₀ ≫ G.map (m ≫ n) ≫ f₁ ≫ f₂ := by
  rw [G.map_comp]
  simp only [Category.assoc]

theorem large_factor :
    (largeComparison A D).hom =
      (onStrict μ T₀).inv ≫ (η).map (raisedAnalytic A D) ≫
        (Ambient.transfer c D.atlas x ≫ (reading A D).inv) := by
  exact mapAssembly (η) (onStrict μ T₀).inv (Family.raisedToRaw F h₀).hom (analytic A D)
    (Ambient.transfer c D.atlas x) (reading A D).inv

/-- The period map between the two sets of global sections, before restriction of scalars. -/
@[expose] def topTransfer {z : FormalOpens (formalSpace D.a)} (hs : IsTerminal z) :
    (ν).obj ((RΓ J₀ R₀).obj P) ⟶ (RΓ Z R₀).obj O :=
  (ν).map ((sectionsPush Z J₀ R₀ N).hom.app P) ≫
    (GlobalComparison.etaSections Z R₀ μ hs).app U

/-- The evaluated analytic component on the given global cover. -/
@[expose] def integralPoint (ht : IsTerminal ((t).obj i).unop) :
    Q.obj ((raisedFactors c).obj (s.obj i)) ⟶ (RΓ J₀ R₀).obj P :=
  (collectQEval T₀ i).inv ≫ (E₀).map (raisedAnalytic A D) ≫ (atTop J₀ R₀ t i ht).hom.app P

theorem large_point (hs : IsTerminal ((x).obj i).unop) (ht : IsTerminal ((t).obj i).unop) :
    (collectQEval C₀ i).inv ≫ (E₀).map (largeComparison A D).hom ≫
      (atTop Z R₀ x i hs).hom.app O =
    (moduleLEtaFactors μ).inv.app ((T₀).obj i) ≫
      (ν).map (integralPoint A D i ht) ≫ topTransfer D hs := by
  rw [large_factor]
  exact eta_column μ T₀ i (raisedAnalytic A D)
    (Ambient.transfer c D.atlas x ≫ (reading A D).inv)
    ((atTop J₀ R₀ t i ht).hom.app P) ((atTop Z R₀ x i hs).hom.app O)
    (topTransfer D hs) (transfer_terminal Z J₀ R₀ N x i μ hs ht P)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
