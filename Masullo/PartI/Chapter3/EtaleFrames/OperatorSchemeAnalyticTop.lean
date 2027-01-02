module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeBases
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAtTop
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeWittCech

/-!
# The analytic component evaluated at a terminal open

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluate the simultaneous analytic comparison on a
column whose analytic base is terminal. The result factors through the ordinary Čech map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple AtlasOpens PointwiseEta
attribute [local instance] uliftCategory
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S : Space c} {s : I ⥤ Factor} {t : J ⥤ Factor}
local notation "Site" B:max => AnalyticProEtale (Space.space B) (Space.analytic B)
local notation "Top" B:max => ProEtale.analyticTopology (Space.space B) (Space.analytic B)
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "alt" => AlgebraicTopology.alternatingCofaceMapComplex V

namespace Family
variable {c} (A : Family c R s)

open Masullo.Complete.EInfinity
open AlgebraicTopology
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V
local notation "K" => (alt ⋙ extZ)

variable (x : I ⥤ (Site R)ᵒᵖ)
  (a : ∀ i, (x.obj i).unop ≅ (A.column i).analyticProObject)
local notation "A₀" => (ULift (Ainf c) : Type 1)
variable (H : Resolution c R)
variable (i : I)
local notation "ev" => Functor.obj (CategoryTheory.evaluation I V) i
local notation "d" => Opposite.unop (Functor.obj (choose I) i)
local notation "X₀" => Family.column A i
local notation "N₀" => Column.chartNerve X₀
local notation "M₀" => analyticPeriodModule c (Space.scalars R) (Space.analytic R)
local notation "cv" => Prod.snd (cover A x a)
local notation "proj" => CechCovering.proj cv d
local notation "J₀" => Top R

/-- Cochains and the augmentation on the site of the ambient space. -/
@[expose] def topAugmentation (ht : IsTerminal (x.obj i).unop) :
    Q.obj ((ambientComplexes A).obj i) ⟶ (RΓ J₀ A₀).obj (period c R) :=
  Q.map ((K).map (Functor.whiskerLeft (N₀).rightOp H.comparison)) ≫
    fromCech (N₀).rightOp proj J₀ A₀ ((cv).nerve d).power
      (Ordinary.cover_faces d cv) (Ordinary.covers_top d cv ht) M₀ ≫
    (RΓ J₀ A₀).map (FixedCech.completionUnit J₀ A₀ p.val M₀)

private theorem through_top {B : Type*} [Category* B] {P Q₁ R₁ Y Z₁ L₁ L₂ : B}
    {b₁ : P ⟶ Q₁} {b₂ : Q₁ ⟶ R₁} {u : R₁ ⟶ Y} (e : Z₁ ≅ Y)
    {s₁ : P ⟶ L₁} {s₂ : L₁ ⟶ L₂} {s₃ : L₂ ⟶ Z₁}
    (h : b₁ ≫ b₂ ≫ u = s₁ ≫ s₂ ≫ s₃ ≫ e.hom) :
    b₁ ≫ b₂ ≫ u ≫ e.inv = s₁ ≫ s₂ ≫ s₃ := by
  rw [← Category.assoc b₂, ← Category.assoc, h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Evaluate the actual map of the selected family before applying décalage. -/
theorem analytic_top (ht : IsTerminal (x.obj i).unop) :
    (collectQEval (ambientComplexes A) i).inv ≫
      (D ev).map ((rawPresentation A).hom ≫ analytic A x a H) ≫
      (atTop J₀ A₀ x i ht).hom.app (period c R) = topAugmentation A x a H i ht := by
  have h := Ordinary.picked_map (Resolution.periodModel c H) (cover A x a).1 cv
    M₀ H.rep H.comparison (choose I) i ht
  erw [atTop_hom, topAugmentation, ← H.unit]
  exact through_top ((terminalProjection J₀ A₀ ht).app (period c R)) h

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
