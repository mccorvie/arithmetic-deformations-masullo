module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_LimitSquare
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Base
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Model

/-!
# The naturality square for proper model morphisms
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open DerivedCategory.Plus
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers levelLex levelRex

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z)

local notation "m" hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "S" => ProEtale.analyticData E.rigid (rigid_analytic E)
local notation "S'" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "u" hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic D)
local notation "v" hf:max => (proChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D) :
  ObjectProperty.FullSubcategory (objects S) ⥤ ObjectProperty.FullSubcategory (objects S'))
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "R" => (ULift ℤ_[l.val] : Type 1)

local notation "α" hf:max => tiltedChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E)
  (rigid_analytic D) l.val

local notation "β" hf:max => νChange (X := E.rigid) (Y := D.rigid) (m hf)
  (rigid_analytic E) (rigid_analytic D)
local notation "F" => analyticTilted (rigid_analytic E) l.val
local notation "F'" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars E) (rigid_analytic E)
local notation "a'" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "J" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "J'" => ProEtale.analyticTopology D.rigid (rigid_analytic D)

/-- The canonical arrow to the pullback of the terminal étale chart. -/
def terminalMap (hf : f ≫ q = p) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    (⊤_ (AnalyticEtale D.rigid)) ⟶ (u hf).obj (⊤_ (AnalyticEtale E.rigid)) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m hf)
    (rigid_analytic E) (rigid_analytic D)
  exact (IsTerminal.isTerminalObj (u hf) _ terminalIsTerminal).from _

/-- Contravariance of the derived étale limit under a proper model map. -/
@[expose] def etalePullback (hf : f ≫ q = p) : etaleLimit c E ⟶ etaleLimit c D := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := chartContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m hf)
    (rigid_analytic E) (rigid_analytic D)
  have := flat_of_preservesFiniteLimits (u hf)
  exact ι.map ((RlimModules R).map
    (etalePull S S' (u hf) l.val (terminalMap c D E f hf)))

/-- Specialize the square to the two analytic fibres. The associated
map on Witt cohomology is induced by the specified morphism of towers. -/
@[expose] def modelSquare (hf : f ≫ q = p) :
    { g : wittLimit c E ⟶ wittLimit c D //
      (extendConstants c).map (etalePullback c D E f hf) ≫ limitComparison c D =
        limitComparison c E ≫ g } := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := chartContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m hf)
    (rigid_analytic E) (rigid_analytic D)
  have := flat_of_preservesFiniteLimits (u hf)
  have hp := proChangeContinuous (X := E.rigid) (Y := D.rigid) (m hf)
    (rigid_analytic E) (rigid_analytic D)
  have hc : (v hf).IsContinuous (ProEtaleSite S) (ProEtaleSite S') := hp
  have hk : Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite S) (v hf) :=
    proPullbacks (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  exact @limitSquare _ _ _ _ _ _ S S' (u hf) inferInstance (v hf) hc (β hf)
    l.val inferInstance A _ F F' a a' (modelWittBase c E) (modelWittBase c D)
    (α hf).hom (terminalMap c D E f hf) hk (periodFlatInt c) inferInstance
    (liftedScalars c) (liftedScalars_flat c) (wittCompatible c D E f hf)

/-- The map on the derived Witt limit given by the pullback on tilt
sections with its compatible period action. -/
@[expose] def wittPullback (hf : f ≫ q = p) : wittLimit c E ⟶ wittLimit c D :=
  (modelSquare c D E f hf).val

theorem limitComparison_naturality (hf : f ≫ q = p) :
    (extendConstants c).map (etalePullback c D E f hf) ≫ limitComparison c D =
      limitComparison c E ≫ wittPullback c D E f hf :=
  (modelSquare c D E f hf).property

/-- Pull back on the completed period cohomology by computing it via
the compatible projections to the truncated Witt sheaves. -/
@[expose] def genericPullback (hf : f ≫ q = p) :
    (RΓ J A).obj (formalPeriodComplex c E) ⟶ (RΓ J' A).obj (formalPeriodComplex c D) :=
  (targetIso c E).inv ≫ wittPullback c D E f hf ≫ (targetIso c D).hom

/-- Paper: BMS Theorem 5.7, p. 47. The comparison is natural in the
proper model morphism, before assuming anything about its cone. -/
theorem canonicalArrow_naturality (hf : f ≫ q = p) :
    (extendConstants c).map (etalePullback c D E f hf) ≫ canonicalArrow c D =
      canonicalArrow c E ≫ genericPullback c D E f hf := by
  unfold canonicalArrow genericPullback
  rw [← Category.assoc, limitComparison_naturality, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
