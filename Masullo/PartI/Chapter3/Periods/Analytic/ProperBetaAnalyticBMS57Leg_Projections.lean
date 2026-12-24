module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Formal

/-!
# Projections out of the derived inverse limit of analytic constants

Derive the natural transformations from limit to evaluation in the abelian
category of towers. This also gives compatibility with every reduction and
with morphisms of models on the actual tower of derived sections.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open CategoryTheory.Limits DerivedCategory.Plus Opposite ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale TauCeti
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex

local notation "Mod₁(" A ")" => (ModuleCat A : Type 2)
local notation "Ev(" A "," k ")" => Functor.obj (evaluation ℕᵒᵖ Mod₁(A)) (op k)

section Derived

variable (A : Type 1) [CommRing A]

local instance limAdditive : (lim : (ℕᵒᵖ ⥤ Mod₁(A)) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Projection to stage k as a transformation of functors on towers. -/
@[expose] def project (k : ℕ) :
    (lim : (ℕᵒᵖ ⥤ Mod₁(A)) ⥤ _) ⟶ Ev(A,k) where
  app X := limit.π X (op k)
  naturality _ _ φ := limMap_π φ (op k)

/-- Reduction to the preceding stage. -/
@[expose] def transition (k : ℕ) : Ev(A,k+1) ⟶ Ev(A,k) :=
  (evaluation ℕᵒᵖ Mod₁(A)).map (homOfLE (Nat.le_succ k)).op

/-- The derived projection. -/
@[expose] def derivedProject (k : ℕ) :
    RlimModules A ⟶ (Ev(A,k)).rightDerivedFunctorPlus :=
  (project A k).rightDerivedFunctorPlus

theorem derivedProject_reduce (k : ℕ) :
    derivedProject A (k+1) ≫ (transition A k).rightDerivedFunctorPlus = derivedProject A k := by
  have ht : project A (k+1) ≫ transition A k = project A k := by
    ext X : 2
    exact limit.w X (homOfLE (Nat.le_succ k)).op
  exact (NatTrans.rightDerivedFunctorPlus_comp (project A (k+1)) (transition A k)).symm.trans
    (congrArg NatTrans.rightDerivedFunctorPlus ht)

end Derived

section Rigid

variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b)

local notation "S" => ProEtale.analyticData E.rigid (rigid_analytic E)
local notation "S'" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "Coh(" i ")" => ι ⋙ H₁(Rₚ,i) ⋙ lower p

/-- The actual tower before applying the derived inverse limit. -/
@[expose] def sectionsTower : DerivedCategory.Plus (ℕᵒᵖ ⥤ Mod₁(Rₚ)) :=
  letI := finiteLimits (rigid_analytic D)
  (derivedSections (levelwise (global S' Rₚ))).obj (constantTower S' p.val)

/-- The cohomology of the kth derived evaluation. -/
@[expose] def stage (i : ℤ) (k : ℕ) : Mod₁(ℤ_[p.val]) :=
  (Coh(i)).obj ((Ev(Rₚ,k)).rightDerivedFunctorPlus.obj (sectionsTower d D))

/-- Paper: BMS Theorem 5.7. Project the cohomology of the actual
`ConstantsAssembly.etaleLimit` to its kth level. -/
@[expose] def projection (i : ℤ) (k : ℕ) : analyticH d D i ⟶ stage d D i k :=
  (Coh(i)).map ((derivedProject Rₚ k).app (sectionsTower d D))

/-- Reduce the coefficients in the derived evaluation. -/
@[expose] def stageReduce (i : ℤ) (k : ℕ) : stage d D i (k+1) ⟶ stage d D i k :=
  (Coh(i)).map ((transition Rₚ k).rightDerivedFunctorPlus.app (sectionsTower d D))

theorem projection_reduce (i : ℤ) (k : ℕ) :
    projection d D i (k+1) ≫ stageReduce d D i k = projection d D i k := by
  exact ((Coh(i)).map_comp _ _).symm.trans (congrArg (Coh(i)).map
    (congr_app (derivedProject_reduce Rₚ k) (sectionsTower d D)))

variable [IsProper b] (f : Y ⟶ Z)
local notation "m" hf:max => (D.map E Side.formal f hf : D.rigid ⟶ E.rigid)
local notation "u" hf:max => baseChange (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic D)

/-- The map used in the definition of the derived pullback, before taking limits. -/
@[expose] def sectionsTowerPull (hf : f ≫ b = a) : sectionsTower d E ⟶ sectionsTower d D := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have := chartContinuous (X := E.rigid) (Y := D.rigid) (m hf) (rigid_analytic E) (rigid_analytic D)
  have := baseChange_preservesFiniteLimits (X := E.rigid) (Y := D.rigid) (m hf)
    (rigid_analytic E) (rigid_analytic D)
  have := flat_of_preservesFiniteLimits (u hf)
  exact etalePull S S' (u hf) p.val (terminalMap (cyclo d) D E f hf)

/-- Pull back the derived evaluation along a model morphism. -/
@[expose] def stagePull (hf : f ≫ b = a) (i : ℤ) (k : ℕ) : stage d E i k ⟶ stage d D i k :=
  (Coh(i)).map ((Ev(Rₚ,k)).rightDerivedFunctorPlus.map (sectionsTowerPull d D E f hf))

theorem projection_natural (hf : f ≫ b = a) (i : ℤ) (k : ℕ) :
    analyticMap d D E f hf i ≫ projection d D i k =
      projection d E i k ≫ stagePull d D E f hf i k := by
  exact ((Coh(i)).map_comp _ _).symm.trans
    ((congrArg (Coh(i)).map ((derivedProject Rₚ k).naturality (sectionsTowerPull d D E f hf))).trans
      ((Coh(i)).map_comp _ _))

end Rigid

end Masullo.Complete.BettiLattices.ProperBetaBMS57
