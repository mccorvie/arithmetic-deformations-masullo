module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Models
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Comparison

/-!
# Proper realization and degree-zero normalization

The finite comparison supplies the integral realization. On ordinary global
sections the comparison is the usual pullback along the proper generic
isomorphism, evaluated at the generator of the constant integers.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage
open scoped NormedField Valued TensorProduct

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "Tₚ" => Localization.Away d.μ
local notation "Ab₁" => (AddCommGrpCat : Type 2)

/-- Paper: Complete I.3.5.3.2, p. 103. The integral realization obtained
from the finite comparison and the derived limit projections. -/
@[expose] def unconditionalRealization : Realization d :=
  realization d (finiteComparison d)

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
  {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)

section Localized

local instance padicFiniteComparison : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra
local instance laurentFiniteComparison : Algebra L(N) Tₚ := d.toTp.toAlgebra
local notation "TpE(" g "," n ")" => Tₚ ⊗[ℤ_[p.val]] etaleCohomology p g n
local notation "TpV(" g "," n ")" => Tₚ ⊗[L(N)] VY g n

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Localized comparison on the
étale side with the finite and integral realizations supplied. -/
@[expose] def unconditionalEtaleToFormal (h : IsProper g) (n : ℕ) :
    TpE(g,n) ≃ₗ[Tₚ] formalH d g s h n :=
  etaleToFormalLocalized d g s (unconditionalRealization d) h n

theorem unconditionalEtaleToFormal_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpE(Y.hom,n)) :
    unconditionalEtaleToFormal d X.hom u hX n ((IntegralEtale.etalePullback p n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (unconditionalEtaleToFormal d Y.hom v hY n x) :=
  etaleToFormalLocalized_natural d u v (unconditionalRealization d) hX hY f n x

open EtaleComparison Masullo.ADI.Scholze
variable (e : Embeddings p)

/-- Paper: Complete I.3.5.3.2–3, pp. 103–105. Betti comparison for the
chosen embeddings, using the integral realization above. -/
@[expose] def unconditionalBettiToFormal (h : IsProper g) (n : ℕ) :
    TpV(g,n) ≃ₗ[Tₚ] formalH d g s h n :=
  bettiToFormal d g s (unconditionalRealization d) e h n

theorem unconditionalBettiToFormal_natural (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (n : ℕ) (x : TpV(Y.hom,n)) :
    unconditionalBettiToFormal d X.hom u e hX n ((fBStar n f).baseChange Tₚ x) =
      formalPull d u v hX hY f n (unconditionalBettiToFormal d Y.hom v e hY n x) :=
  bettiToFormal_natural d u v (unconditionalRealization d) e hX hY f n x

end Localized

namespace FiniteStage.Chart

variable {V W : TauCeti.AdicSpace.{0}} (A : Chart V) (B : Chart W)
  (f : W ⟶ V) (Z : Ab₁)

local notation "Cst(" A ")" => Functor.obj (constantSheaf (Chart.J A) Ab₁) Z
local notation "Sec(" A ")" =>
  Functor.obj (Functor.obj (sheafSections (Chart.J A) Ab₁) (op (Chart.T A))) Cst(A)

/-- Degree-zero étale cohomology evaluated at one on the terminal object. -/
def readZero : ((siteH A.J 0).obj Z : AddCommGrpCat.{2}) ≃+ (Sec(A) : Ab₁) :=
  Ext.addEquiv₀.trans (evaluate A.J A.terminal Cst(A))

/-- Ordinary pullback of a section of a constant sheaf. Take its image
under the adjoint of the constant sheaf isomorphism and restrict to the base. -/
@[expose] def pullSection (x : (Sec(A) : Ab₁)) : (Sec(B) : Ab₁) :=
  have := finiteLimits A.analytic
  have := A.continuous B f
  have := baseChange_preservesFiniteLimits f A.analytic B.analytic
  let U := baseChange f B.analytic
  let a := (A.terminal.isTerminalObj U _).from B.T
  let g := (U.sheafAdjunctionContinuous Ab₁ A.J B.J).homEquiv _ _
    ((constantIso A.J B.J U A.terminal B.terminal).hom.app Z)
  (Cst(B)).obj.map a.op (g.hom.app (op A.T) x)

theorem readZero_pull (x : (Sec(A) : Ab₁)) :
    B.readZero Z ((A.pull B f 0).app Z ((A.readZero Z).symm x)) = A.pullSection B f Z x := by
  have := finiteLimits A.analytic
  have := A.continuous B f
  have := baseChange_preservesFiniteLimits f A.analytic B.analytic
  let U := baseChange f B.analytic
  let a := (A.terminal.isTerminalObj U _).from B.T
  let g := (U.sheafAdjunctionContinuous Ab₁ A.J B.J).homEquiv _ _
    ((constantIso A.J B.J U A.terminal B.terminal).hom.app Z)
  have h := evaluate_pull A.J B.J A.terminal B.terminal U
    ((evaluate A.J A.terminal Cst(A)).symm x) g a
  dsimp only [g] at h
  rw [Equiv.symm_apply_apply, AddEquiv.apply_symm_apply] at h
  change B.readZero Z ((ProperBeta.siteMap A.J B.J U A.terminal B.terminal 0).app Z
    (Ext.mk₀.{2} ((evaluate A.J A.terminal Cst(A)).symm x))) = _
  rw [ProperBeta.siteMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  change evaluate B.J B.terminal Cst(B) (Ext.addEquiv₀ (Ext.addEquiv₀.symm _)) = _
  rw [AddEquiv.apply_symm_apply]
  exact h

end FiniteStage.Chart


section Zero

local notation "D" => model d g s
local notation "A" => rigidChart d D
local notation "B₀" => genericChart d D
local notation "S₀" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "Sec₀(" k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J A) Ab₁) (op (Chart.T A)))
  (Functor.obj (constantSheaf (Chart.J A) Ab₁) (coefficients p k))

/-- Include ordinary global sections in degree zero by the augmentation
of the rigid tower's resolution. -/
@[expose] def stageSection (k : ℕ) (x : (Sec₀(k) : Ab₁)) : stage d D 0 k :=
  letI := finiteLimits (rigid_analytic D)
  sectionClass S₀ p.val (InjectiveResolution.of (constantTower S₀ p.val)) k x

private theorem rigidLevel_section (k : ℕ) (x : (Sec₀(k) : Ab₁)) :
    rigidLevel d D k 0 (stageSection d g s k x) =
      ((A).readZero (coefficients p k)).symm x := by
  let := finiteLimits (rigid_analytic D)
  exact towerEquiv_sectionClass S₀ p.val (InjectiveResolution.of (constantTower S₀ p.val)) k x

/-- Every degree-zero class comes from a unique ordinary section. -/
theorem stageSection_bijective (k : ℕ) : Function.Bijective (stageSection d g s k) := by
  constructor
  · intro x y h
    apply ((A).readZero (coefficients p k)).symm.injective
    rw [← rigidLevel_section, ← rigidLevel_section, h]
  · intro y
    refine ⟨(A).readZero (coefficients p k) (rigidLevel d D k 0 y), ?_⟩
    apply (rigidLevel d D k 0).injective
    rw [rigidLevel_section]
    exact ((A).readZero (coefficients p k)).symm_apply_apply _

/-- At degree zero the finite comparison is ordinary pullback of global
sections along the inverse proper generic isomorphism, evaluated at one. -/
theorem finiteComparison_zero (h : IsProper g) (k : ℕ) (x : (Sec₀(k) : Ab₁)) :
    letI := properStructure d g h
    (B₀).readZero (coefficients p k)
      ((finiteComparison d).atLevel g s h k 0 (stageSection d g s k x)) =
    (A).pullSection B₀ (ModelCover.properGenericIso D).inv (coefficients p k) x := by
  have := properStructure d g h
  rw [finiteComparison_apply, rigidLevel_section]
  exact (A).readZero_pull B₀ (ModelCover.properGenericIso D).inv (coefficients p k) x

/-- Test a projection of the integral étale comparison in degree zero
using only the values of ordinary sections on the generic cover. -/
theorem projection_etaleToIntegral_zero_iff (h : IsProper g) (k : ℕ)
    (y : etaleCohomology p g 0) (x : (Sec₀(k) : Ab₁)) :
    letI := properStructure d g h
    projection d D 0 k (etaleToIntegral d g s (unconditionalRealization d) h 0 y) =
        stageSection d g s k x ↔
      (B₀).readZero (coefficients p k) (finiteMap d g s k 0 (actualPi p g 0 k y)) =
        (A).pullSection B₀ (ModelCover.properGenericIso D).inv (coefficients p k) x := by
  have := properStructure d g h
  rw [← finiteComparison_zero d g s h k x,
    ← projection_etaleToIntegral d g s (finiteComparison d) h 0 k y]
  constructor
  · intro w
    exact congrArg ((B₀).readZero (coefficients p k))
      (congrArg ((finiteComparison d).atLevel g s h k 0) w)
  · intro w
    exact ((finiteComparison d).atLevel g s h k 0).injective
      (((B₀).readZero (coefficients p k)).injective w)

end Zero

end Masullo.Complete.BettiLattices.ProperBetaBMS57
