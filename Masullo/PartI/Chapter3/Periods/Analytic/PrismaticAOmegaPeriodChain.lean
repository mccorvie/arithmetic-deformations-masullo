module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodSpecialization

/-!
# The chain map underlying the finite period comparison

Paper: Complete, I.3.5.3.1, p. 102. The two ordinary extensions of
scalars followed by the map into the completed period blocks.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.ToricNerve

open CategoryTheory Limits ModuleCat
open _root_.Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace BlockEvaluation

open Masullo.Foundations.PrismaticSite

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

attribute [local instance] blockEvalNonunit blockEvalComplete

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "PI" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "b" => toPadicTaylor p.val
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Kb" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars b) (ComplexShape.up ℕ)
local notation "Kβ" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars β) (ComplexShape.up ℕ)
local notation "QW" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat W)) DerivedCategory.Q
local notation "Qh" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh)) DerivedCategory.Q

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}
variable (q : Equations U)
local notation "N" => normalize (finiteCech U)
local notation "D(" n ")" => Functor.obj (cech q) (SimplexCategory.mk n)

/-- The chain map after successive ordinary scalar extensions. -/
@[expose] def chain :
    (Kβ).obj ((Kb).obj N) ⟶ (periodCochains p c.C c.ε c.roots).obj (cech q) :=
  (Kβ).map (toPrime p q) ≫
    (NatTrans.mapHomologicalComplex (unit PI) (ComplexShape.up ℕ)).app
      ((Kβ).obj ((primeCochains p).obj (cech q))) ≫
    (normalizedComparison p c.C c.ε c.roots).hom.app (cech q)

/-- Formula for an arbitrary normalized coefficient, in every degree. -/
theorem chain_val (n : ℕ) (x : normalizedTerm (finiteCech U) n) :
    (((chain c q).f n) (((extendRestrictScalarsAdj β).unit.app
      (((Kb).obj N).X n)).hom (((extendRestrictScalarsAdj b).unit.app ((N).X n)).hom x))).val =
      specialize c D(n) x.val := by
  have hN := ConcreteCategory.congr_hom
    (normalizedComparison_inclusion p c.C c.ε c.roots (cech q) n)
  have hT := toPrime_val (p := p) q n x
  unfold chain
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (hN _).trans ?_
  erw [ConcreteCategory.comp_apply, comparison_hom_app]
  refine Eq.trans (congrArg (ConcreteCategory.hom (component p c.C c.ε c.roots D(n)).hom) ?_)
    ((component_tmul p c.C c.ε c.roots D(n) 1 _).trans (congrArg (periodRight c D(n)) hT))
  exact AdicCompletion.map_of _ _ _

end BlockEvaluation
end Masullo.ADII.Scholze.ToricNerve
