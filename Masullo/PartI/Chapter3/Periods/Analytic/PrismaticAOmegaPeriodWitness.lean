module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodUnitSplit

/-!
# Chain representative of the comparison on each finite presentation

Paper: Complete, I.3.5.3.1, p. 102. The comparison on the completion
unit is represented by the explicit map of nonnegative complexes.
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

open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.CoherentChange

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



local notation "KP" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)

/-- The finite comparison, on the unit, is represented by a map with
the specified values on all Taylor coefficients. -/
theorem finite_spec :
    ∃ v : (KP).obj N ⟶ (periodCochains p c.C c.ε c.roots).obj (cech q),
      (∀ (n : ℕ) (x : normalizedTerm (finiteCech U) n),
        ((v.f n).hom (((extendRestrictScalarsAdj PB).unit.app ((N).X n)).hom x)).val =
          specialize c D(n) x.val) ∧
      (derivedCompletionUnit W PJ).app
          ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj ((Qh).obj N)) ≫
          (finitePeriodComparison p c.C c.ε q c.roots).hom =
        (nonnegativeExtensionIso PB (periodBase_flat p.val c.C c.ε c.roots)).hom.app N ≫
          (QW).map v :=
  ⟨_, finiteChain_val c q, finite_split c q⟩

end BlockEvaluation
end Masullo.ADII.Scholze.ToricNerve
