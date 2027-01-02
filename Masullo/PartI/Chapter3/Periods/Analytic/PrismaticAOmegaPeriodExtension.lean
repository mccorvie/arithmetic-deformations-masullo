module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodChain
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodSiteEval_Calibration

/-!
# A single extension of scalars on the finite period blocks

Paper: Complete, I.3.5.3.1, p. 102. The extension along the period
base map sends the generator of a tensor to the specified right factor.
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

private theorem split_unit {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) {F : A →+* C} (hF : g.comp f = F)
    (K : CochainComplex (ModuleCat.{0} A) ℕ) (n : ℕ) (x : K.X n) :
    (((extendSplitIso f g hF).hom.app K).f n) (((extendRestrictScalarsAdj F).unit.app _).hom x) =
       ((extendRestrictScalarsAdj g).unit.app ((extendScalars f).obj (K.X n))).hom
         (((extendRestrictScalarsAdj f).unit.app (K.X n)).hom x) := by
  subst hF
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul f g (K.X n) x

@[expose] def splitMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) {F : A →+* C} (hF : g.comp f = F)
    (K : CochainComplex (ModuleCat.{0} A) ℕ)
    {P : CochainComplex (ModuleCat.{0} C) ℕ}
    (v : ((extendScalars g).mapHomologicalComplex (.up ℕ)).obj
      (((extendScalars f).mapHomologicalComplex (.up ℕ)).obj K) ⟶ P) :
    ((extendScalars F).mapHomologicalComplex (.up ℕ)).obj K ⟶ P :=
  (extendSplitIso f g hF).hom.app K ≫ v

private theorem split_map_unit {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) {F : A →+* C} (hF : g.comp f = F)
    (K : CochainComplex (ModuleCat.{0} A) ℕ)
    {P : CochainComplex (ModuleCat.{0} C) ℕ}
    (v : ((extendScalars g).mapHomologicalComplex (.up ℕ)).obj
      (((extendScalars f).mapHomologicalComplex (.up ℕ)).obj K) ⟶ P)
    (n : ℕ) (x : K.X n) :
    ((splitMap f g hF K v).f n).hom (((extendRestrictScalarsAdj F).unit.app (K.X n)).hom x) =
      (v.f n).hom (((extendRestrictScalarsAdj g).unit.app
        ((((extendScalars f).mapHomologicalComplex (.up ℕ)).obj K).X n)).hom
          (((extendRestrictScalarsAdj f).unit.app (K.X n)).hom x)) :=
  congrArg (v.f n).hom (split_unit f g hF K n x)

local notation "KP" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars PB) (ComplexShape.up ℕ)
local notation "factor" => periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots

/-- Value of the ordinary extension of the finite period comparison on the tensor generator. -/
theorem finiteChain_val (n : ℕ) (x : normalizedTerm (finiteCech U) n) :
    (((splitMap b β (F := PB) factor N (chain c q)).f n).hom
      (((extendRestrictScalarsAdj PB).unit.app ((N).X n)).hom x)).val =
      specialize c D(n) x.val := by
  have hh := split_map_unit b β (F := PB) factor N (chain c q) n x
  exact (congrArg Subtype.val hh).trans (chain_val c q n x)

end BlockEvaluation
end Masullo.ADII.Scholze.ToricNerve
