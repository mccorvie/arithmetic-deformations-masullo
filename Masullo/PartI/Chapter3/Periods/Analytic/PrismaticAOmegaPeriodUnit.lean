module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodExtension

/-!
# The finite comparison on the derived completion unit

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

private theorem unit_paste {𝒞 : Type*} [Category* 𝒞] (H : 𝒞 ⥤ 𝒞) (η : 𝟭 𝒞 ⟶ H)
    {A B C X Y Z E G : 𝒞} (i : A ⟶ B) (j : B ⟶ C) (s : C ⟶ X)
    (a : A ⟶ E) (e : E ⟶ Y) (m : C ⟶ Y) (n : X ⟶ Z) (g : Y ⟶ Z)
    (d : H.obj X ⟶ G) (t : Z ⟶ G)
    (he : i ≫ j ≫ m = a ≫ e) (hn : s ≫ n = m ≫ g) (hd : η.app X ≫ d = n ≫ t) :
    η.app A ≫ H.map i ≫ H.map j ≫ H.map s ≫ d = a ≫ e ≫ g ≫ t := by
  have hu : η.app A ≫ H.map (i ≫ j ≫ s) = (i ≫ j ≫ s) ≫ η.app X :=
    (η.naturality _).symm
  calc
    _ = (η.app A ≫ H.map (i ≫ j ≫ s)) ≫ d := by
      simp only [H.map_comp, Category.assoc]
    _ = _ := by
      rw [hu, Category.assoc, hd]
      simp only [Category.assoc]
      rw [reassoc_of% hn, reassoc_of% he]


private theorem map_formula {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    (H : 𝒞 ⥤ 𝒞) (η : 𝟭 𝒞 ⟶ H) (R : 𝒟 ⥤ 𝒞)
    {A B C X : 𝒞} {E Y Z V G : 𝒟} (i : A ⟶ B) (j : B ⟶ C) (s : C ⟶ X)
    (a : A ⟶ R.obj E) (e : E ⟶ Y) (m : C ⟶ R.obj Y) (n : X ⟶ R.obj Z) (g : Y ⟶ Z)
    (d : H.obj X ⟶ R.obj G) (t : Z ⟶ V) (l : V ⟶ G)
    (f : H.obj A ⟶ R.obj G)
    (he : i ≫ j ≫ m = a ≫ R.map e) (hn : s ≫ n = m ≫ R.map g)
    (hd : η.app X ≫ d = n ≫ R.map t ≫ R.map l)
    (hf : f = H.map i ≫ H.map j ≫ H.map s ≫ d) :
    η.app A ≫ f = a ≫ R.map (e ≫ g ≫ t ≫ l) := by
  rw [hf, R.map_comp, R.map_comp, R.map_comp]
  exact unit_paste H η i j s a _ m n _ d _ he hn hd

theorem finite_unit :
    (derivedCompletionUnit W PJ).app
        ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj ((Qh).obj N)) ≫
        (finitePeriodComparison p c.C c.ε q c.roots).hom =
      (nonnegativeExtensionIso PB (periodBase_flat p.val c.C c.ε c.roots)).hom.app N ≫
        (QW).map ((extendSplitIso b β
          (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots)).hom.app N ≫
            (Kβ).map (toPrime p q) ≫
            (NatTrans.mapHomologicalComplex (unit PI) (ComplexShape.up ℕ)).app
              ((Kβ).obj ((primeCochains p).obj (cech q))) ≫
            (normalizedComparison p c.C c.ε c.roots).hom.app (cech q)) := by
  have hs := nonnegativeExtensionIso_comp b β (padic_flat p)
    (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots) (periodBase_flat p.val c.C c.ε c.roots)
    (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots) N
  have hs' := (Category.assoc _ _ _).trans hs
  have hn := (nonnegativeExtensionIso β
    (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)).hom.naturality (toPrime p q)
  have hd := derivedComparison_unit p c.C c.ε c.roots (cech q)
  exact map_formula (derivedCompletionFunctor W PJ) (derivedCompletionUnit W PJ) (QW)
    _ _ _ _ ((extendSplitIso b β
      (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots)).hom.app N)
    _ _ ((Kβ).map (toPrime p q)) _
    ((NatTrans.mapHomologicalComplex (unit PI) (ComplexShape.up ℕ)).app
      ((Kβ).obj ((primeCochains p).obj (cech q))))
    ((normalizedComparison p c.C c.ε c.roots).hom.app (cech q))
    _ hs' hn hd (finitePeriodComparison_hom p c.C c.ε q c.roots)

end BlockEvaluation
end Masullo.ADII.Scholze.ToricNerve
