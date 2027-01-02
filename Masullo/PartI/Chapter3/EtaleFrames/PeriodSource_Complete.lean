module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Blocks
public import Masullo.Foundations.ChartSite.NormalizedLimit

/-!
# Reading the completed algebra map

Paper: Complete I.3.5.3.1, p. 102. We test the comparison on the actual
derived completion unit. The precomposition test is on the normalized
submodule in each degree, before passing to the derived category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "R₀" => restrictAlgebras B

open Masullo.Foundations.ChartSite NormalizedLimit BlockEvaluation
attribute [local instance] blockEvalNonunit blockEvalComplete

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

@[expose] def extension : DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} W) :=
  (totalDerivedExtensionScalars.{0,0,0} B).functor

local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "η" => derivedCompletionUnit W J
local notation "E₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars B) (ComplexShape.up ℕ)
local notation "N(" X ")" => Affine.normalize X
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)
local notation "F₀" => nonnegativeExtensionIso B (periodBase_flat p.val c.C c.ε c.roots)
local notation "ι₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj B)
variable {X X₂ : SimplexCategory ⥤ CommAlgCat.{0} Sh}

/-- The displayed derived map is induced by the algebra map on normalized
cochains. The comparison before completion sends every pure generator
to the specified coefficient. -/
@[expose] def ReadsUnit {Y : SimplexCategory ⥤ CommAlgCat.{0} W} (u : X ⟶ Y ⋙ R₀)
    (d : (T₀).obj N(X) ⟶ liftNormalized Y) : Prop := by
  exact ∃ v : ((E₀).obj (Affine.normalize X) ⟶ normComplex (levelModules Y)),
    (∀ (n : ℕ) (x : normalizedTerm X n),
      ((v.f n).hom (((ι₀).app ((N(X)).X n)).hom x)).val = (u.app ⦋n⦌).hom x.val) ∧
    (L).map ((η).app ((Ext).obj ((Qh).obj N(X)))) ≫ d =
      (L).map ((F₀).hom.app N(X)) ≫ (liftComplex W).map v

variable {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
  {k l : ℕ} {U : ToricPresentation k R} {V : ToricPresentation l T}
  (q : Equations U) (s : Equations V)

/-- The canonical comparison on a regular presentation, computed on
the unit by the algebra specialization in every cosimplicial degree. -/
theorem finite_onUnit :
    ReadsUnit c (finiteUnit c q)
      ((L).map (finitePeriodComparison p c.C c.ε q c.roots).hom) := by
  obtain ⟨v, hv, he⟩ := finite_spec c q
  refine ⟨v, hv, ?_⟩
  exact ((L).map_comp ((η).app ((Ext).obj ((Qh).obj N(Affine.finiteCech U))))
    (finitePeriodComparison p c.C c.ε q c.roots).hom).symm.trans
      ((congrArg (L).map he).trans ((L).map_comp _ _))

theorem ReadsUnit.post {Y Y₂ : SimplexCategory ⥤ CommAlgCat.{0} W}
    {u : X ⟶ Y ⋙ R₀} {d : (T₀).obj N(X) ⟶ liftNormalized Y} (h : ReadsUnit c u d) (g : Y ⟶ Y₂) :
    ReadsUnit c (u ≫ Functor.whiskerRight g R₀) (d ≫ liftNormalizedMap g) := by
  obtain ⟨v, hv, he⟩ := h
  refine ⟨v ≫ normMap (nerveModulesMap g), fun n x => ?_, ?_⟩
  · exact congrArg (g.app ⦋n⦌).hom (hv n x)
  · erw [← Category.assoc, he, Category.assoc, (liftComplex W).map_comp]
    rfl

section

private theorem pre_unit {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (G H : C ⥤ D) (I : D ⥤ D) (P : D ⥤ E)
    (a : G ⟶ H) (b : 𝟭 D ⟶ I) {x y : C} (f : x ⟶ y)
    {z : E} (d : P.obj (I.obj (G.obj y)) ⟶ z) (v : P.obj (H.obj y) ⟶ z)
    (h : P.map (b.app (G.obj y)) ≫ d = P.map (a.app y) ≫ v) :
    P.map (b.app (G.obj x)) ≫ P.map (I.map (G.map f)) ≫ d =
      P.map (a.app x) ≫ P.map (H.map f) ≫ v := by
  rw [← Category.assoc, ← P.map_comp, ← b.naturality, P.map_comp, Category.assoc, h,
    ← Category.assoc, ← P.map_comp, Functor.id_map, a.naturality, P.map_comp, Category.assoc]

end

theorem ReadsUnit.pre {Y : SimplexCategory ⥤ CommAlgCat.{0} W}
    {u : X ⟶ Y ⋙ R₀} {d : (T₀).obj N(X) ⟶ liftNormalized Y} (h : ReadsUnit c u d) (f : X₂ ⟶ X) :
    ReadsUnit c (f ≫ u) ((T₀).map (normalizeMap f) ≫ d) := by
  obtain ⟨v, hv, he⟩ := h
  refine ⟨(E₀).map (normalizeMap f) ≫ v, fun n x => ?_, ?_⟩
  · have e := ConcreteCategory.congr_hom ((ι₀).naturality ((normalizeMap f).f n)) x
    refine Eq.trans (congrArg (fun t => ((v.f n).hom t).val) e.symm) ?_
    exact (hv n (((normalizeMap f).f n).hom x)).trans
      (congrArg (u.app ⦋n⦌).hom (normalizeMap_apply_val f n x))
  · rw [(liftComplex W).map_comp]
    exact pre_unit _ _ (C₀) (L) (F₀).hom (η) (normalizeMap f) d _ he

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
