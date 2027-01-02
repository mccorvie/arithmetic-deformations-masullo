module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Pairs
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Derived

/-!
# Positive cochains and the derived comparison

Paper: Complete I.3.5.3.1, pp. 102–103. A map of nonnegative complexes extends by zero and is then raised to the universe of the site. We can take décalage naturally through these two presentations.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory DerivedCategory Masullo.ADI.Scholze
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit GlobalComparison IntegralLift
attribute [local instance] HasDerivedCategory.standard


/-- Raise the actual integral cochains to the universe of the small site. -/
@[expose] def raiseComplex (R : Type) [CommRing R] :
    CochainComplex (ModuleCat.{0} R) ℤ ⥤ DerivedCategory (ModuleCat.{1} R) :=
  Q ⋙ (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory

variable {R : Type} [CommRing R] (x : R)
local notation "ext₀" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)
local notation "e" => ComplexShape.embeddingUpNat
local notation "J" => raiseComplex R
local notation "η" => largeModuleLEta R x

/-- Lift a chain map to the pair model to an arrow with target derived décalage. -/
@[expose] def raised {A : CochainComplex (ModuleCat.{0} R) ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℕ} (a : A ⟶ etaObj x (K.extend e)) :
    (J).obj A ⟶ (η).obj ((liftComplex R).obj K) :=
  (J).map a ≫ (raisePair x (K.extend e)).hom

theorem raised_post {A : CochainComplex (ModuleCat.{0} R) ℤ}
    {K L : CochainComplex (ModuleCat.{0} R) ℕ} (a : A ⟶ etaObj x (K.extend e)) (b : K ⟶ L) :
    raised x (a ≫ (etaComplex x).map ((ext₀).map b)) =
      raised x a ≫ (η).map ((liftComplex R).map b) := by
  unfold raised
  erw [(J).map_comp a, Category.assoc, Category.assoc]
  exact congrArg ((J).map a ≫ ·) (raisePair_natural x ((ext₀).map b))

theorem raised_isIso {A : CochainComplex (ModuleCat.{0} R) ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℕ} (a : A ⟶ etaObj x (K.extend e))
    (h : QuasiIso a) : IsIso (raised x a) := by
  have ha := (isIso_Q_map_iff_quasiIso _ _).mpr h
  have hj : IsIso ((J).map a) := @Functor.map_isIso _ _ _ _ _ _
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory _ ha
  exact IsIso.comp_isIso' hj (raisePair x (K.extend e)).isIso_hom

theorem after_eta_isIso {K L : CochainComplex (ModuleCat.{0} R) ℕ} (b : K ⟶ L)
    (h : QuasiIso b) : IsIso ((η).map ((liftComplex R).map b)) := by
  have hq := (isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff b e).mpr h)
  have hh : IsIso ((liftComplex R).map b) := @Functor.map_isIso _ _ _ _ _ _
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory _ hq
  infer_instance
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
