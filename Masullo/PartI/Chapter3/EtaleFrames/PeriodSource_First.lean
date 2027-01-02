module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Habiro
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Detection
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalAlgebra

/-!
# Recognizing the first coherent edge from the Taylor adjoint

Paper: Complete I.3.5.3.1, p. 102. The underlying adjoint before period
extension is determined by the algebra map on alternating cochains. Apply
the two changes of coefficients and derived completion to that adjoint.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open Masullo.Complete.EInfinity AbsoluteTaylor
open CAlgEndpoint SectionLimit AlgebraTotalization Masullo.ADIV.PrimeComparison
attribute [local instance] nerveNonunit nerveComplete
open Masullo.Foundations.ChartSite Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.ADII.Hab.PrimePower.SiteProduct

local notation "Sm" => smoothRings.FullSubcategory
local notation "SB" => Affine.commonFunctor
local notation "Qℋ" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat
  (ModuleCat Habiro : Type 1) ⋙ DerivedCategory.Q)
local notation "N" => TaylorNatural.normalizationIso
local notation "T" => TaylorBaseChange.restrictionIso
local notation "H" => habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit

open Principal.Tuple SSet SSet.HomotopyCategory OperatorSingleton
local notation "D₀" => TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => ULiftHom.down
local notation "U" => Marked.readModules c

/-- The unit test before applying the period functor. -/
@[expose] def Expands
    (v : habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶
      taylorCochains) : Prop :=
  ∀ A : Sm, (H).hom.app A ≫
    ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _) (v.app A) ≫
    alternating A = DerivedCategory.Q.map (habiroAlgebraToAlternating.app A) ≫
      (Qℋ).map ((affineCochains Habiro).map (expand.app A))

theorem expands_transpose : Expands transpose := habiro_adjoint

theorem Expands.unique
    {v : habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶
      taylorCochains} (h : Expands v) : v = transpose := by
  refine NatTrans.ext (funext fun A => ?_)
  apply ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _).injective
  have ha : IsIso (alternating A) := by
    exact ((T).app A ≪≫ (N).symm.app A ≪≫
      (Qℋ).mapIso (taylorCoefficients ((SB).obj A))).isIso_hom
  exact (cancel_mono (alternating A)).mp ((cancel_epi ((H).hom.app A)).mp
    ((h A).trans (habiro_adjoint A).symm))

/-- Apply the composition constraint, the second extension, derived
completion at (p, ξ) and the universe change to an arbitrary adjoint. -/
@[expose] def periodMate
    (v : habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶
      taylorCochains) : habiroOverPeriod c ⟶ taylorOverPeriod c :=
  Functor.whiskerRight (Functor.whiskerRight
    (Functor.whiskerLeft habiroCohomology (totalDerivedExtensionScalarsComp.{0,0} taylor B).inv ≫
      Functor.whiskerRight v (totalDerivedExtensionScalars.{0,0,0} B).functor)
    (derivedCompletionFunctor W J)) (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

theorem Expands.period
    {v : habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶
      taylorCochains} (h : Expands v) : periodMate c v = (firstComparison c).hom := by
  rw [h.unique]
  exact (first_completed c).symm

/-- A coherent edge read by derived adjunction. This test does not
presuppose any equivalence or an equality with the period comparison. -/
@[expose] def OverExpansion {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : L ⋙ habiroOverPeriod c ≅ read X ⋙ U)
    (y : L ⋙ taylorOverPeriod c ≅ read Y ⋙ U) (e : Edge pt(X) pt(Y)) : Prop :=
  ∃ v : habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶
      taylorCochains, Expands v ∧
    x.hom ≫ periodModules c e = Functor.whiskerLeft L (periodMate c v) ≫ y.hom

theorem recognize_first {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : L ⋙ habiroOverPeriod c ≅ read X ⋙ U)
    (y : L ⋙ taylorOverPeriod c ≅ read Y ⋙ U)
    (e : Edge pt(X) pt(Y)) (a : OverExpansion c x y e) :
    e.IsEquivalence ∧ x.hom ≫ periodModules c e =
      Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom := by
  obtain ⟨v, hv, he⟩ := a
  rw [hv.period c] at he
  have h : IsIso (x.hom ≫ periodModules c e) := by
    rw [he]
    exact (Functor.isoWhiskerLeft L (firstComparison c) ≪≫ y).isIso_hom
  exact ⟨detect_modules c e (IsIso.of_isIso_comp_left x.hom (periodModules c e)), he⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
