module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Collected
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Fibre
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Support
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_AugmentedSite
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Total

/-!
# Descent of the resolved ordinary augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. The maps to individual supports
are the images of the original restrictions under the resolved flat model.
The augmented finite-poset comparison therefore applies.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

open Principal.Tuple Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open CechLimit Labelled DerivedCategory
open scoped CategoryTheory.Prod

variable (X : Atlas)
local notation "s" => Functor.obj (Functor.const (Discrete Unit)) X
local notation "j" => (Discrete.mk () : Discrete Unit)
local notation "A₀" => Atlas.base X
local notation "U" => Atlas.affineCover X
local notation "δ" => SimplexCategory
local notation "P" => TupleSupport.labels (Cover.ι (Atlas.cover X))
local notation "v" => supports s j
local notation "r" => rings (Functor.obj smoothSpec (op A₀)) U
local notation "W" => Ainf c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "VL" => Functor.mapHomologicalComplex
  (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N) Z
local notation "T" => (ordinary c ⋙ Ev)
local notation "V" => (v ⋙ r ⋙ T)

open Masullo.ADII.Scholze ToricNerve.BlockEvaluation CoherentChange Holim Holim.Detection
attribute [local instance] blockEvalNonunit blockEvalComplete
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "b" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]
local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom W b)
local notation "w" => Functor.whiskerRight (onOpens c X) (F)
local notation "g" => distribute b (ordinaryPresentation c X)
local notation "D" => products P ((V) ⋙ F)
local notation "L₀" => resolvedOrdinary c
local notation "τ" => (test SimplexCategory (Ainf c))

@[expose] def assembled :
    (Functor.const δ).obj ((L₀).obj A₀) ⟶ (D) ⋙ VL :=
  (Functor.constComp δ ((T).obj A₀) ((F) ⋙ VL)).inv ≫
    Functor.whiskerRight ((w) ≫ (g)) (VL)

theorem assembled_project (n : δ) (x : (P).obj (op n)) :
    (assembled c X).app n ≫ (VL).map (proj P ((V) ⋙ F) n x) =
      (L₀).map (periodRestriction A₀ U ((v).obj (node P n x))) := by
  have h : (assembled c X).app n =
      (VL).map ((F).map ((onOpens c X).app n) ≫ distributeAt b (ordinaryPresentation c X) n) :=
    Category.id_comp _
  erw [h, ← (VL).map_comp, Category.assoc, distributeAt_proj, ← (F).map_comp,
    onOpens_project]
  rfl

theorem assembled_iso : IsIso ((compute c).map (assembled c X)) := by
  have hp (i) : PreservesLimitsOfShape (Discrete ((P).obj (op i))) (VL) := by
    have := support_finite X i
    infer_instance
  exact augmented_descent c X (L := (L₀)) (collectedSite c (augmentedRings A₀ U))
    ((standard P ((V) ⋙ F)).map (VL)) (assembled c X) (assembled_project c X)

theorem resolved_augmentation : IsIso ((τ).map (w)) := by
  have ha := assembled_iso c X
  let e := (Functor.constComp δ ((T).obj A₀) ((F) ⋙ VL)).symm
  have hi := ((compute c).mapIso e).isIso_hom
  erw [assembled, (compute c).map_comp] at ha
  have hk := (isIso_comp_left_iff ((compute c).mapIso e).hom
    ((compute c).map (Functor.whiskerRight ((w) ≫ (g)) (VL)))).mp ha
  have hg := test_iso (g) (distribute_quasi b (ordinaryPresentation c X) (support_finite X))
  rw [← isIso_comp_right_iff _ ((τ).map (g)), ← (τ).map_comp]
  exact hk

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
