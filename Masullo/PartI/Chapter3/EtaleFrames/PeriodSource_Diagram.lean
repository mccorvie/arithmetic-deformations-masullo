module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Factors
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels_Generic
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Unit
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# Completion of maps of coherent diagrams

Paper: Complete I.3.5.3.1, p. 102. A strict arrow whose evaluations
present the completion units identifies the target in the derived
category of diagrams. The comparison there is the completed arrow
followed by the inverse unit of its target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)
local notation "D" => DerivedCategory (I ⥤ M)
local notation "C₁" => completeDiagram I R b
local notation "ι" => completeDiagramUnit I R b
local notation "E(" i ")" => Functor.mapDerivedCategory (Functor.obj (CategoryTheory.evaluation I M) i)

theorem diagram_completion {A B : D} (u : A ⟶ B)
    (h : ∀ i : I, Presents b (E(i).map u)) :
    ∃ e : (C₁).obj A ≅ B, (ι).app A ≫ e.hom = u := by
  have hx : IsIso ((C₁).map u) := by
    refine isIso_of_evaluation _ (fun i => ?_)
    exact (NatIso.isIso_map_iff (completeDiagramEvalAtIso I R b i) u).mpr (h i).inverted
  have hy : IsIso ((ι).app B) := by
    refine isIso_completeDiagramUnit I R b B (fun i => ?_)
    obtain ⟨e, _⟩ := h i
    exact DerivedCompleteRecurrence.isDerivedComplete_of_iso e
      ((derivedCompletion_isReflection R b).1 _)
  refine ⟨asIso ((C₁).map u) ≪≫ (asIso ((ι).app B)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc,
    ← NatTrans.naturality, Functor.id_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem collected_completion {A B : I ⥤ CochainComplex M ℤ} (u : A ⟶ B)
    (h : ∀ i : I, Presents b (Q.map (u.app i))) :
    ∃ e : (C₁).obj (Q.obj (collectQ.obj A)) ≅ Q.obj (collectQ.obj B),
      (ι).app (Q.obj (collectQ.obj A)) ≫ e.hom = Q.map (collectQ.map u) := by
  apply diagram_completion b
  intro i
  let m := collectQEvalNat (V := M) i
  exact (h i).change (m.app A) (m.app B) (m.hom.naturality u)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
