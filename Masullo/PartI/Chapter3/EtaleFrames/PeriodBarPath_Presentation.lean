module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Cochains
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit

/-!
# The prescribed evaluation at the singleton

Paper: Complete I.3.5.3.1, pp. 102–103. The singleton has a unique order. This makes the presentation of the levels compatible with the chosen comparison in all coefficient diagrams.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open AlgebraicTopology

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "U" => RelativeAlgebra.modules R
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ev" => ChainAlgebra.evaluation (CommRingCat.of R)
local notation "Tot" => InjectionBar.realization (CommRingCat.of R)


local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (RelativeAlgebra.underlying R ⋙ S₀)
attribute [local instance] FintypeCat.fintype

private theorem one_order (o o' : Cell.Orders) : o pt = o' pt := by
  apply LinearOrder.ext
  intro a b
  have e : a = b := Subsingleton.elim (α := Fin 1) a b
  subst b
  exact iff_of_true (@le_refl _ (o pt).toPreorder a) (@le_refl _ (o' pt).toPreorder a)

variable (R) in
private theorem level_explicit (o : Cell.Orders) :
    (F) ⋙ ev = (X₀) ⋙ (Cell.diagram bR o).toSimplexWeights.total pt := by
  obtain ⟨o',h⟩ := RelativeAlgebra.levelPresentation R
  have h' := h pt
  rw [← one_order o o'] at h'
  exact h'

variable (R) in
theorem alternating_display :
    ∃ o : Cell.Orders,
    ∃ e : (F) ⋙ ev = (X₀) ⋙ (Cell.diagram bR o).toSimplexWeights.total pt,
      RelativeAlgebra.toAlternating R =
        eqToHom e ≫ Functor.whiskerLeft (X₀) ((Cell.diagram bR o).toSimplexTotal pt ⟨0⟩) ≫
          Functor.whiskerLeft (U) (singletonDiscreteIso R).inv := by
  obtain ⟨o,ho⟩ := RelativeAlgebra.cellPresentation_def
  let P := Cell.products bR o
  let D := Cell.diagram bR o
  have hn : P.Compatible :=
    P.compatible_iff.mpr (fun {_ _ _ _} ↦ Cell.products_compatible_apply bR o)
  have hu : P.Unital := P.unital_iff.mpr (Cell.products_unital_explicit bR o)
  have hc : P.Symmetric := P.symmetric_iff.mpr (Cell.products_symmetric bR o)
  have ha : P.Associative := P.associative_iff.mpr (Cell.products_associative bR o)
  let G := (Functor.whiskeringRight SimplexCategory _ _).obj (RelativeAlgebra.discrete R).embed ⋙
    D.toSimplexWeights.functor (P.operations hn hu hc ha)
  have e : G ⋙ ev = (X₀) ⋙ D.toSimplexWeights.total pt := by
    unfold G
    rw [Functor.assoc, SimplexWeights.evaluation_functor, ← RelativeAlgebra.discrete_evaluation]
    rfl
  let t := Functor.whiskerLeft (X₀) (D.toSimplexTotal pt ⟨0⟩) ≫
    Functor.whiskerLeft (U) (singletonDiscreteIso R).inv
  refine ⟨o,level_explicit R o,NatTrans.ext (funext fun X => ?_)⟩
  let T := fun (A : ChainAlgebra bR) (f : A.level pt ⟶ (((U) ⋙ (Alt) ⋙ extZ).obj X)) =>
    ∃ u : A.level pt = ((X₀) ⋙ D.toSimplexWeights.total pt).obj X, f = eqToHom u ≫ t.app X
  have hv : T ((F).obj X) ((RelativeAlgebra.toAlternating R).app X) := by
    apply (ho R X T hn hu hc ha e).mpr
    refine ⟨congrArg (fun L => Functor.obj L X) e, ?_⟩
    change (eqToHom e ≫ t).app X = _
    rw [NatTrans.comp_app, eqToHom_app]
    rfl
  obtain ⟨_,h⟩ := hv
  rw [NatTrans.comp_app, eqToHom_app]
  exact h

end Masullo.Complete.EInfinity.BEDecalage.Residue
