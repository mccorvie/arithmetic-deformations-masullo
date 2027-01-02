module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Diagram

/-!
# The extended arrow on the original chart category

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation of the coherent edge reads the original span. Thus
adjoining a terminal chart leaves the original natural transformation
unchanged, even when the choice of composite in the quasicategory varies.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty

open CategoryTheory CategoryTheory.Limits Masullo.ADII.Higher HomologicalComplex

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

open Levels AlgebraRoof.Family
variable (μ : R)
local notation "nilA" => OperatorEmpty.terminal R
local notation "ev" => ChainAlgebra.evaluation R

open AlgebraRoof SSet SSet.HomotopyCategory
open scoped Simplicial

variable {C : Type 1} [SmallCategory C] (F : C ⥤ (allowed μ).FullSubcategory)
local notation "Us" => F ⋙ sources μ
local notation "Ut" => F ⋙ targets μ
local notation "v" => Functor.whiskerLeft F (universal μ)
local notation "q" => fun X => ready μ (F.obj X)
local notation "p" => fun X => positive μ (F.obj X)
local notation "w" => fun X => weak μ (F.obj X)

theorem edge_app (X : C) :
    (readEdge (edge R μ F)).app X =
      span (Levels.forget μ (F.obj X).obj.hom (positive μ (F.obj X)))
        (Levels.lift μ (F.obj X).obj.hom (positive μ (F.obj X)) (ready μ (F.obj X)))
        (weak μ (F.obj X)) :=
  readEdge_app _ _ _ (at_comparison (left μ (v) (p)) (right μ (v) (p) (q)) (w) X)

theorem edge_restrict :
    Functor.whiskerLeft WithTerminal.incl (readEdge (edge R μ (extend R μ F))) =
      readEdge (edge R μ F) := by
  apply NatTrans.ext
  funext X
  exact (edge_app R μ (extend R μ F) (.of X)).trans (edge_app R μ F X).symm

end Masullo.Complete.EInfinity.OperatorEmpty
