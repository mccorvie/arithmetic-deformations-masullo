module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Lifts

/-!
# The coefficient computation before sheafification

Paper: Complete I.3.5.3.1, pp. 102–103. Pulling a degree-zero coefficient to a presheaf is controlled by the component in degree zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens FormalLeg.PushComposition
open DirectComparison.Refinement

local notation "σ" X:max => DerivedCategory.singleFunctorIsoCompQ X 0
local notation "sing" X:max => HomologicalComplex.single X (ComplexShape.up ℤ) 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation "Ch" X:max => CochainComplex X ℤ
local notation "RF" F:max => totalRightDerived F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]

    (F : X ⥤ Y) [F.Additive] {M : Y} {N : X} {W W' : Ch X}
    (v : M ⟶ F.obj N) (j : (sing _).obj N ⟶ W)

/-- Evaluation of a chain map from a single complex in its supporting degree. -/
@[expose] def zeroValue : N ⟶ W.X 0 :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ j.f 0

theorem zeroValue_injective :
    Function.Injective (zeroValue (N := N) (W := W)) := by
  intro j k h
  exact HomologicalComplex.from_single_hom_ext
    ((cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv).mp h)

/-- The morphism from the complex concentrated in degree zero, along a coefficient map. -/
@[expose] def inputAlong : (sing _).obj M ⟶ (H F).obj W :=
  (sing _).map v ≫ (sg F).inv.app N ≫ (H F).map j

theorem zeroValue_inputAlong :
    zeroValue (inputAlong F v j) = v ≫ F.map (zeroValue j) := by
  unfold zeroValue inputAlong
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rfl

theorem inputAlong_post (f : W ⟶ W') :
    inputAlong F v (j ≫ f) = inputAlong F v j ≫ (H F).map f := by
  rw [inputAlong, (H F).map_comp, inputAlong, Category.assoc, Category.assoc]

/-- The pullback of a homotopy along the same coefficient map. -/
def inputAlongHomotopy {j k : (sing _).obj N ⟶ W} (e : Homotopy j k) :
    Homotopy (inputAlong F v j) (inputAlong F v k) :=
  ((F.mapHomotopy e).compLeft ((sg F).inv.app N)).compLeft ((sing _).map v)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
