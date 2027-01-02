module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels_Coefficients

/-!
# The two unit diagrams

A generator of the tensor unit maps to the specified closed unit of the algebra.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

theorem same {X : CochainComplex (ModuleCat.{0} R) ℤ} {x y : Element X}
    (h : x.deg = y.deg) (v : HEq x.val y.val) : x = y := by
  cases x; cases y
  cases h
  cases v
  rfl

variable (A : ChainAlgebra R)

theorem left_unit (X : Label) :
    (λ_ (A.level X.val)).hom =
      (unitChain A ⊗ₘ 𝟙 (A.level X.val)) ≫ mulChain A Label.zero.val X.val ≫
        (levels A).map (λ_ X).hom := by
  refine ((Element.Generates.unit R).pair (generate A X.val)).ext ?_
  rintro ⟨_,x⟩
  erw [Element.map_left, Element.map_comp, Element.map_comp, Element.tensor,
    unitChain_one, Element.map_id, mulChain_pair]
  symm
  apply same
  · exact (zero_add x.deg)
  · exact (A.laws.left_unit X.val x.deg x.val)

theorem right_unit (X : Label) :
    (ρ_ (A.level X.val)).hom =
      (𝟙 (A.level X.val) ⊗ₘ unitChain A) ≫ mulChain A X.val Label.zero.val ≫
        (levels A).map (ρ_ X).hom := by
  refine ((generate A X.val).pair (Element.Generates.unit R)).ext ?_
  rintro ⟨x,_⟩
  erw [right, Element.map_comp, Element.map_comp, Element.tensor,
    unitChain_one, Element.map_id, mulChain_pair]
  symm
  apply same
  · exact (add_zero x.deg)
  · exact (A.laws.right_unit X.val x.deg x.val)

end Masullo.Complete.EInfinity.OperatorLevels
