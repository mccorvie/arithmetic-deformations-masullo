module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels_Unit

/-!
# Multiplication on levels

Naturality and associativity as equalities of maps of unbounded cochain complexes.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)

theorem natural {X Y U V : Label} (f : X ⟶ U) (g : Y ⟶ V) :
    (A.rename (Label.emb f) ⊗ₘ A.rename (Label.emb g)) ≫ mulChain A U.val V.val =
      mulChain A X.val Y.val ≫ (levels A).map (f ⊗ₘ g) := by
  refine ((generate A X.val).pair (generate A Y.val)).ext ?_
  rintro ⟨x,y⟩
  erw [Element.map_comp, Element.map_comp, Element.tensor, rename, rename,
    mulChain_pair, mulChain_pair]
  exact congrArg Coeff.elem (Coeff.rename_mul x y (Label.emb f) (Label.emb g)).symm

private theorem left_assoc {I J K : FintypeCat.{0}} (x : Coeff A I)
    (y : Coeff A J) (z : Coeff A K) :
    ((x.elem.pair y.elem).pair z.elem).map
      ((mulChain A I J ⊗ₘ 𝟙 (A.level K)) ≫ mulChain A (FintypeCat.of (Sum I J)) K) =
      ((x.mul y).mul z).elem := by
  rw [Element.map_comp, Element.tensor, Element.map_id, mulChain_pair, mulChain_pair]

private theorem right_assoc {I J K : FintypeCat.{0}} (x : Coeff A I)
    (y : Coeff A J) (z : Coeff A K) :
    ((x.elem.pair y.elem).pair z.elem).map
      ((α_ (A.level I) (A.level J) (A.level K)).hom ≫
      (𝟙 (A.level I) ⊗ₘ mulChain A J K) ≫ mulChain A I (FintypeCat.of (Sum J K))) =
      (x.mul (y.mul z)).elem := by
  rw [Element.map_comp, Element.map_assoc, Element.map_comp,
    Element.tensor, Element.map_id, mulChain_pair, mulChain_pair]

theorem assoc (X Y Z : Label) :
    (mulChain A X.val Y.val ⊗ₘ 𝟙 (A.level Z.val)) ≫
      mulChain A (X ⊗ Y).val Z.val ≫ (levels A).map (α_ X Y Z).hom =
    (α_ (A.level X.val) (A.level Y.val) (A.level Z.val)).hom ≫
      (𝟙 (A.level X.val) ⊗ₘ mulChain A Y.val Z.val) ≫ mulChain A X.val (Y ⊗ Z).val := by
  refine (((generate A X.val).pair (generate A Y.val)).pair (generate A Z.val)).ext ?_
  rintro ⟨⟨x,y⟩,z⟩
  refine Eq.trans ?_ (right_assoc A x y z).symm
  erw [← Category.assoc]
  erw [Element.map_comp, left_assoc A x y z]
  apply same
  · exact add_assoc x.deg y.deg z.deg
  · exact A.laws.assoc X.val Y.val Z.val _ _ _ x.val y.val z.val

end Masullo.Complete.EInfinity.OperatorLevels
