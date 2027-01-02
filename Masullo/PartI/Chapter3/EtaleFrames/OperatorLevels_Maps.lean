module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels_Braiding

/-!
# Maps of positive chain algebras

Every map in the model commutes with the tensorator and the nullary operation.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable {A B : ChainAlgebra R} (f : A ⟶ B)

/-- The natural transformation given by a map on every level. -/
@[expose] def transform : levels A ⟶ levels B where
  app X := f.app X.val
  naturality _ _ g := f.natural (Label.emb g)

theorem preserve_unit :
    unitChain A ≫ f.app Label.zero.val = unitChain B := by
  refine (Element.Generates.unit R).ext ?_
  intro u
  erw [Element.map_comp, unitChain_one, unitChain_one]
  exact congrArg (Element.mk 0) f.unit

theorem preserve_mul (I J : FintypeCat.{0}) :
    mulChain A I J ≫ f.app (FintypeCat.of (Sum I J)) =
      (f.app I ⊗ₘ f.app J) ≫ mulChain B I J := by
  refine ((generate A I).pair (generate A J)).ext ?_
  rintro ⟨x,y⟩
  have h {K : FintypeCat.{0}} (w : Coeff A K) :
      w.elem.map (f.app K) = (w.map f).elem := rfl
  rw [Element.map_comp, Element.map_comp, Element.tensor, mulChain_pair, h, h, h, mulChain_pair]
  exact congrArg (Element.mk (x.deg + y.deg)) (f.mul I J _ _ x.val y.val)

instance instTransformMonoidal : NatTrans.IsMonoidal (transform f) where
  unit := preserve_unit f
  tensor X Y := preserve_mul f X.val Y.val

end Masullo.Complete.EInfinity.OperatorLevels
