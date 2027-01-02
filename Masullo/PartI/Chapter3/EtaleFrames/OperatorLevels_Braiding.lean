module

public import StacksFrontier.Algebra.Homology.KoszulSymmetric
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLevels_Associativity

/-!
# The signed interchange

The sign in the algebra law is exactly the sign in the cochain braiding.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
open scoped TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (A : ChainAlgebra R)

private theorem parity (d : ℤ) :
    (d.negOnePow : ℤ) = if Even d then 1 else -1 := by
  split
  · next h => rw [Int.negOnePow_even _ h]; rfl
  · next h => rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]; rfl

open scoped Mixed in
theorem comm (X Y : Label) :
    mulChain A X.val Y.val ≫ (levels A).map (β_ X Y).hom =
      (CochainComplex.koszulBraiding (A.level X.val) (A.level Y.val)).hom ≫
        mulChain A Y.val X.val := by
  have h : (CochainComplex.koszulBraiding (A.level X.val) (A.level Y.val)).hom =
      (β_ (A.level X.val) (A.level Y.val)).hom := by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q e
    rw [CochainComplex.ιTensorObj_koszulBraiding, Mixed.ι_braiding, Units.smul_def]
  rw [h]
  refine ((generate A X.val).pair (generate A Y.val)).ext ?_
  rintro ⟨x,y⟩
  erw [Element.map_comp, Element.map_comp, Element.map_swap, Element.map_sign,
    mulChain_pair, mulChain_pair]
  apply same
  · exact add_comm x.deg y.deg
  · dsimp only [Element.sign]
    rw [parity]
    exact A.laws.comm X.val Y.val _ _ x.val y.val

attribute [local instance] CochainComplex.symmetricCategory

instance instLevelsLax (A : ChainAlgebra R) : (levels A).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (F := levels A)
    (unitChain A) (fun X Y => mulChain A X.val Y.val)
    (fun f g => natural A f g) (assoc A) (left_unit A) (right_unit A)
  braided := comm A

end Masullo.Complete.EInfinity.OperatorLevels
