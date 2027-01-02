module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabels_Symmetric
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Generators
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Mix

/-!
# Levels of positive chain algebras

The label functor uses every level, including the empty one that supplies the unit.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorLevels

open CategoryTheory MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open OperatorLabels InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

/-- Paper: Theorem I.1.6.4.3, p. 46. The levels and actual injection maps. -/
@[expose] def levels (A : ChainAlgebra R) :
    Label ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj X := A.level X.val
  map f := A.rename (Label.emb f)
  map_id X := A.rename_id X.val
  map_comp f g := A.rename_comp (Label.emb f) (Label.emb g)

theorem generate (A : ChainAlgebra R) (I : FintypeCat.{0}) :
    Element.Generates (fun x : Coeff A I => x.elem) := by
  intro M f g h n
  ext x
  exact h ⟨n,x⟩

theorem rename {A : ChainAlgebra R} {I J : FintypeCat.{0}}
    (u : I ↪ J) (x : Coeff A I) :
    x.elem.map (A.rename u) = (x.rename u).elem := rfl

theorem right (A : ChainAlgebra R) (I : FintypeCat.{0}) (x : Coeff A I) :
    (x.elem.pair (Element.one R)).map (ρ_ (A.level I)).hom = x.elem := by
  rw [Element.pair_eq x.elem (Element.one R) (add_zero x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f (A.level I) x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

end Masullo.Complete.EInfinity.OperatorLevels
