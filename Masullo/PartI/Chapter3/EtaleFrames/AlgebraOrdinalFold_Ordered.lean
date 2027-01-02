module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Triangle

/-!
# Transport of the ordered multiplication

Paper: Complete I.3.5.5.1, pp. 107–108. After precomposition with the tuple of a strict algebra, apply the comparison given by the coCartesian family and then the strict fibre product.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


open TauCeti CAlgEndpoint
local notation "H" w:max => hm (ℒ w)
variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => derivedArity R
local notation "I" i:max => Subcomplex.ι (fiber (P) (FinPointed.vertex i))
variable {m n : FinPointed.{1}} (u : m ⟶ n)
local notation "Src" => onTuples R m
local notation "Tgt" => nerveMap (tensorTransport R u) ≫ onTuples R n
local notation "L" => tensorCylinder R u ≫ localizeOp R

open CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
local notation "Tup" k:max => strictTuple R k
local notation "incl" k:max => CategoryOfOperators.ι Flat k
local notation "sOp" => strictOperator Flat

local notation "sourceTuple" => nerveMap (Tup m) ≫ onTuples R m
local notation "targetTuple" => nerveMap (Tup n) ≫ onTuples R n
local notation "pushedTuple" => nerveMap ((Tup m) ⋙ tensorTransport R u) ≫ onTuples R n
local notation "prodEdge" => mapTransformation (onTuples R n) (fibreMultiplication R u)
local notation "U" => nerve (CommMon Flat)

theorem strict_tuple_lift (h : PreservesOperators R) (T : CoCartesianTransport (P) (nerve.edgeMk u))
    [((ihom (nerve (Fin m.len → Flat))).obj (fiber (P) n.vertex : SSet)).Quasicategory]
    (χ : H ((Src) ≫ T.functor) ≅ H (Tgt))
    (hχ : homMk (liftedEdge (P) T (Src)) ≫ postArrow (I n) χ.hom = homMk (tensorEdge R u h)) :
    homMk (liftedEdge (P) T (sourceTuple)) ≫ postArrow (I n)
        (preArrow (nerveMap (Tup m)) χ.hom ≫ homMk (prodEdge)) =
      preArrow (nerveMap (Tup m)) (homMk (tensorEdge R u h)) ≫
        postArrow (I n) (homMk (prodEdge)) := by
  have he := congrArg (preArrow (nerveMap (Tup m))) hχ
  erw [preArrow_comp, pre_lifted (P) T (nerveMap (Tup m)) (Src),
    ← post_pre (nerveMap (Tup m)) (I n) χ.hom] at he
  erw [postArrow_comp]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ postArrow (I n) (homMk (prodEdge))) he


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
