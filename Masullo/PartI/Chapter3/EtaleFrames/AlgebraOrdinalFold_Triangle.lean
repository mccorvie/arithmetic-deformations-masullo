module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Change

/-!
# The actual triangle before cancellation

Paper: Complete I.3.5.5.1, pp. 107–108. Identify the class of the strict operator in the total category. The two short sides use the indicated coCartesian family and the ordered fibre product.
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

theorem strict_total_triangle (h : PreservesOperators R) (hl : LocalizesTuples R)
    (d : Edge (ℒ ((sourceTuple) ≫ I m)) (ℒ ((targetTuple) ≫ I n)))
    (hd : d.edge = ((pre (strictToCAlg R h hl)).app _).app _ (sectionEdge (P) u).edge) :
    preArrow (nerveMap (Tup m)) (homMk (tensorEdge R u h)) ≫
        postArrow (I n) (homMk (prodEdge)) = homMk d := by
  let a := ((tensorEdge R u h).map ((pre (nerveMap (Tup m))).app _)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)
  let b := ((prodEdge).map ((ihom (U)).map (I n))).ofEq (post_vertex _ _) (post_vertex _ _)
  erw [preArrow_edge _ (tensorEdge R u h) a rfl, postArrow_edge _ (prodEdge) b rfl]
  exact mixed_comp (localizeOp R) (tuplePush R u) (tupleMultiply R u) a b d
    (strict_push_edge R u h) (strict_product_edge R u) (hd.trans (strict_section R u h hl))


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
