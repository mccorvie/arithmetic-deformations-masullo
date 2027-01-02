module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Whisker

/-!
# The two sides of the operator triangle

Paper: Complete I.3.5.5.1, pp. 107–108. Compute the left and right whiskerings of the actual tensor lift and of the strict product.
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

theorem onTuples_total (k : FinPointed.{1}) :
    onTuples R k ≫ I k = mixedNerve (incl k) ≫ localizeOp R := by
  erw [onTuples, Category.assoc, fiber.map_ι, ← Category.assoc]
  congr 1
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  exact nerveFiberIso_hom_app_coe Flat k j

theorem strict_push_edge (h : PreservesOperators R) :
    ((pre (nerveMap (Tup m))).app _).app _ (tensorEdge R u h).edge =
      SSet.yonedaEquiv (curry (mixedCylinder (tuplePush R u) ≫ localizeOp R)) := by
  erw [tensorEdge_eq, ← SSet.yonedaEquiv_comp, curry_pre_app, ← Category.assoc]
  change SSet.yonedaEquiv (curry ((nerveMap (Tup m) ▷ Δ[1] ≫
    mixedCylinder (tensorPush R u)) ≫ localizeOp R)) = _
  rw [mixed_left]
  rfl

theorem strict_product_edge :
    ((ihom (nerve (CommMon Flat))).map (I n)).app _
      (mapTransformation (onTuples R n) (fibreMultiplication R u)).edge =
      SSet.yonedaEquiv (curry (mixedCylinder (tupleMultiply R u) ≫ localizeOp R)) := by
  erw [mapTransformation_edge,
    ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc, onTuples_total,
    ← Category.assoc, mixed_right]
  rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
