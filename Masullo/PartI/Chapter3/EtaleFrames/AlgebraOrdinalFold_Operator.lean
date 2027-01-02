module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Uncurry

/-!
# Evaluation of the strict section on a pointed map

Paper: Complete I.3.5.5.1, pp. 107–108. Identify the family of section edges with the localized composite of pushforward and the ordered product.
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

local notation "line" => SSet.yonedaEquiv.symm (Edge.edge (nerve.edgeMk u))
local notation "X₁" => nerve (CommMon Flat)
local notation "strLine" => lift (snd (X₁) Δ[1] ≫ line) (fst (X₁) Δ[1])
local notation "action" => mixedCylinder (tuplePush R u ≫ tupleMultiply R u)

theorem strict_cylinder (hh : PreservesOperators R) (lh : LocalizesTuples R) :
    (strLine) ≫ uncurry (strictToCAlg R hh lh ≫
      (inertSections (P)).ι ≫ (coherentSections (P)).ι) =
    (action) ≫ localizeOp R := by
  rw [strictOperator_formula, ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change _ = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (tuplePush R u ≫ tupleMultiply R u))
  rw [uncurry_strict]
  rfl

theorem strict_section (hh : PreservesOperators R) (lh : LocalizesTuples R) :
    ((pre (strictToCAlg R hh lh)).app _).app _ (sectionEdge (P) u).edge =
    SSet.yonedaEquiv (curry ((action) ≫ localizeOp R)) := by
  erw [sectionEdge_eq, ← SSet.yonedaEquiv_comp, curry_pre_app, ← strict_cylinder R u hh lh]
  erw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  erw [comp_lift, whiskerRight_snd_assoc, whiskerRight_fst, evaluate, ihomOver.homEquiv_apply_coe]
  rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
