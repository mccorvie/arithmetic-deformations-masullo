module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Product

/-!
# The strict operator cylinder

Paper: Complete I.3.5.5.1, pp. 107–108. Compute the entire operator over a strict algebra arrow. The mixed square uses functoriality in both the arity and the algebra.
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

theorem strict_diagonal {B C : CommMon Flat} (f : B ⟶ C) :
    (tuplePush R u ≫ tupleMultiply R u).app B ≫ ((Tup n) ⋙ (incl n)).map f =
      (sOp).map (X := (m,B)) (Y := (n,C)) (u, f) := by
  erw [strict_horizontal, ← strict_vertical, ← (sOp).map_comp]
  exact congrArg ((sOp).map (X := (m,B)) (Y := (n,C))) (by
    exact Prod.ext (Category.comp_id u) (Category.id_comp f))

theorem uncurry_strict :
    Functor.uncurry.obj (ComposableArrows.mk₁ (tuplePush R u ≫ tupleMultiply R u)) =
      (ComposableArrows.mk₁ u).prod (𝟭 (CommMon Flat)) ⋙ sOp := by
  refine CategoryTheory.Functor.ext (fun ⟨i,B⟩ ↦ ?_) (fun ⟨i,B⟩ ⟨j,C⟩ ⟨f,g⟩ ↦ ?_)
  · fin_cases i <;> rfl
  · have h := leOfHom f
    fin_cases i <;> fin_cases j <;> dsimp at h <;> try omega
    all_goals erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    all_goals simp only [Functor.uncurry, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
      NatTrans.id_app, Category.id_comp]
    · exact (strict_vertical R g m).symm
    · exact strict_diagonal R u g
    · exact (strict_vertical R g n).symm


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
