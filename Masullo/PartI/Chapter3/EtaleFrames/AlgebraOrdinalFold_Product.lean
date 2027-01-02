module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Mixed

/-!
# Ordered products before localization

Paper: Complete I.3.5.5.1, pp. 107–108. The two edges in the unlocalized triangle are pushforward and a vertical map with components the ordered fibre products.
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

@[expose] def fibreMultiplication : (Tup m) ⋙ tensorTransport R u ⟶ Tup n where
  app B i := strictFibreProduct B (u.fiber i)
  naturality _ _ f := funext fun i => strictFibreProduct_natural _ f (u.fiber i)

@[expose] def tuplePush :
    (Tup m) ⋙ (incl m) ⟶ ((Tup m) ⋙ tensorTransport R u) ⋙ (incl n) :=
  Functor.whiskerLeft (Tup m) (tensorPush R u)

@[expose] def tupleMultiply :
    ((Tup m) ⋙ tensorTransport R u) ⋙ (incl n) ⟶ (Tup n) ⋙ (incl n) :=
  Functor.whiskerRight (fibreMultiplication R u) (incl n)

theorem strict_horizontal (B : CommMon Flat) :
    (tuplePush R u ≫ tupleMultiply R u).app B =
      (sOp).map (X := (m,B)) (Y := (n,B)) (u, 𝟙 B) := by
  refine CategoryOfOperators.hom_ext (Category.comp_id u) fun j ↦ ?_
  erw [comp_ofFamily_app]
  change _ = _ ≫ strictFibreProduct B (u.fiber j) ≫ 𝟙 _
  erw [Category.comp_id (strictFibreProduct B (u.fiber j))]
  rfl

theorem strict_identity (B : CommMon Flat) (i : Fin m.len) :
    strictFibreProduct B ((𝟙 m : m ⟶ m).fiber i) =
      (CategoryOfOperators.Hom.id ((sOp).obj (m,B))).app i := by
  have h := CategoryOfOperators.congr_app ((sOp).map_id (m,B)) i
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp] at h
  change strictFibreProduct B ((𝟙 m : m ⟶ m).fiber i) ≫ 𝟙 _ = _ at h
  erw [Category.comp_id (strictFibreProduct _ _)] at h
  exact h

theorem strict_vertical {B C : CommMon Flat} (f : B ⟶ C) (k : FinPointed.{1}) :
    (sOp).map (X := (k,B)) (Y := (k,C)) (𝟙 k, f) =
      ((Tup k) ⋙ (incl k)).map f := by
  refine CategoryOfOperators.hom_ext rfl fun j ↦ ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  change strictFibreProduct B ((𝟙 k : k ⟶ k).fiber j) ≫ f.hom.hom = _
  erw [strict_identity]
  rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
