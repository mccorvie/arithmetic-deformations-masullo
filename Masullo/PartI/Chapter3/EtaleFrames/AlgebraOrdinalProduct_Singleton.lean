module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Functorial

/-!
# The singleton fibre on tuples

Paper: Complete I.3.5.5.1, pp. 107–108. The full diagram localization in arity one agrees with localization after taking the unique coordinate.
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


open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
variable (R : Type) [CommRing R]
local notation "H" w:max => hm (ℒ w)
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "ι" => ObjectProperty.ι (flatCochains R)
local notation "one" => FinPointed.mk 1
local notation "π" => CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0
local notation "T₁" => onTuples R one
local notation "S₁" => onSingleton R
local notation "Q" => toSingleton R
variable {B C : Type 1} [Category.{0} B] [Category.{0} C]

theorem tuple_one :
    T₁ = nerveMap (π) ≫ S₁ := by
  have h : (nerveFiberIso Flat one).hom =
      nerveMap (π) ≫ (nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (nerveFiberOneIso Flat).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, nerveFiberOneIso_hom, nerveFiberIso_hom_eval]
  erw [onTuples, onSingleton, h, Category.assoc]

theorem flat_stage {F G : C ⥤ Flat} (f : F ⟶ G) :
    M Q (Functor.whiskerRight f ι) =
      M S₁ (Functor.whiskerRight (Functor.whiskerRight f ι) (flatReplacement R)) :=
  stage_right (onSingleton R) (flatReplacement R) _


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
