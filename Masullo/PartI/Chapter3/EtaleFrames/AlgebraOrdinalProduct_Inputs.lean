module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Interchange

/-!
# The source of the product

Paper: Complete I.3.5.5.1, pp. 107–108. The single output of tensor transport is compared with the underlying complex of the tensor, naturally for maps of diagrams and for restriction.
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

variable {m : FinPointed.{1}} (u : m ⟶ one)
local notation "P" => derivedArity R
local notation "Tuples" => (Fin m.len → Flat)
local notation "Tₘ" => onTuples R m
local notation "Πu" => tensorTransport R u
local notation "Tgt" => nerveMap (Πu) ≫ T₁
local notation "Tr" => CoCartesianTransport (P) (nerve.edgeMk u)
local notation "Comparison" t:max => H ((Tₘ) ≫ CoCartesianTransport.functor t) ≅ H (Tgt)
local notation "Out" F:max => (((F ⋙ Πu) ⋙ π) ⋙ ι)
local notation "mapOut" f:max => Functor.whiskerRight
  (Functor.whiskerRight (Functor.whiskerRight f Πu) π) ι

/-- Comparison of the monoidal transport with the ordered tensor of the entries. -/
@[expose] def toTensor (T : Tr) (χ : Comparison T) (F : C ⥤ Tuples) :
    H ((nerveMap F ≫ Tₘ) ≫ T.functor) ≅ H (nerveMap (Out F) ≫ Q) :=
  preIso (nerveMap F) χ ≪≫ (slotIso R (F ⋙ Πu)).symm

theorem tensor_change (T : Tr) (χ : Comparison T) {F G : C ⥤ Tuples} (f : F ⟶ G) :
    postArrow T.functor (M Tₘ f) ≫ preArrow (nerveMap G) χ.hom =
      preArrow (nerveMap F) χ.hom ≫ M T₁ (Functor.whiskerRight f Πu) := by
  have := TotalLoc.quasicategory_singleton R
  have h := stage_interchange f χ.hom
  erw [post_stage, ← stage_right (T₁) (Πu)]
  exact h

theorem pre_toTensor (T : Tr) (χ : Comparison T) (F : C ⥤ Tuples) (A : B ⥤ C) :
    preArrow (nerveMap A) (toTensor R u T χ F).hom = (toTensor R u T χ (A ⋙ F)).hom := by
  have := TotalLoc.quasicategory_singleton R
  exact restrict_pair (nerveMap A) (nerveMap F) χ.hom (slotIso R (F ⋙ Πu)).inv
    (pre_slotIso_inv R (F ⋙ Πu) A)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
