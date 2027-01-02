module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Counit
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Change

/-!
# Evaluation in the singleton fibre

Paper: Complete I.3.5.5.1, pp. 107–108. After the tensor transport, compare the localized tuple with the localized underlying complex of its unique entry. The comparison is natural as a map of whole diagrams.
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

local notation "Slot" => (Fin 1 → Flat)

/-- The comparison from the underlying complex of the output to its singleton tuple. -/
@[expose] def slotIso (F : C ⥤ Slot) :
    H (nerveMap ((F ⋙ π) ⋙ ι) ≫ Q) ≅ H (nerveMap F ≫ T₁) :=
  edgeIsoOf _ (flatResolve_equiv R (F ⋙ π)) ≪≫
    stageEq (tuple_one R).symm F

private theorem paste {D : Type*} [Category* D] {a b c d e : D}
    {f : a ⟶ b} {g : b ⟶ c} {i : a ⟶ d} {j : d ⟶ c} (h : c ⟶ e)
    (q : f ≫ g = i ≫ j) : f ≫ g ≫ h = i ≫ j ≫ h := by
  rw [← Category.assoc, q, Category.assoc]

theorem slotIso_natural {F G : C ⥤ Slot} (f : F ⟶ G) :
    (slotIso R F).hom ≫ M T₁ f =
      M Q (Functor.whiskerRight (Functor.whiskerRight f π) ι) ≫ (slotIso R G).hom := by
  unfold slotIso
  erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, stageEq_natural, stage_right]
  exact paste (stageEq (tuple_one R).symm G).hom (flatResolve_square R (Functor.whiskerRight f π))

theorem pre_slotIso (F : C ⥤ Slot) (A : B ⥤ C) :
    preArrow (nerveMap A) (slotIso R F).hom = (slotIso R (A ⋙ F)).hom := by
  unfold slotIso
  erw [Iso.trans_hom, Iso.trans_hom, preArrow_comp, pre_stageEq]
  exact congrArg (· ≫ _) (pre_flatResolve R (F ⋙ π) A)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
