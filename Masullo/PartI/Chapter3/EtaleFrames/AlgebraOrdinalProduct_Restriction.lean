module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Evaluation

/-!
# Restriction of singleton comparison

Paper: Complete I.3.5.5.1, pp. 107–108. Compatibility of the inverse comparison with a change of diagram, and associativity of restriction on the homotopy category of diagrams.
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

variable {Z : SSet.{1}}
theorem pre_pre [((ihom X).obj Y).Quasicategory] (f : K ⟶ Z) (g : Z ⟶ X)
    {F G : X ⟶ Y} (a : H F ⟶ H G) :
    preArrow f (preArrow g a) = preArrow (f ≫ g) a := by
  obtain ⟨d, rfl⟩ := homMk_surjective a
  let d' := (d.map ((pre g).app Y)).ofEq (pre_app_app_ihomObj₀Equiv_symm g F)
    (pre_app_app_ihomObj₀Equiv_symm g G)
  rw [preArrow_edge g d d' rfl, preArrow_edge f d'
    ((d'.map ((pre f).app Y)).ofEq (pre_app_app_ihomObj₀Equiv_symm f _)
      (pre_app_app_ihomObj₀Equiv_symm f _)) rfl]
  symm
  apply preArrow_edge
  rw [pre_map, NatTrans.comp_app, NatTrans.comp_app_apply]
  rfl

theorem pre_slotIso_inv (F : C ⥤ (Fin 1 → Flat)) (A : B ⥤ C) :
    preArrow (nerveMap A) (slotIso R F).inv = (slotIso R (A ⋙ F)).inv := by
  apply (cancel_mono (slotIso R (A ⋙ F)).hom).mp
  erw [Iso.inv_hom_id, ← pre_slotIso, ← preArrow_comp, Iso.inv_hom_id, preArrow_id]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
