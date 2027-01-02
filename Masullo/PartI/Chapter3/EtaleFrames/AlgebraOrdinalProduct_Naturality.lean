module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Inputs

/-!
# Tensor comparison and maps of inputs

Paper: Complete I.3.5.5.1, pp. 107–108. The tensor comparison is natural for transformations between diagrams of flat tuples. Applying a map from the tensor complex then gives the corresponding operation in the localization.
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

private theorem compose_square {D : Type*} [Category* D] {a b c d e z : D}
    {f : a ⟶ b} {g : c ⟶ d} {i : a ⟶ c} {j : b ⟶ d}
    {p : e ≅ c} {q : z ≅ d} {l : e ⟶ z}
    (h : f ≫ j = i ≫ g) (h' : p.hom ≫ g = l ≫ q.hom) :
    f ≫ j ≫ q.inv = (i ≫ p.inv) ≫ l := by
  have w : g ≫ q.inv = p.inv ≫ l := by
    rw [← cancel_epi p.hom, ← Category.assoc, h', Category.assoc, q.hom_inv_id,
      Category.comp_id, p.hom_inv_id_assoc]
  rw [← Category.assoc, h, Category.assoc, w, Category.assoc]

theorem toTensor_natural (T : Tr) (χ : Comparison T) {F G : C ⥤ Tuples} (f : F ⟶ G) :
    postArrow T.functor (M Tₘ f) ≫ (toTensor R u T χ G).hom =
      (toTensor R u T χ F).hom ≫ M Q (mapOut f) :=
  compose_square (p := slotIso R (F ⋙ Πu)) (q := slotIso R (G ⋙ Πu))
    (tensor_change R u T χ f) (slotIso_natural R (Functor.whiskerRight f Πu))

/-- The operation prescribed by a chain map from the ordered tensor. -/
@[expose] def tensorApply (T : Tr) (χ : Comparison T)
    {F : C ⥤ Tuples} {A : C ⥤ Ch} (a : Out F ⟶ A) :
    H ((nerveMap F ≫ Tₘ) ≫ T.functor) ⟶ H (nerveMap A ≫ Q) :=
  (toTensor R u T χ F).hom ≫ M Q a

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
