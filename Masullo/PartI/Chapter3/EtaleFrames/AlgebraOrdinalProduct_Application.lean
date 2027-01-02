module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Naturality

/-!
# The localized operation on whole diagrams

Paper: Complete I.3.5.5.1, pp. 107–108. Compatibility with changing the indexing category and with squares of chain-level operations.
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

private theorem apply_square {D : Type*} [Category* D] {a b c d e z : D}
    {f : a ⟶ b} {g : c ⟶ d} {i : a ⟶ c} {j : b ⟶ d}
    {p : c ⟶ e} {q : d ⟶ z} {l : e ⟶ z}
    (h : f ≫ j = i ≫ g) (h' : g ≫ q = p ≫ l) :
    f ≫ j ≫ q = (i ≫ p) ≫ l := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

theorem tensorApply_natural (T : Tr) (χ : Comparison T)
    {F G : C ⥤ Tuples} {A D : C ⥤ Ch} (f : F ⟶ G) (g : A ⟶ D)
    (a : Out F ⟶ A) (b : Out G ⟶ D) (h : mapOut f ≫ b = a ≫ g) :
    postArrow T.functor (M Tₘ f) ≫ tensorApply R u T χ b =
      tensorApply R u T χ a ≫ M Q g :=
  apply_square (toTensor_natural R u T χ f) (stage_square (Q) _ _ _ _ h)

theorem pre_tensorApply (T : Tr) (χ : Comparison T)
    {F : C ⥤ Tuples} {A : C ⥤ Ch} (a : Out F ⟶ A) (L : B ⥤ C) :
    preArrow (nerveMap L) (tensorApply R u T χ a) =
      tensorApply R u T χ (F := L ⋙ F) (Functor.whiskerLeft L a) := by
  unfold tensorApply
  refine (preArrow_comp (nerveMap L) _ _).trans ?_
  exact congrArg₂ CategoryStruct.comp (pre_toTensor R u T χ F L) (pre_stage (Q) L a)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
