module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalAlternating_Every

/-!
# Reading operations in the homotopy category

Paper: Complete I.3.5.5.1, pp. 107–108. The ordinary diagram of a marked coherent functor and the natural transformation carried by an arbitrary arrow in the homotopy category of diagrams.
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


local notation "H" w:max => hm (ℒ w)

open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

variable {p q r : nerve C ⟶ X}



variable [X.Quasicategory]

@[expose] def readPoint (a : H p ⟶ H q) (Z : C) : (diagram p).obj Z ⟶ (diagram q).obj Z :=
  moveArrow (evalAt (nerveEquiv.symm Z) X)
    (evalAt_app_ihomObj₀Equiv_symm (nerveEquiv.symm Z) p)
    (evalAt_app_ihomObj₀Equiv_symm (nerveEquiv.symm Z) q) a

theorem read_edge (e : Edge (ℒ p) (ℒ q)) (Z : C) :
    readPoint (homMk e) Z = homMk (component e (nerveEquiv.symm Z)) := by
  exact moveArrow_edge _ _ _ e _ (component_edge e _)


/-- Read a morphism of coherent diagrams as a morphism of ordinary diagrams. -/
@[expose] def readMap (a : H p ⟶ H q) : diagram p ⟶ diagram q where
  app Z := readPoint a Z
  naturality Z Z' f := by
    obtain ⟨e,rfl⟩ := homMk_surjective a
    rw [read_edge, read_edge, ← diagramMap_app, ← diagramMap_app]
    exact (diagramMap e).naturality f

theorem read_id (p : nerve C ⟶ X) : readMap (𝟙 (H p)) = 𝟙 (diagram p) := by
  apply NatTrans.ext
  funext Z
  change readPoint (𝟙 (H p)) Z = _
  exact moveArrow_id (evalAt (nerveEquiv.symm Z) X) (evalAt_app_ihomObj₀Equiv_symm _ p)

theorem read_comp (a : H p ⟶ H q) (b : H q ⟶ H r) :
    readMap (a ≫ b) = readMap a ≫ readMap b := by
  apply NatTrans.ext
  funext Z
  change readPoint (a ≫ b) Z = readPoint a Z ≫ readPoint b Z
  exact moveArrow_comp (evalAt (nerveEquiv.symm Z) X) (evalAt_app_ihomObj₀Equiv_symm _ p)
    (evalAt_app_ihomObj₀Equiv_symm _ q) (evalAt_app_ihomObj₀Equiv_symm _ r) a b

@[expose] def readIso (e : H p ≅ H q) : diagram p ≅ diagram q where
  hom := readMap e.hom
  inv := readMap e.inv
  hom_inv_id := by rw [← read_comp, e.hom_inv_id, read_id]
  inv_hom_id := by rw [← read_comp, e.inv_hom_id, read_id]


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
